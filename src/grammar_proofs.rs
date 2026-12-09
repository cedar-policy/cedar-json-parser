//! Soundness and completeness of the token-level parse spec with respect to
//! the byte-level grammar in `grammar_spec`.

use crate::byte_specs::*;
use crate::escape::*;
use crate::fuel_mono::*;
use crate::grammar_spec::*;
use crate::json_spec::*;
use crate::lexical_lemmas::*;
use crate::token_lemmas::*;
use crate::tokenizer::*;
use vstd::prelude::*;

verus! {

/// A byte that can follow a value inside a JSON text.
pub open spec fn spec_value_follow(input: Seq<u8>, b: nat) -> bool {
    b >= input.len() || {
        let c = input[b as int];
        spec_is_whitespace(c) || c == VALUE_SEPARATOR() || c == END_ARRAY() || c == END_OBJECT()
    }
}

proof fn lemma_skip_cons(l: Seq<Token>, x: int, t: Token, r: Seq<Token>)
    requires
        0 <= x <= l.len(),
        l.skip(x) == seq![t] + r,
    ensures
        x < l.len(),
        l[x] == t,
        l.skip(x + 1) == r,
{
    assert(l.skip(x).len() == r.len() + 1);
    assert(l.skip(x)[0] == t);
    assert(l.skip(x + 1) =~= l.skip(x).drop_first());
    assert((seq![t] + r).drop_first() =~= r);
}

/// The token stream from a one-byte structural character at `p`.
proof fn lemma_lex_structural(input: Seq<u8>, p: nat)
    requires
        input.len() <= usize::MAX,
        p < input.len(),
        input[p as int] == BEGIN_ARRAY() || input[p as int] == END_ARRAY()
            || input[p as int] == BEGIN_OBJECT() || input[p as int] == END_OBJECT()
            || input[p as int] == VALUE_SEPARATOR() || input[p as int] == NAME_SEPARATOR(),
    ensures
        spec_next_token(input, p) == Some((p, p + 1)),
        spec_lex_from(input, p) == seq![Token {
            kind: spec_kind_of_byte(input[p as int]), start: p as usize, end: (p + 1) as usize,
        }] + spec_lex_from(input, p + 1),
        spec_tokenizable_from(input, p + 1) ==> spec_tokenizable_from(input, p),
{
    lemma_skip_ws_exact(input, p, p);
    lemma_lex_from_unfold(input, p);
}

/// A token found at `a` (the start of a value) ending at `b`.
proof fn lemma_lex_token(input: Seq<u8>, a: nat, b: nat)
    requires
        input.len() <= usize::MAX,
        a < b <= input.len(),
        spec_next_token(input, a) == Some((a, b)),
    ensures
        spec_lex_from(input, a) == seq![Token {
            kind: spec_kind_of_byte(input[a as int]), start: a as usize, end: b as usize,
        }] + spec_lex_from(input, b),
        spec_tokenizable_from(input, b) ==> spec_tokenizable_from(input, a),
{
    lemma_lex_from_unfold(input, a);
    lemma_next_token_bounds(input, a);
}

/// A structural separator `ws c ws` from `p` to `q`: the canonical tokens are
/// one token for `c`, then the tokens from `q`.
proof fn lemma_lex_separator(input: Seq<u8>, p: nat, q: nat, c: u8)
    requires
        input.len() <= usize::MAX,
        spec_structural(input, p, q, c),
        c == BEGIN_ARRAY() || c == END_ARRAY() || c == BEGIN_OBJECT() || c == END_OBJECT()
            || c == VALUE_SEPARATOR() || c == NAME_SEPARATOR(),
    ensures ({
        let s = choose|s: nat| #[trigger] spec_ws(input, p, s) && s < q && input[s as int] == c
            && spec_ws(input, s + 1, q);
        spec_lex_from(input, p) == seq![Token {
            kind: spec_kind_of_byte(c), start: s as usize, end: (s + 1) as usize,
        }] + spec_lex_from(input, q)
    }),
    spec_tokenizable_from(input, q) ==> spec_tokenizable_from(input, p),
{
    let s = choose|s: nat| #[trigger] spec_ws(input, p, s) && s < q && input[s as int] == c
        && spec_ws(input, s + 1, q);
    lemma_ws_skip_same(input, p, s);
    lemma_lex_structural(input, s);
    lemma_ws_skip_same(input, s + 1, q);
}

/// `ws` from `p` to `q`: same canonical tokens and tokenizability.
proof fn lemma_lex_ws(input: Seq<u8>, p: nat, q: nat)
    requires
        spec_ws(input, p, q),
    ensures
        spec_lex_from(input, p) == spec_lex_from(input, q),
        spec_tokenizable_from(input, p) == spec_tokenizable_from(input, q),
{
    lemma_ws_skip_same(input, p, q);
}

/// The byte at the end of a gap `ws c ws` (or `ws` before a closing bracket)
/// can follow a value.
proof fn lemma_follow_separator(input: Seq<u8>, p: nat, q: nat, c: u8)
    requires
        spec_structural(input, p, q, c),
        c == VALUE_SEPARATOR() || c == NAME_SEPARATOR(),
    ensures
        c == VALUE_SEPARATOR() ==> spec_value_follow(input, p),
{
    let s = choose|s: nat| #[trigger] spec_ws(input, p, s) && s < q && input[s as int] == c
        && spec_ws(input, s + 1, q);
    if p < s {
        assert(spec_is_whitespace(input[p as int]));
    }
}

/// The byte after the last element or member, before `ws` and the closing
/// bracket, can follow a value.
proof fn lemma_follow_close(input: Seq<u8>, p: nat, q: nat)
    requires
        spec_ws(input, p, q),
        q < input.len(),
        input[q as int] == END_ARRAY() || input[q as int] == END_OBJECT(),
    ensures
        spec_value_follow(input, p),
{
    if p < q {
        assert(spec_is_whitespace(input[p as int]));
    }
}

/// Completeness for one value: the canonical tokens from `a` start with the
/// tokens of the value, on which the token-level spec parses `v`, followed by
/// the canonical tokens from `b`.
pub(crate) proof fn lemma_value_complete(
    input: Seq<u8>, a: nat, b: nat, v: JsonValueSpec, l: Seq<Token>, i: int,
) -> (j: int)
    requires
        input.len() <= usize::MAX,
        spec_value(input, a, b, v),
        spec_value_follow(input, b),
        0 <= i <= l.len(),
        l.skip(i) == spec_lex_from(input, a),
    ensures
        i < j <= l.len(),
        l.skip(j) == spec_lex_from(input, b),
        l[i].kind != TokenKind::ArrayEnd && l[i].kind != TokenKind::ObjectEnd,
        forall|f: nat| f >= j - i ==> #[trigger] spec_parse_value(input, l, i as nat, f) == Some((v, j as nat)),
        spec_tokenizable_from(input, b) ==> spec_tokenizable_from(input, a),
        spec_depth_counter(l.take(j)) == spec_depth_counter(l.take(i)),
        forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && i <= m <= j ==>
            spec_depth_counter(l.take(m)) <= spec_depth_counter(l.take(i)) + d,
    decreases v, 2nat, 0nat,
{
    match v {
        JsonValueSpec::Array { elements } => lemma_array_complete(input, a, b, v, elements, l, i),
        JsonValueSpec::Object { entries } => lemma_object_complete(input, a, b, v, entries, l, i),
        _ => lemma_scalar_complete(input, a, b, v, l, i),
    }
}

proof fn lemma_scalar_complete(
    input: Seq<u8>, a: nat, b: nat, v: JsonValueSpec, l: Seq<Token>, i: int,
) -> (j: int)
    requires
        input.len() <= usize::MAX,
        spec_value(input, a, b, v),
        spec_value_follow(input, b),
        0 <= i <= l.len(),
        l.skip(i) == spec_lex_from(input, a),
        !(v is Array) && !(v is Object),
    ensures
        i < j <= l.len(),
        l.skip(j) == spec_lex_from(input, b),
        l[i].kind != TokenKind::ArrayEnd && l[i].kind != TokenKind::ObjectEnd,
        forall|f: nat| f >= j - i ==> #[trigger] spec_parse_value(input, l, i as nat, f) == Some((v, j as nat)),
        spec_tokenizable_from(input, b) ==> spec_tokenizable_from(input, a),
        spec_depth_counter(l.take(j)) == spec_depth_counter(l.take(i)),
        forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && i <= m <= j ==>
            spec_depth_counter(l.take(m)) <= spec_depth_counter(l.take(i)) + d,
{
    hide(spec_ws);
    let c = spec_depth_counter(l.take(i));
    lemma_skip_ws_exact(input, a, a);
    match v {
        JsonValueSpec::Number { bytes } => {
            lemma_number_complete(input, a, b);
        },
        JsonValueSpec::String { decoded } => {
            lemma_string_complete(input, a, b, decoded);
        },
        _ => {},
    }
    assert(spec_next_token(input, a) == Some((a, b)));
    lemma_lex_token(input, a, b);
    let t = Token { kind: spec_kind_of_byte(input[a as int]), start: a as usize, end: b as usize };
    lemma_skip_cons(l, i, t, spec_lex_from(input, b));
    lemma_depth_counter_step(l, i);
    assert forall|f: nat| f >= (i + 1) - i implies
        #[trigger] spec_parse_value(input, l, i as nat, f) == Some((v, (i + 1) as nat)) by {
        match v {
            JsonValueSpec::Number { bytes } => {
                assert(bytes =~= input.subrange(a as int, b as int));
            },
            _ => {},
        }
    }
    assert forall|d: nat, m: int|
        #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
        spec_depth_le(v, d) && i <= m <= i + 1 implies
        spec_depth_counter(l.take(m)) <= c + d by {
        if m == i + 1 {} else {}
    }
    i + 1
}

proof fn lemma_array_complete(
    input: Seq<u8>, a: nat, b: nat, v: JsonValueSpec, elements: Seq<JsonValueSpec>, l: Seq<Token>, i: int,
) -> (j: int)
    requires
        input.len() <= usize::MAX,
        spec_value(input, a, b, v),
        spec_value_follow(input, b),
        0 <= i <= l.len(),
        l.skip(i) == spec_lex_from(input, a),
        v == (JsonValueSpec::Array { elements }),
    ensures
        i < j <= l.len(),
        l.skip(j) == spec_lex_from(input, b),
        l[i].kind != TokenKind::ArrayEnd && l[i].kind != TokenKind::ObjectEnd,
        forall|f: nat| f >= j - i ==> #[trigger] spec_parse_value(input, l, i as nat, f) == Some((v, j as nat)),
        spec_tokenizable_from(input, b) ==> spec_tokenizable_from(input, a),
        spec_depth_counter(l.take(j)) == spec_depth_counter(l.take(i)),
        forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && i <= m <= j ==>
            spec_depth_counter(l.take(m)) <= spec_depth_counter(l.take(i)) + d,
    decreases v, 1nat, 0nat,
{
    hide(spec_ws);
    let c = spec_depth_counter(l.take(i));
    let spans = choose|spans: Seq<(nat, nat)>|
        #[trigger] spec_array_layout(input, a, b, spans)
        && spans.len() == elements.len()
        && forall|k: int| 0 <= k < elements.len() ==>
            spec_value(input, spans[k].0, spans[k].1, #[trigger] elements[k]);
    lemma_lex_structural(input, a);
    let t = Token { kind: TokenKind::ArrayStart, start: a as usize, end: (a + 1) as usize };
    lemma_skip_cons(l, i, t, spec_lex_from(input, a + 1));
    lemma_depth_counter_step(l, i);
    if elements.len() == 0 {
        lemma_lex_ws(input, a + 1, (b - 1) as nat);
        lemma_lex_structural(input, (b - 1) as nat);
        let t2 = Token { kind: TokenKind::ArrayEnd, start: (b - 1) as usize, end: b as usize };
        lemma_skip_cons(l, i + 1, t2, spec_lex_from(input, b));
        lemma_depth_counter_step(l, i + 1);
        assert(elements =~= Seq::<JsonValueSpec>::empty());
        assert forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && i <= m <= i + 2 implies
            spec_depth_counter(l.take(m)) <= c + d by {
            if m == i + 2 {} else if m == i + 1 {} else {}
        }
        i + 2
    } else {
        lemma_lex_ws(input, a + 1, spans[0].0);
        let j = lemma_elements_complete(input, a, b, v, elements, spans, l, i + 1, 0, c);
        assert(elements.take(0) =~= Seq::<JsonValueSpec>::empty());
        assert forall|f: nat| f >= j - i implies
            #[trigger] spec_parse_value(input, l, i as nat, f) == Some((v, j as nat)) by {
            assert(spec_parse_array_elements(input, l, (i + 1) as nat, elements.take(0), f)
                == Some((v, j as nat)));
        }
        assert forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && i <= m <= j implies
            spec_depth_counter(l.take(m)) <= c + d by {
            if m > i {
                assert(spec_depth_le(v, d) && i + 1 <= m <= j);
            }
        }
        j
    }
}

proof fn lemma_object_complete(
    input: Seq<u8>, a: nat, b: nat, v: JsonValueSpec, entries: Seq<(Seq<u8>, JsonValueSpec)>,
    l: Seq<Token>, i: int,
) -> (j: int)
    requires
        input.len() <= usize::MAX,
        spec_value(input, a, b, v),
        spec_value_follow(input, b),
        0 <= i <= l.len(),
        l.skip(i) == spec_lex_from(input, a),
        v == (JsonValueSpec::Object { entries }),
    ensures
        i < j <= l.len(),
        l.skip(j) == spec_lex_from(input, b),
        l[i].kind != TokenKind::ArrayEnd && l[i].kind != TokenKind::ObjectEnd,
        forall|f: nat| f >= j - i ==> #[trigger] spec_parse_value(input, l, i as nat, f) == Some((v, j as nat)),
        spec_tokenizable_from(input, b) ==> spec_tokenizable_from(input, a),
        spec_depth_counter(l.take(j)) == spec_depth_counter(l.take(i)),
        forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && i <= m <= j ==>
            spec_depth_counter(l.take(m)) <= spec_depth_counter(l.take(i)) + d,
    decreases v, 1nat, 0nat,
{
    hide(spec_ws);
    let c = spec_depth_counter(l.take(i));
    let spans = choose|spans: Seq<(nat, nat, nat, nat)>|
        #[trigger] spec_object_layout(input, a, b, spans)
        && spans.len() == entries.len()
        && spec_distinct_keys(entries)
        && forall|k: int| 0 <= k < entries.len() ==> {
            &&& spec_string(input, spans[k].0, spans[k].1, (#[trigger] entries[k]).0)
            &&& spec_value(input, spans[k].2, spans[k].3, entries[k].1)
        };
    lemma_lex_structural(input, a);
    let t = Token { kind: TokenKind::ObjectStart, start: a as usize, end: (a + 1) as usize };
    lemma_skip_cons(l, i, t, spec_lex_from(input, a + 1));
    lemma_depth_counter_step(l, i);
    if entries.len() == 0 {
        lemma_lex_ws(input, a + 1, (b - 1) as nat);
        lemma_lex_structural(input, (b - 1) as nat);
        let t2 = Token { kind: TokenKind::ObjectEnd, start: (b - 1) as usize, end: b as usize };
        lemma_skip_cons(l, i + 1, t2, spec_lex_from(input, b));
        lemma_depth_counter_step(l, i + 1);
        assert(entries =~= Seq::<(Seq<u8>, JsonValueSpec)>::empty());
        assert forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && i <= m <= i + 2 implies
            spec_depth_counter(l.take(m)) <= c + d by {
            if m == i + 2 {} else if m == i + 1 {} else {}
        }
        i + 2
    } else {
        lemma_lex_ws(input, a + 1, spans[0].0);
        let j = lemma_members_complete(input, a, b, v, entries, spans, l, i + 1, 0, c);
        assert(entries.take(0) =~= Seq::<(Seq<u8>, JsonValueSpec)>::empty());
        assert forall|f: nat| f >= j - i implies
            #[trigger] spec_parse_value(input, l, i as nat, f) == Some((v, j as nat)) by {
            assert(spec_parse_object_members(input, l, (i + 1) as nat, entries.take(0), f)
                == Some((v, j as nat)));
        }
        assert forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && i <= m <= j implies
            spec_depth_counter(l.take(m)) <= c + d by {
            if m > i {
                assert(spec_depth_le(v, d) && i + 1 <= m <= j);
            }
        }
        j
    }
}

/// Completeness for the elements of an array from element `e` on.
proof fn lemma_elements_complete(
    input: Seq<u8>, a: nat, b: nat, v: JsonValueSpec, elements: Seq<JsonValueSpec>,
    spans: Seq<(nat, nat)>, l: Seq<Token>, cur: int, e: int, c: nat,
) -> (j: int)
    requires
        input.len() <= usize::MAX,
        v == (JsonValueSpec::Array { elements }),
        spec_array_layout(input, a, b, spans),
        spans.len() == elements.len(),
        forall|k: int| 0 <= k < elements.len() ==>
            spec_value(input, spans[k].0, spans[k].1, #[trigger] elements[k]),
        0 <= e < elements.len(),
        0 <= cur <= l.len(),
        l.skip(cur) == spec_lex_from(input, spans[e].0),
        spec_depth_counter(l.take(cur)) == c + 1,
    ensures
        cur < j <= l.len(),
        l.skip(j) == spec_lex_from(input, b),
        l[cur].kind != TokenKind::ArrayEnd,
        forall|f: nat| f >= j - cur ==>
            #[trigger] spec_parse_array_elements(input, l, cur as nat, elements.take(e), f) == Some((v, j as nat)),
        spec_tokenizable_from(input, b) ==> spec_tokenizable_from(input, spans[e].0),
        spec_depth_counter(l.take(j)) == c,
        forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && cur <= m <= j ==> spec_depth_counter(l.take(m)) <= c + d,
    decreases v, 0nat, elements.len() - e,
{
    hide(spec_ws);
    let n = elements.len() as int;
    let (s0, s1) = spans[e];
    let elem = elements[e];
    assert(spec_value(input, s0, s1, elem));
    if e < n - 1 {
        assert(spec_structural(input, spans[e].1, spans[e + 1].0, VALUE_SEPARATOR()));
        lemma_follow_separator(input, s1, spans[e + 1].0, VALUE_SEPARATOR());
    } else {
        lemma_follow_close(input, s1, (b - 1) as nat);
    }
    vstd::seq::axiom_seq_index_decreases(elements, e);
    assert(match v { JsonValueSpec::Array { elements: es } => es == elements, _ => false });
    let je = lemma_value_complete(input, s0, s1, elem, l, cur);
    if e < n - 1 {
        let q = spans[e + 1].0;
        lemma_lex_separator(input, s1, q, VALUE_SEPARATOR());
        let s = choose|s: nat| #[trigger] spec_ws(input, s1, s) && s < q && input[s as int] == VALUE_SEPARATOR()
            && spec_ws(input, s + 1, q);
        let t = Token { kind: TokenKind::Comma, start: s as usize, end: (s + 1) as usize };
        lemma_skip_cons(l, je, t, spec_lex_from(input, q));
        lemma_depth_counter_step(l, je);
        let j = lemma_elements_complete(input, a, b, v, elements, spans, l, je + 1, e + 1, c);
        assert forall|f: nat| f >= j - cur implies
            #[trigger] spec_parse_array_elements(input, l, cur as nat, elements.take(e), f) == Some((v, j as nat)) by {
            assert(spec_parse_value(input, l, cur as nat, (f - 1) as nat) == Some((elem, je as nat)));
            assert(elements.take(e) + seq![elem] =~= elements.take(e + 1));
            assert(spec_parse_array_elements(input, l, (je + 1) as nat, elements.take(e + 1), f) == Some((v, j as nat)));
        }
        assert forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && cur <= m <= j implies spec_depth_counter(l.take(m)) <= c + d by {
            if m <= je {
                assert(spec_depth_le(elem, (d - 1) as nat));
                assert(spec_depth_counter(l.take(m)) <= (c + 1) + (d - 1) as nat);
            } else if m == je + 1 {
            } else {
                assert(spec_depth_le(v, d) && je + 1 <= m <= j);
            }
        }
        j
    } else {
        lemma_lex_ws(input, s1, (b - 1) as nat);
        lemma_lex_structural(input, (b - 1) as nat);
        let t = Token { kind: TokenKind::ArrayEnd, start: (b - 1) as usize, end: b as usize };
        lemma_skip_cons(l, je, t, spec_lex_from(input, b));
        lemma_depth_counter_step(l, je);
        assert forall|f: nat| f >= (je + 1) - cur implies
            #[trigger] spec_parse_array_elements(input, l, cur as nat, elements.take(e), f) == Some((v, (je + 1) as nat)) by {
            assert(spec_parse_value(input, l, cur as nat, (f - 1) as nat) == Some((elem, je as nat)));
            assert(elements.take(e) + seq![elem] =~= elements);
        }
        assert forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && cur <= m <= je + 1 implies spec_depth_counter(l.take(m)) <= c + d by {
            if m <= je {
                assert(spec_depth_le(elem, (d - 1) as nat));
                assert(spec_depth_counter(l.take(m)) <= (c + 1) + (d - 1) as nat);
            }
        }
        je + 1
    }
}

/// Completeness for the members of an object from member `e` on.
proof fn lemma_members_complete(
    input: Seq<u8>, a: nat, b: nat, v: JsonValueSpec, entries: Seq<(Seq<u8>, JsonValueSpec)>,
    spans: Seq<(nat, nat, nat, nat)>, l: Seq<Token>, cur: int, e: int, c: nat,
) -> (j: int)
    requires
        input.len() <= usize::MAX,
        v == (JsonValueSpec::Object { entries }),
        spec_object_layout(input, a, b, spans),
        spans.len() == entries.len(),
        spec_distinct_keys(entries),
        forall|k: int| 0 <= k < entries.len() ==> {
            &&& spec_string(input, spans[k].0, spans[k].1, (#[trigger] entries[k]).0)
            &&& spec_value(input, spans[k].2, spans[k].3, entries[k].1)
        },
        0 <= e < entries.len(),
        0 <= cur <= l.len(),
        l.skip(cur) == spec_lex_from(input, spans[e].0),
        spec_depth_counter(l.take(cur)) == c + 1,
    ensures
        cur < j <= l.len(),
        l.skip(j) == spec_lex_from(input, b),
        l[cur].kind == TokenKind::String,
        forall|f: nat| f >= j - cur ==>
            #[trigger] spec_parse_object_members(input, l, cur as nat, entries.take(e), f) == Some((v, j as nat)),
        spec_tokenizable_from(input, b) ==> spec_tokenizable_from(input, spans[e].0),
        spec_depth_counter(l.take(j)) == c,
        forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && cur <= m <= j ==> spec_depth_counter(l.take(m)) <= c + d,
    decreases v, 0nat, entries.len() - e,
{
    hide(spec_ws);
    let n = entries.len() as int;
    let (k0, k1, v0, v1) = spans[e];
    let key = entries[e].0;
    let val = entries[e].1;
    assert(spec_string(input, k0, k1, key) && spec_value(input, v0, v1, val));
    assert(0 <= e < n ==> spans[e].0 < spans[e].1 && spans[e].2 < spans[e].3
        && spec_structural(input, spans[e].1, spans[e].2, NAME_SEPARATOR()));

    // Key token
    lemma_string_complete(input, k0, k1, key);
    lemma_skip_ws_exact(input, k0, k0);
    assert(spec_next_token(input, k0) == Some((k0, k1)));
    lemma_lex_token(input, k0, k1);
    let tk = Token { kind: TokenKind::String, start: k0 as usize, end: k1 as usize };
    lemma_skip_cons(l, cur, tk, spec_lex_from(input, k1));
    lemma_depth_counter_step(l, cur);
    // Colon
    lemma_lex_separator(input, k1, v0, NAME_SEPARATOR());
    let sc = choose|s: nat| #[trigger] spec_ws(input, k1, s) && s < v0 && input[s as int] == NAME_SEPARATOR()
        && spec_ws(input, s + 1, v0);
    let tc = Token { kind: TokenKind::Colon, start: sc as usize, end: (sc + 1) as usize };
    lemma_skip_cons(l, cur + 1, tc, spec_lex_from(input, v0));
    lemma_depth_counter_step(l, cur + 1);
    // Value
    if e < n - 1 {
        assert(spec_structural(input, spans[e].3, spans[e + 1].0, VALUE_SEPARATOR()));
        lemma_follow_separator(input, v1, spans[e + 1].0, VALUE_SEPARATOR());
    } else {
        lemma_follow_close(input, v1, (b - 1) as nat);
    }
    vstd::seq::axiom_seq_index_decreases(entries, e);
    assert(match v { JsonValueSpec::Object { entries: es } => es == entries, _ => false });
    let je = lemma_value_complete(input, v0, v1, val, l, cur + 2);
    // Key not seen before
    assert(!spec_key_exists(entries.take(e), key)) by {
        assert forall|k: int| 0 <= k < e implies !(#[trigger] entries.take(e)[k].0 =~= key) by {
            assert(entries.take(e)[k] == entries[k]);
        }
    }
    assert(spec_decode_string_token(input, k0, k1) == Some(key));
    if e < n - 1 {
        let q = spans[e + 1].0;
        lemma_lex_separator(input, v1, q, VALUE_SEPARATOR());
        let s = choose|s: nat| #[trigger] spec_ws(input, v1, s) && s < q && input[s as int] == VALUE_SEPARATOR()
            && spec_ws(input, s + 1, q);
        let t = Token { kind: TokenKind::Comma, start: s as usize, end: (s + 1) as usize };
        lemma_skip_cons(l, je, t, spec_lex_from(input, q));
        lemma_depth_counter_step(l, je);
        let j = lemma_members_complete(input, a, b, v, entries, spans, l, je + 1, e + 1, c);
        assert forall|f: nat| f >= j - cur implies
            #[trigger] spec_parse_object_members(input, l, cur as nat, entries.take(e), f) == Some((v, j as nat)) by {
            assert(spec_parse_value(input, l, (cur + 2) as nat, (f - 1) as nat) == Some((val, je as nat)));
            assert(entries.take(e) + seq![(key, val)] =~= entries.take(e + 1));
            assert(spec_parse_object_members(input, l, (je + 1) as nat, entries.take(e + 1), f) == Some((v, j as nat)));
        }
        assert forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && cur <= m <= j implies spec_depth_counter(l.take(m)) <= c + d by {
            if m <= cur + 2 {
            } else if m <= je {
                assert(spec_depth_le(val, (d - 1) as nat));
                assert(spec_depth_counter(l.take(m)) <= (c + 1) + (d - 1) as nat);
            } else if m == je + 1 {
            } else {
                assert(spec_depth_le(v, d) && je + 1 <= m <= j);
            }
        }
        j
    } else {
        lemma_lex_ws(input, v1, (b - 1) as nat);
        lemma_lex_structural(input, (b - 1) as nat);
        let t = Token { kind: TokenKind::ObjectEnd, start: (b - 1) as usize, end: b as usize };
        lemma_skip_cons(l, je, t, spec_lex_from(input, b));
        lemma_depth_counter_step(l, je);
        assert forall|f: nat| f >= (je + 1) - cur implies
            #[trigger] spec_parse_object_members(input, l, cur as nat, entries.take(e), f) == Some((v, (je + 1) as nat)) by {
            assert(spec_parse_value(input, l, (cur + 2) as nat, (f - 1) as nat) == Some((val, je as nat)));
            assert(entries.take(e) + seq![(key, val)] =~= entries);
        }
        assert forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && cur <= m <= je + 1 implies spec_depth_counter(l.take(m)) <= c + d by {
            if m <= cur + 2 {
            } else if m <= je {
                assert(spec_depth_le(val, (d - 1) as nat));
                assert(spec_depth_counter(l.take(m)) <= (c + 1) + (d - 1) as nat);
            }
        }
        je + 1
    }
}

} // verus!

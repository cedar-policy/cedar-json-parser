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
    hide(spec_string);
    hide(spec_chars);
    hide(spec_char);
    hide(spec_number);
    hide(spec_literal);
    let c = spec_depth_counter(l.take(i));
    let spans = choose|spans: Seq<ValueSpan>|
        #[trigger] spec_array_layout(input, a, b, spans)
        && spans.len() == elements.len()
        && forall|k: int| 0 <= k < elements.len() ==>
            spec_value(input, spans[k].start, spans[k].end, #[trigger] elements[k]);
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
        lemma_lex_ws(input, a + 1, spans[0].start);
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
    hide(spec_string);
    hide(spec_chars);
    hide(spec_char);
    hide(spec_number);
    hide(spec_literal);
    let c = spec_depth_counter(l.take(i));
    let spans = choose|spans: Seq<MemberSpan>|
        #[trigger] spec_object_layout(input, a, b, spans)
        && spans.len() == entries.len()
        && spec_distinct_keys(entries)
        && forall|k: int| 0 <= k < entries.len() ==> {
            &&& spec_string(input, spans[k].key_start, spans[k].key_end, (#[trigger] entries[k]).0)
            &&& spec_value(input, spans[k].value_start, spans[k].value_end, entries[k].1)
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
        lemma_lex_ws(input, a + 1, spans[0].key_start);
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
    spans: Seq<ValueSpan>, l: Seq<Token>, cur: int, e: int, c: nat,
) -> (j: int)
    requires
        input.len() <= usize::MAX,
        v == (JsonValueSpec::Array { elements }),
        spec_array_layout(input, a, b, spans),
        spans.len() == elements.len(),
        forall|k: int| 0 <= k < elements.len() ==>
            spec_value(input, spans[k].start, spans[k].end, #[trigger] elements[k]),
        0 <= e < elements.len(),
        0 <= cur <= l.len(),
        l.skip(cur) == spec_lex_from(input, spans[e].start),
        spec_depth_counter(l.take(cur)) == c + 1,
    ensures
        cur < j <= l.len(),
        l.skip(j) == spec_lex_from(input, b),
        l[cur].kind != TokenKind::ArrayEnd,
        forall|f: nat| f >= j - cur ==>
            #[trigger] spec_parse_array_elements(input, l, cur as nat, elements.take(e), f) == Some((v, j as nat)),
        spec_tokenizable_from(input, b) ==> spec_tokenizable_from(input, spans[e].start),
        spec_depth_counter(l.take(j)) == c,
        forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && cur <= m <= j ==> spec_depth_counter(l.take(m)) <= c + d,
    decreases v, 0nat, elements.len() - e,
{
    hide(spec_ws);
    hide(spec_string);
    hide(spec_chars);
    hide(spec_char);
    hide(spec_number);
    hide(spec_literal);
    let n = elements.len() as int;
    let s0 = spans[e].start;
    let s1 = spans[e].end;
    let elem = elements[e];
    assert(spec_value(input, s0, s1, elem));
    if e < n - 1 {
        assert(spec_structural(input, spans[e].end, spans[e + 1].start, VALUE_SEPARATOR()));
        lemma_follow_separator(input, s1, spans[e + 1].start, VALUE_SEPARATOR());
    } else {
        lemma_follow_close(input, s1, (b - 1) as nat);
    }
    vstd::seq::axiom_seq_index_decreases(elements, e);
    assert(match v { JsonValueSpec::Array { elements: es } => es == elements, _ => false });
    let je = lemma_value_complete(input, s0, s1, elem, l, cur);
    if e < n - 1 {
        let q = spans[e + 1].start;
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
    spans: Seq<MemberSpan>, l: Seq<Token>, cur: int, e: int, c: nat,
) -> (j: int)
    requires
        input.len() <= usize::MAX,
        v == (JsonValueSpec::Object { entries }),
        spec_object_layout(input, a, b, spans),
        spans.len() == entries.len(),
        spec_distinct_keys(entries),
        forall|k: int| 0 <= k < entries.len() ==> {
            &&& spec_string(input, spans[k].key_start, spans[k].key_end, (#[trigger] entries[k]).0)
            &&& spec_value(input, spans[k].value_start, spans[k].value_end, entries[k].1)
        },
        0 <= e < entries.len(),
        0 <= cur <= l.len(),
        l.skip(cur) == spec_lex_from(input, spans[e].key_start),
        spec_depth_counter(l.take(cur)) == c + 1,
    ensures
        cur < j <= l.len(),
        l.skip(j) == spec_lex_from(input, b),
        l[cur].kind == TokenKind::String,
        forall|f: nat| f >= j - cur ==>
            #[trigger] spec_parse_object_members(input, l, cur as nat, entries.take(e), f) == Some((v, j as nat)),
        spec_tokenizable_from(input, b) ==> spec_tokenizable_from(input, spans[e].key_start),
        spec_depth_counter(l.take(j)) == c,
        forall|d: nat, m: int|
            #![trigger spec_depth_le(v, d), spec_depth_counter(l.take(m))]
            spec_depth_le(v, d) && cur <= m <= j ==> spec_depth_counter(l.take(m)) <= c + d,
    decreases v, 0nat, entries.len() - e,
{
    hide(spec_ws);
    hide(spec_string);
    hide(spec_chars);
    hide(spec_char);
    hide(spec_number);
    hide(spec_literal);
    let n = entries.len() as int;
    let k0 = spans[e].key_start;
    let k1 = spans[e].key_end;
    let v0 = spans[e].value_start;
    let v1 = spans[e].value_end;
    let key = entries[e].0;
    let val = entries[e].1;
    assert(spec_string(input, k0, k1, key) && spec_value(input, v0, v1, val));
    assert(0 <= e < n ==> spans[e].key_start < spans[e].key_end && spans[e].value_start < spans[e].value_end
        && spec_structural(input, spans[e].key_end, spans[e].value_start, NAME_SEPARATOR()));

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
        assert(spec_structural(input, spans[e].value_end, spans[e + 1].key_start, VALUE_SEPARATOR()));
        lemma_follow_separator(input, v1, spans[e + 1].key_start, VALUE_SEPARATOR());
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
        let q = spans[e + 1].key_start;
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

// =============================================================================
// Soundness: a token-level parse over a tokenization is a grammar derivation
// =============================================================================

/// Every token of `l` is valid and preceded by whitespace (see `spec_token_follows`).
pub open spec fn spec_tokens_follow(input: Seq<u8>, l: Seq<Token>) -> bool {
    forall|k: int| 0 <= k < l.len() ==> #[trigger] spec_token_follows(input, l, k)
}

/// Facts about token `k` of a tokenization.
proof fn lemma_token_at(input: Seq<u8>, l: Seq<Token>, k: int)
    requires
        spec_tokens_follow(input, l),
        0 <= k < l.len(),
    ensures
        token_content_valid(l[k], input),
        l[k].start < l[k].end <= input.len(),
        spec_ws(input, spec_prev_end(l, k), l[k].start as nat),
        !spec_is_whitespace(input[l[k].start as int]),
        l[k].kind == spec_kind_of_byte(input[l[k].start as int]),
{
    assert(spec_token_follows(input, l, k));
    reveal(spec_token_follows);
    lemma_valid_token_is_next(input, l[k], spec_prev_end(l, k));
}

/// Token `k` is a one-byte separator `c` between tokens `k - 1` and `k + 1`.
proof fn lemma_separator_tokens(input: Seq<u8>, l: Seq<Token>, k: int, c: u8)
    requires
        spec_tokens_follow(input, l),
        1 <= k && k + 1 < l.len(),
        l[k].end == l[k].start + 1,
        input[l[k].start as int] == c,
    ensures
        spec_structural(input, l[k - 1].end as nat, l[k + 1].start as nat, c),
{
    lemma_token_at(input, l, k);
    lemma_token_at(input, l, k + 1);
    let p = l[k].start as nat;
    assert(spec_ws(input, l[k - 1].end as nat, p) && p < l[k + 1].start && input[p as int] == c
        && spec_ws(input, p + 1, l[k + 1].start as nat));
}

/// Token `k` (k >= 1) follows token `k - 1` after whitespace.
proof fn lemma_gap(input: Seq<u8>, l: Seq<Token>, k: int)
    requires
        spec_tokens_follow(input, l),
        1 <= k < l.len(),
    ensures
        l[k - 1].end <= l[k].start,
        spec_ws(input, l[k - 1].end as nat, l[k].start as nat),
        token_content_valid(l[k], input),
        token_content_valid(l[k - 1], input),
{
    lemma_token_at(input, l, k);
    lemma_token_at(input, l, k - 1);
    reveal(spec_token_follows);
    assert(spec_token_follows(input, l, k));
}

/// Soundness for one value.
pub(crate) proof fn lemma_value_sound(input: Seq<u8>, l: Seq<Token>, i: nat, f: nat)
    requires
        spec_tokens_follow(input, l),
        spec_parse_value(input, l, i, f) is Some,
    ensures ({
        let (v, j) = spec_parse_value(input, l, i, f).unwrap();
        &&& i < j <= l.len()
        &&& l[i as int].start < l[j - 1].end
        &&& spec_value(input, l[i as int].start as nat, l[j - 1].end as nat, v)
    }),
    decreases f, l.len() - i, 2nat,
{
    hide(spec_ws);
    let t = l[i as int];
    lemma_token_at(input, l, i as int);
    match t.kind {
        TokenKind::ArrayStart => {
            lemma_array_sound(input, l, i + 1, f);
        },
        TokenKind::ObjectStart => {
            lemma_object_sound(input, l, i + 1, f);
        },
        TokenKind::Number => {
            lemma_number_sound(input, t.start as nat, t.end as nat);
        },
        TokenKind::String => {
            lemma_string_end_bounds(input, (t.start + 1) as nat);
            let decoded = spec_decode_string_token(input, t.start as nat, t.end as nat).unwrap();
            lemma_string_sound(input, t.start as nat, t.end as nat, decoded);
        },
        TokenKind::Null => {
            assert(input.subrange(t.start as int, t.end as int) =~= seq![0x6Eu8, 0x75, 0x6C, 0x6C]);
        },
        TokenKind::True => {
            assert(input.subrange(t.start as int, t.end as int) =~= seq![0x74u8, 0x72, 0x75, 0x65]);
        },
        TokenKind::False => {
            assert(input.subrange(t.start as int, t.end as int) =~= seq![0x66u8, 0x61, 0x6C, 0x73, 0x65]);
        },
        _ => {},
    }
}

/// Soundness for an array whose `[` is token `idx - 1`.
proof fn lemma_array_sound(input: Seq<u8>, l: Seq<Token>, idx: nat, f: nat)
    requires
        spec_tokens_follow(input, l),
        1 <= idx <= l.len(),
        l[idx - 1].kind == TokenKind::ArrayStart,
        spec_parse_array(input, l, idx, f) is Some,
    ensures ({
        let (v, j) = spec_parse_array(input, l, idx, f).unwrap();
        &&& idx < j <= l.len()
        &&& l[idx - 1].start < l[j - 1].end
        &&& spec_value(input, l[idx - 1].start as nat, l[j - 1].end as nat, v)
    }),
    decreases f, l.len() - idx, 1nat,
{
    hide(spec_ws);
    hide(spec_string);
    hide(spec_chars);
    hide(spec_char);
    hide(spec_number);
    hide(spec_literal);
    lemma_token_at(input, l, idx - 1);
    lemma_token_at(input, l, idx as int);
    let a = l[idx - 1].start as nat;
    let (v, j) = spec_parse_array(input, l, idx, f).unwrap();
    if l[idx as int].kind == TokenKind::ArrayEnd {
        let spans: Seq<ValueSpan> = seq![];
        assert(j == idx + 1);
        lemma_gap(input, l, idx as int);
        let b = l[j - 1].end as nat;
        assert(a + 2 <= b && b <= input.len());
        assert(input[a as int] == BEGIN_ARRAY() && input[(b - 1) as int] == END_ARRAY());
        assert(spec_ws(input, a + 1, (b - 1) as nat));
        assert(spec_array_layout(input, a, l[j - 1].end as nat, spans));
        assert(v == JsonValueSpec::Array { elements: Seq::empty() });
        assert(spec_value(input, a, l[j - 1].end as nat, v));
    } else {
        let spans = lemma_elements_sound(input, l, idx, Seq::empty(), f);
        lemma_gap(input, l, idx as int);
        lemma_token_at(input, l, j - 1);
        let elements = v->Array_elements;
        assert(elements.take(0) =~= Seq::<JsonValueSpec>::empty());
        assert(spec_array_layout(input, a, l[j - 1].end as nat, spans));
        assert forall|k: int| 0 <= k < elements.len() implies
            spec_value(input, spans[k].start, spans[k].end, #[trigger] elements[k]) by {
            assert(spec_value(input, spans[k].start, spans[k].end, elements[0 + k]));
        }
        assert(v == JsonValueSpec::Array { elements });
        assert(spans.len() == elements.len());
        assert(spec_value(input, a, l[j - 1].end as nat, v));
    }
}

/// Soundness for array elements from token `idx` on, with `acc` parsed so far.
/// Returns the spans of the remaining elements.
proof fn lemma_elements_sound(
    input: Seq<u8>, l: Seq<Token>, idx: nat, acc: Seq<JsonValueSpec>, f: nat,
) -> (spans: Seq<ValueSpan>)
    requires
        spec_tokens_follow(input, l),
        idx < l.len(),
        spec_parse_array_elements(input, l, idx, acc, f) is Some,
    ensures ({
        let (v, j) = spec_parse_array_elements(input, l, idx, acc, f).unwrap();
        let n = acc.len();
        &&& idx < j <= l.len()
        &&& v is Array
        &&& v->Array_elements.len() == n + spans.len()
        &&& v->Array_elements.take(n as int) == acc
        &&& spans.len() >= 1
        &&& spans[0].start == l[idx as int].start
        &&& forall|k: int| 0 <= k < spans.len() ==> (#[trigger] spans[k]).start < spans[k].end
            && spec_value(input, spans[k].start, spans[k].end, v->Array_elements[n + k])
        &&& forall|k: int| 0 <= k < spans.len() - 1 ==>
            spec_structural(input, (#[trigger] spans[k]).end, spans[k + 1].start, VALUE_SEPARATOR())
        &&& l[j - 1].kind == TokenKind::ArrayEnd
        &&& l[idx as int].start < spans[spans.len() - 1].end <= l[j - 1].start
        &&& spec_ws(input, spans[spans.len() - 1].end, l[j - 1].start as nat)
        &&& input[l[j - 1].start as int] == END_ARRAY()
        &&& l[j - 1].end == l[j - 1].start + 1
    }),
    decreases f, l.len() - idx, 0nat,
{
    hide(spec_ws);
    hide(spec_string);
    hide(spec_chars);
    hide(spec_char);
    hide(spec_number);
    hide(spec_literal);
    let (val, next) = spec_parse_value(input, l, idx, (f - 1) as nat).unwrap();
    lemma_value_sound(input, l, idx, (f - 1) as nat);
    let new_acc = acc + seq![val];
    let span = ValueSpan { start: l[idx as int].start as nat, end: l[next - 1].end as nat };
    lemma_gap(input, l, next as int);
    let (v, j) = spec_parse_array_elements(input, l, idx, acc, f).unwrap();
    if l[next as int].kind == TokenKind::ArrayEnd {
        let spans = seq![span];
        assert(j == next + 1);
        assert(v->Array_elements =~= new_acc);
        assert(new_acc.take(acc.len() as int) =~= acc);
        assert(new_acc[acc.len() as int] == val);
        spans
    } else {
        assert(spec_parse_array_elements(input, l, next + 1, new_acc, f) is Some);
        assert(spec_parse_value(input, l, next + 1, (f - 1) as nat) is Some);
        assert(next + 1 < l.len());
        assert(spec_parse_array_elements(input, l, idx, acc, f)
            == spec_parse_array_elements(input, l, next + 1, new_acc, f));
        let rest = lemma_elements_sound(input, l, next + 1, new_acc, f);
        lemma_separator_tokens(input, l, next as int, VALUE_SEPARATOR());
        lemma_gap(input, l, (next + 1) as int);
        let spans = seq![span] + rest;
        let es = v->Array_elements;
        assert(es.take(acc.len() as int) =~= acc) by {
            assert(es.take(new_acc.len() as int) == new_acc);
            assert forall|k: int| 0 <= k < acc.len() implies es[k] == acc[k] by {
                assert(es.take(new_acc.len() as int)[k] == new_acc[k]);
            }
        }
        assert(es[acc.len() as int] == val) by {
            assert(es.take(new_acc.len() as int)[acc.len() as int] == new_acc[acc.len() as int]);
        }
        assert(spec_structural(input, span.end, rest[0].start, VALUE_SEPARATOR()));
        assert forall|k: int| 0 <= k < spans.len() implies (#[trigger] spans[k]).start < spans[k].end
            && spec_value(input, spans[k].start, spans[k].end, es[acc.len() + k]) by {
            if k > 0 {
                assert(spans[k] == rest[k - 1]);
                assert(es[acc.len() + k] == es[new_acc.len() + (k - 1)]);
            }
        }
        assert forall|k: int| 0 <= k < spans.len() - 1 implies
            spec_structural(input, (#[trigger] spans[k]).end, spans[k + 1].start, VALUE_SEPARATOR()) by {
            if k > 0 {
                assert(spans[k] == rest[k - 1] && spans[k + 1] == rest[k]);
            }
        }
        assert(spans[spans.len() - 1] == rest[rest.len() - 1]);
        spans
    }
}

/// Soundness for an object whose `{` is token `idx - 1`.
proof fn lemma_object_sound(input: Seq<u8>, l: Seq<Token>, idx: nat, f: nat)
    requires
        spec_tokens_follow(input, l),
        1 <= idx <= l.len(),
        l[idx - 1].kind == TokenKind::ObjectStart,
        spec_parse_object(input, l, idx, f) is Some,
    ensures ({
        let (v, j) = spec_parse_object(input, l, idx, f).unwrap();
        &&& idx < j <= l.len()
        &&& l[idx - 1].start < l[j - 1].end
        &&& spec_value(input, l[idx - 1].start as nat, l[j - 1].end as nat, v)
    }),
    decreases f, l.len() - idx, 1nat,
{
    hide(spec_ws);
    hide(spec_string);
    hide(spec_chars);
    hide(spec_char);
    hide(spec_number);
    hide(spec_literal);
    lemma_token_at(input, l, idx - 1);
    lemma_token_at(input, l, idx as int);
    let a = l[idx - 1].start as nat;
    let (v, j) = spec_parse_object(input, l, idx, f).unwrap();
    if l[idx as int].kind == TokenKind::ObjectEnd {
        let spans: Seq<MemberSpan> = seq![];
        assert(j == idx + 1);
        lemma_gap(input, l, idx as int);
        assert(spec_object_layout(input, a, l[j - 1].end as nat, spans));
        assert(v == JsonValueSpec::Object { entries: Seq::empty() });
        assert(spec_distinct_keys(v->Object_entries));
        assert(spec_value(input, a, l[j - 1].end as nat, v));
    } else {
        let spans = lemma_members_sound(input, l, idx, Seq::empty(), f);
        lemma_gap(input, l, idx as int);
        lemma_token_at(input, l, j - 1);
        let entries = v->Object_entries;
        assert(entries.take(0) =~= Seq::<(Seq<u8>, JsonValueSpec)>::empty());
        assert(spec_object_layout(input, a, l[j - 1].end as nat, spans));
        assert forall|k: int| 0 <= k < entries.len() implies {
            &&& spec_string(input, spans[k].key_start, spans[k].key_end, (#[trigger] entries[k]).0)
            &&& spec_value(input, spans[k].value_start, spans[k].value_end, entries[k].1)
        } by {
            assert(entries[k] == entries[0 + k]);
        }
        assert(v == JsonValueSpec::Object { entries });
        assert(spans.len() == entries.len());
        assert(spec_value(input, a, l[j - 1].end as nat, v));
    }
}

/// Soundness for object members from token `idx` on, with `acc` parsed so far.
/// Returns the key and value spans of the remaining members.
proof fn lemma_members_sound(
    input: Seq<u8>, l: Seq<Token>, idx: nat, acc: Seq<(Seq<u8>, JsonValueSpec)>, f: nat,
) -> (spans: Seq<MemberSpan>)
    requires
        spec_tokens_follow(input, l),
        idx < l.len(),
        spec_distinct_keys(acc),
        spec_parse_object_members(input, l, idx, acc, f) is Some,
    ensures ({
        let (v, j) = spec_parse_object_members(input, l, idx, acc, f).unwrap();
        let n = acc.len();
        let es = v->Object_entries;
        &&& idx < j <= l.len()
        &&& v is Object
        &&& es.len() == n + spans.len()
        &&& es.take(n as int) == acc
        &&& spec_distinct_keys(es)
        &&& spans.len() >= 1
        &&& spans[0].key_start == l[idx as int].start
        &&& forall|k: int| 0 <= k < spans.len() ==> {
            &&& (#[trigger] spans[k]).key_start < spans[k].key_end
            &&& spans[k].value_start < spans[k].value_end
            &&& spec_structural(input, spans[k].key_end, spans[k].value_start, NAME_SEPARATOR())
            &&& spec_string(input, spans[k].key_start, spans[k].key_end, es[n + k].0)
            &&& spec_value(input, spans[k].value_start, spans[k].value_end, es[n + k].1)
        }
        &&& forall|k: int| 0 <= k < spans.len() - 1 ==>
            spec_structural(input, (#[trigger] spans[k]).value_end, spans[k + 1].key_start, VALUE_SEPARATOR())
        &&& l[j - 1].kind == TokenKind::ObjectEnd
        &&& l[idx as int].start < spans[spans.len() - 1].value_end <= l[j - 1].start
        &&& spec_ws(input, spans[spans.len() - 1].value_end, l[j - 1].start as nat)
        &&& input[l[j - 1].start as int] == END_OBJECT()
        &&& l[j - 1].end == l[j - 1].start + 1
    }),
    decreases f, l.len() - idx, 0nat,
{
    hide(spec_ws);
    hide(spec_string);
    hide(spec_chars);
    hide(spec_char);
    hide(spec_number);
    hide(spec_literal);
    let kt = l[idx as int];
    lemma_token_at(input, l, idx as int);
    lemma_token_at(input, l, (idx + 1) as int);
    lemma_string_end_bounds(input, (kt.start + 1) as nat);
    let key = spec_decode_string_token(input, kt.start as nat, kt.end as nat).unwrap();
    lemma_string_sound(input, kt.start as nat, kt.end as nat, key);
    let (val, next) = spec_parse_value(input, l, idx + 2, (f - 1) as nat).unwrap();
    lemma_value_sound(input, l, idx + 2, (f - 1) as nat);
    let new_acc = acc + seq![(key, val)];
    lemma_gap(input, l, next as int);
    let span = MemberSpan {
        key_start: kt.start as nat,
        key_end: kt.end as nat,
        value_start: l[(idx + 2) as int].start as nat,
        value_end: l[next - 1].end as nat,
    };
    lemma_separator_tokens(input, l, (idx + 1) as int, NAME_SEPARATOR());
    lemma_gap(input, l, (idx + 1) as int);
    lemma_gap(input, l, (idx + 2) as int);
    assert(spec_structural(input, span.key_end, span.value_start, NAME_SEPARATOR()));
    assert(spec_distinct_keys(new_acc)) by {
        assert forall|x: int, y: int| 0 <= x < y < new_acc.len() implies
            !(#[trigger] new_acc[x].0 =~= #[trigger] new_acc[y].0) by {
            if y == acc.len() {
                assert(new_acc[x] == acc[x]);
            } else {
                assert(new_acc[x] == acc[x] && new_acc[y] == acc[y]);
            }
        }
    }
    let (v, j) = spec_parse_object_members(input, l, idx, acc, f).unwrap();
    if l[next as int].kind == TokenKind::ObjectEnd {
        let spans = seq![span];
        assert(j == next + 1);
        assert(v->Object_entries =~= new_acc);
        assert(new_acc.take(acc.len() as int) =~= acc);
        assert(new_acc[acc.len() as int] == (key, val));
        spans
    } else {
        assert(next + 1 < l.len());
        assert(spec_parse_object_members(input, l, idx, acc, f)
            == spec_parse_object_members(input, l, next + 1, new_acc, f));
        let rest = lemma_members_sound(input, l, next + 1, new_acc, f);
        lemma_separator_tokens(input, l, next as int, VALUE_SEPARATOR());
        lemma_gap(input, l, (next + 1) as int);
        let spans = seq![span] + rest;
        let es = v->Object_entries;
        assert(es.take(acc.len() as int) =~= acc) by {
            assert forall|k: int| 0 <= k < acc.len() implies es[k] == acc[k] by {
                assert(es.take(new_acc.len() as int)[k] == new_acc[k]);
            }
        }
        assert(es[acc.len() as int] == (key, val)) by {
            assert(es.take(new_acc.len() as int)[acc.len() as int] == new_acc[acc.len() as int]);
        }
        assert(spec_structural(input, span.value_end, rest[0].key_start, VALUE_SEPARATOR()));
        assert forall|k: int| 0 <= k < spans.len() implies {
            &&& (#[trigger] spans[k]).key_start < spans[k].key_end
            &&& spans[k].value_start < spans[k].value_end
            &&& spec_structural(input, spans[k].key_end, spans[k].value_start, NAME_SEPARATOR())
            &&& spec_string(input, spans[k].key_start, spans[k].key_end, es[acc.len() + k].0)
            &&& spec_value(input, spans[k].value_start, spans[k].value_end, es[acc.len() + k].1)
        } by {
            if k > 0 {
                assert(spans[k] == rest[k - 1]);
                assert(es[acc.len() + k] == es[new_acc.len() + (k - 1)]);
            }
        }
        assert forall|k: int| 0 <= k < spans.len() - 1 implies
            spec_structural(input, (#[trigger] spans[k]).value_end, spans[k + 1].key_start, VALUE_SEPARATOR()) by {
            if k > 0 {
                assert(spans[k] == rest[k - 1] && spans[k + 1] == rest[k]);
            }
        }
        assert(spans[spans.len() - 1] == rest[rest.len() - 1]);
        spans
    }
}

// =============================================================================
// Whole texts
// =============================================================================

/// Soundness: a token-level parse of a tokenization of `input` is a JSON text.
pub(crate) proof fn lemma_json_text_sound(input: Seq<u8>, tokens: Seq<Token>)
    requires
        spec_is_tokenization_of(input, tokens),
        spec_parse_json(input, tokens) is Some,
    ensures
        spec_json_text(input, spec_parse_json(input, tokens).unwrap()),
{
    lemma_tokenization_follows(input, tokens);
    let n = tokens.len();
    lemma_value_sound(input, tokens, 0, n);
    let s = spec_parse_json(input, tokens).unwrap();
    lemma_token_at(input, tokens, 0);
    let a = tokens[0].start as nat;
    let b = tokens[n - 1].end as nat;
    assert(spec_ws(input, 0, a));
    assert(spec_ws(input, b, input.len()));
    assert(spec_value(input, a, b, s));
}

/// The per-token facts of a tokenization (see `spec_token_follows`), and that
/// the bytes after the last token are whitespace.
pub(crate) proof fn lemma_tokenization_follows(input: Seq<u8>, tokens: Seq<Token>)
    requires
        spec_is_tokenization_of(input, tokens),
    ensures
        spec_tokens_follow(input, tokens),
        spec_prev_end(tokens, tokens.len() as int) <= input.len(),
        forall|k: int| spec_prev_end(tokens, tokens.len() as int) <= k < input.len()
            ==> spec_is_whitespace(#[trigger] input[k]),
{
    assert forall|i: int| 0 <= i < tokens.len() implies #[trigger] spec_token_follows(input, tokens, i) by {
        reveal(spec_token_follows);
        assert(tokens[i].start >= 0);
        if i > 0 {
            assert(tokens[i - 1].end <= tokens[i].start);
        }
    }
}

/// Completeness: the canonical tokens of a JSON text parse to its value, the
/// text is tokenizable, and the tokenizer's depth counter never exceeds the
/// value's nesting depth.
pub(crate) proof fn lemma_json_text_complete(input: Seq<u8>, s: JsonValueSpec)
    requires
        input.len() <= usize::MAX,
        spec_json_text(input, s),
    ensures
        spec_parse_json(input, spec_lex_from(input, 0)) == Some(s),
        spec_tokenizable(input),
        forall|d: nat, m: int|
            #![trigger spec_depth_le(s, d), spec_depth_counter(spec_lex_from(input, 0).take(m))]
            spec_depth_le(s, d) && 0 <= m <= spec_lex_from(input, 0).len() ==>
            spec_depth_counter(spec_lex_from(input, 0).take(m)) <= d,
{
    let (a, b) = choose|a: nat, b: nat| #[trigger] spec_ws(input, 0, a) && spec_value(input, a, b, s)
        && #[trigger] spec_ws(input, b, input.len());
    let l = spec_lex_from(input, 0);
    lemma_lex_ws(input, 0, a);
    lemma_lex_ws(input, b, input.len());
    assert(spec_lex_from(input, input.len()) =~= Seq::<Token>::empty()) by {
        lemma_skip_ws_exact(input, input.len(), input.len());
    }
    assert(spec_tokenizable_from(input, input.len())) by {
        lemma_skip_ws_exact(input, input.len(), input.len());
    }
    if b < input.len() {
        assert(spec_is_whitespace(input[b as int]));
    }
    assert(l.skip(0) =~= l);
    let j = lemma_value_complete(input, a, b, s, l, 0);
    assert(j == l.len()) by {
        assert(l.skip(j).len() == 0);
    }
    assert(spec_parse_value(input, l, 0, l.len()) == Some((s, l.len())));
    assert(l.take(0) =~= Seq::<Token>::empty());
    assert forall|d: nat, m: int|
        #![trigger spec_depth_le(s, d), spec_depth_counter(spec_lex_from(input, 0).take(m))]
        spec_depth_le(s, d) && 0 <= m <= spec_lex_from(input, 0).len() implies
        spec_depth_counter(spec_lex_from(input, 0).take(m)) <= d by {
        assert(spec_depth_counter(l.take(m)) <= spec_depth_counter(l.take(0)) + d);
    }
}

/// The grammar is unambiguous: a JSON text denotes exactly one value.
pub(crate) proof fn lemma_json_text_unique(input: Seq<u8>, s1: JsonValueSpec, s2: JsonValueSpec)
    requires
        input.len() <= usize::MAX,
        spec_json_text(input, s1),
        spec_json_text(input, s2),
    ensures
        s1 == s2,
{
    lemma_json_text_complete(input, s1);
    lemma_json_text_complete(input, s2);
}

/// No JSON text within the nesting limit is rejected by the tokenizer.
pub(crate) proof fn lemma_tokenize_err_no_text(input: Seq<u8>)
    requires
        input.len() <= usize::MAX,
        !spec_tokenizable(input) || exists|k: int|
            0 < k <= spec_lex_from(input, 0).len()
            && #[trigger] spec_depth_counter(spec_lex_from(input, 0).take(k)) > MAX_NESTING_DEPTH,
    ensures
        forall|s: JsonValueSpec|
            #[trigger] spec_json_text(input, s) ==> !spec_depth_le(s, MAX_NESTING_DEPTH as nat),
{
    assert forall|s: JsonValueSpec| #[trigger] spec_json_text(input, s)
        implies !spec_depth_le(s, MAX_NESTING_DEPTH as nat) by {
        lemma_json_text_complete(input, s);
        if spec_tokenizable(input) && spec_depth_le(s, MAX_NESTING_DEPTH as nat) {
            let lex = spec_lex_from(input, 0);
            let k = choose|k: int| 0 < k <= lex.len()
                && #[trigger] spec_depth_counter(lex.take(k)) > MAX_NESTING_DEPTH;
            assert(spec_depth_counter(lex.take(k)) <= MAX_NESTING_DEPTH as nat);
        }
    }
}

/// Every tokenization of a JSON text parses to its value.
pub(crate) proof fn lemma_tokenization_parses_text(input: Seq<u8>, tokens: Seq<Token>)
    requires
        input.len() <= usize::MAX,
        spec_is_tokenization_of(input, tokens),
    ensures
        forall|s: JsonValueSpec| #[trigger] spec_json_text(input, s) ==>
            spec_parse_json(input, tokens) == Some(s),
{
    lemma_tokenization_unique(input, tokens);
    assert forall|s: JsonValueSpec| #[trigger] spec_json_text(input, s) implies
        spec_parse_json(input, tokens) == Some(s) by {
        lemma_json_text_complete(input, s);
    }
}

} // verus!

//! The canonical token stream of an input, and lemmas tying tokenizations,
//! `spec_tokenizable_from` and the tokenizer's depth counter to it.

use crate::byte_specs::*;
use crate::tokenizer::*;
use vstd::prelude::*;

verus! {

/// The kind of the token that starts with byte `b`, when one does.
pub open spec fn spec_kind_of_byte(b: u8) -> TokenKind {
    if b == BEGIN_ARRAY() { TokenKind::ArrayStart }
    else if b == END_ARRAY() { TokenKind::ArrayEnd }
    else if b == BEGIN_OBJECT() { TokenKind::ObjectStart }
    else if b == END_OBJECT() { TokenKind::ObjectEnd }
    else if b == VALUE_SEPARATOR() { TokenKind::Comma }
    else if b == NAME_SEPARATOR() { TokenKind::Colon }
    else if b == LOWER_T() { TokenKind::True }
    else if b == LOWER_F() { TokenKind::False }
    else if b == LOWER_N() { TokenKind::Null }
    else if b == QUOTATION_MARK() { TokenKind::String }
    else { TokenKind::Number }
}

/// The tokens the tokenizer produces from `pos` on, up to EOF or the first error.
pub open spec fn spec_lex_from(input: Seq<u8>, pos: nat) -> Seq<Token>
    decreases input.len() - pos,
{
    match spec_next_token(input, pos) {
        Some((s, e)) => if pos < e && e <= input.len() {
            seq![Token { kind: spec_kind_of_byte(input[s as int]), start: s as usize, end: e as usize }]
                + spec_lex_from(input, e)
        } else {
            seq![]
        },
        None => seq![],
    }
}

/// The tokenizer's nesting counter after `tokens`.
pub open spec fn spec_depth_counter(tokens: Seq<Token>) -> nat
    decreases tokens.len(),
{
    if tokens.len() == 0 {
        0
    } else {
        let c = spec_depth_counter(tokens.drop_last());
        match tokens.last().kind {
            TokenKind::ArrayStart | TokenKind::ObjectStart => c + 1,
            TokenKind::ArrayEnd | TokenKind::ObjectEnd => if c > 0 { (c - 1) as nat } else { 0 },
            _ => c,
        }
    }
}

/// One step of `spec_depth_counter` over a prefix of `tokens`.
pub(crate) proof fn lemma_depth_counter_step(tokens: Seq<Token>, m: int)
    requires
        0 <= m < tokens.len(),
    ensures
        spec_depth_counter(tokens.take(m + 1)) == ({
            let c = spec_depth_counter(tokens.take(m));
            match tokens[m].kind {
                TokenKind::ArrayStart | TokenKind::ObjectStart => c + 1,
                TokenKind::ArrayEnd | TokenKind::ObjectEnd => if c > 0 { (c - 1) as nat } else { 0 },
                _ => c,
            }
        }),
{
    assert(tokens.take(m + 1).drop_last() =~= tokens.take(m));
}

// =============================================================================
// Whitespace skipping
// =============================================================================

/// `spec_skip_whitespace` from `p` stops at `q` when `[p, q)` is whitespace and
/// `q` is EOF or not whitespace.
pub(crate) proof fn lemma_skip_ws_exact(input: Seq<u8>, p: nat, q: nat)
    requires
        p <= q <= input.len(),
        forall|k: int| p <= k < q ==> spec_is_whitespace(#[trigger] input[k]),
        q < input.len() ==> !spec_is_whitespace(input[q as int]),
    ensures
        spec_skip_whitespace(input, p) == q,
    decreases q - p,
{
    if p < q {
        lemma_skip_ws_exact(input, p + 1, q);
    }
}

/// Skipping whitespace from `p` or from a later `q` reached through whitespace
/// gives the same next token, token stream, and tokenizability.
pub(crate) proof fn lemma_ws_skip_same(input: Seq<u8>, p: nat, q: nat)
    requires
        p <= q <= input.len(),
        forall|k: int| p <= k < q ==> spec_is_whitespace(#[trigger] input[k]),
    ensures
        spec_next_token(input, p) == spec_next_token(input, q),
        spec_lex_from(input, p) == spec_lex_from(input, q),
        spec_tokenizable_from(input, p) == spec_tokenizable_from(input, q),
    decreases q - p,
{
    if p < q {
        lemma_ws_skip_same(input, p + 1, q);
        assert(spec_skip_whitespace(input, p) == spec_skip_whitespace(input, p + 1));
        assert(spec_next_token(input, p) == spec_next_token(input, p + 1));
        lemma_skip_whitespace_geq(input, q);
        if let Some((s, e)) = spec_next_token(input, p) {
            assert(s >= q);
            lemma_next_token_bounds(input, q);
        }
    }
}

/// A token found by `spec_next_token` starts at or after `pos` and is non-empty.
pub(crate) proof fn lemma_next_token_bounds(input: Seq<u8>, pos: nat)
    requires
        pos <= input.len(),
        spec_next_token(input, pos) is Some,
    ensures ({
        let (s, e) = spec_next_token(input, pos).unwrap();
        &&& pos <= s && s < e && e <= input.len()
        &&& s == spec_skip_whitespace(input, pos)
    }),
{
    lemma_skip_whitespace_geq(input, pos);
    lemma_skip_whitespace_bounded(input, pos);
    let s = spec_skip_whitespace(input, pos);
    let b = input[s as int];
    if b == DASH() || spec_is_ascii_digit(b) {
        lemma_number_end_bounds(input, s);
    } else if b == QUOTATION_MARK() {
        lemma_string_end_bound(input, s + 1);
    }
}

/// `spec_number_end` from `pos` ends after `pos`, within the input.
proof fn lemma_number_end_bounds(input: Seq<u8>, pos: nat)
    requires
        pos <= input.len(),
        spec_number_end(input, pos) is Some,
    ensures
        pos < spec_number_end(input, pos).unwrap() <= input.len(),
{
    let m0: nat = if pos < input.len() && input[pos as int] == DASH() { (pos + 1) as nat } else { pos };
    lemma_consume_digits_geq(input, m0 + 1);
    lemma_consume_digits_bounded(input, m0 + 1);
    let m1 = spec_int_part_end(input, m0).unwrap();
    if m1 < input.len() && input[m1 as int] == DOT() {
        lemma_consume_digits_bounded(input, m1 + 1);
        lemma_consume_digits_geq(input, m1 + 1);
    }
    let m2 = spec_frac_part_end(input, m1).unwrap();
    if m2 < input.len() && (input[m2 as int] == LOWER_E() || input[m2 as int] == UPPER_E()) {
        lemma_consume_digits_bounded(input, m2 + 1);
        lemma_consume_digits_bounded(input, m2 + 2);
        lemma_consume_digits_geq(input, m2 + 1);
        lemma_consume_digits_geq(input, m2 + 2);
    }
}

/// `spec_string_end` from `q` ends after `q`, within the input.
proof fn lemma_string_end_bound(input: Seq<u8>, q: nat)
    requires
        spec_string_end(input, q) is Some,
    ensures
        q < spec_string_end(input, q).unwrap() <= input.len(),
{
    crate::lexical_lemmas::lemma_string_end_bounds(input, q);
}

// =============================================================================
// Tokens and the canonical token stream
// =============================================================================

/// A token whose content is valid is what `spec_next_token` finds when
/// scanning from any `p` separated from it by whitespace, and its kind is
/// determined by its first byte.
pub(crate) proof fn lemma_valid_token_is_next(input: Seq<u8>, t: Token, p: nat)
    requires
        token_content_valid(t, input),
        p <= t.start,
        forall|k: int| p <= k < t.start ==> spec_is_whitespace(#[trigger] input[k]),
    ensures
        spec_next_token(input, p) == Some((t.start as nat, t.end as nat)),
        t.kind == spec_kind_of_byte(input[t.start as int]),
        !spec_is_whitespace(input[t.start as int]),
{
    lemma_skip_ws_exact(input, p, t.start as nat);
}

/// The end of token `i - 1`, or 0 for the first token.
pub open spec fn spec_prev_end(tokens: Seq<Token>, i: int) -> nat {
    if i == 0 { 0nat } else { tokens[i - 1].end as nat }
}

/// Token `i` is valid and separated from the previous token by whitespace.
#[verifier::opaque]
pub open spec fn spec_token_follows(input: Seq<u8>, tokens: Seq<Token>, i: int) -> bool {
    &&& token_content_valid(tokens[i], input)
    &&& spec_prev_end(tokens, i) <= tokens[i].start
    &&& forall|k: int| spec_prev_end(tokens, i) <= k < tokens[i].start ==> spec_is_whitespace(#[trigger] input[k])
}

/// Every tokenization of `input` is its canonical token stream.
pub(crate) proof fn lemma_tokenization_unique(input: Seq<u8>, tokens: Seq<Token>)
    requires
        spec_is_tokenization_of(input, tokens),
    ensures
        tokens == spec_lex_from(input, 0),
{
    assert forall|i: int| 0 <= i < tokens.len() implies #[trigger] spec_token_follows(input, tokens, i) by {
        reveal(spec_token_follows);
        assert(tokens[i].start >= 0);
        if i > 0 {
            assert(tokens[i - 1].end <= tokens[i].start);
        }
    }
    let p = spec_prev_end(tokens, tokens.len() as int);
    assert(forall|k: int| p <= k < input.len() ==> spec_is_whitespace(#[trigger] input[k]));
    lemma_tokenization_suffix(input, tokens, 0);
    assert(tokens.skip(0) =~= tokens);
}

proof fn lemma_tokenization_suffix(input: Seq<u8>, tokens: Seq<Token>, i: int)
    requires
        forall|i: int| 0 <= i < tokens.len() ==> #[trigger] spec_token_follows(input, tokens, i),
        spec_prev_end(tokens, tokens.len() as int) <= input.len(),
        forall|k: int| spec_prev_end(tokens, tokens.len() as int) <= k < input.len()
            ==> spec_is_whitespace(#[trigger] input[k]),
        0 <= i <= tokens.len(),
    ensures
        tokens.skip(i) == spec_lex_from(input, spec_prev_end(tokens, i)),
    decreases tokens.len() - i,
{
    let p = spec_prev_end(tokens, i);
    if i == tokens.len() {
        assert(tokens.skip(i).len() == 0);
        lemma_skip_ws_exact(input, p, input.len());
        assert(spec_next_token(input, p) is None);
    } else {
        let t = tokens[i];
        assert(spec_token_follows(input, tokens, i));
        reveal(spec_token_follows);
        lemma_valid_token_is_next(input, t, p);
        lemma_tokenization_suffix(input, tokens, i + 1);
        assert(tokens.skip(i) =~= seq![t] + tokens.skip(i + 1));
    }
}

/// The first canonical token from `pos`, when there is one.
pub(crate) proof fn lemma_lex_from_unfold(input: Seq<u8>, pos: nat)
    requires
        pos <= input.len(),
        spec_next_token(input, pos) is Some,
    ensures ({
        let (s, e) = spec_next_token(input, pos).unwrap();
        spec_lex_from(input, pos) == seq![Token {
            kind: spec_kind_of_byte(input[s as int]), start: s as usize, end: e as usize,
        }] + spec_lex_from(input, e)
    }),
{
    lemma_next_token_bounds(input, pos);
}

/// Appending the next token found from `pos` keeps `tokens` a prefix of the
/// canonical token stream, and steps the depth counter by that token.
pub(crate) proof fn lemma_lex_push(input: Seq<u8>, tokens: Seq<Token>, pos: nat, token: Token)
    requires
        pos <= input.len(),
        tokens + spec_lex_from(input, pos) == spec_lex_from(input, 0),
        token_content_valid(token, input),
        pos <= token.start,
        forall|k: int| pos <= k < token.start ==> spec_is_whitespace(#[trigger] input[k]),
    ensures ({
        let pushed = tokens.push(token);
        &&& pushed + spec_lex_from(input, token.end as nat) == spec_lex_from(input, 0)
        &&& spec_lex_from(input, 0).take(pushed.len() as int) == pushed
        &&& pushed.len() <= spec_lex_from(input, 0).len()
        &&& spec_depth_counter(pushed) == ({
            let c = spec_depth_counter(tokens);
            match token.kind {
                TokenKind::ArrayStart | TokenKind::ObjectStart => c + 1,
                TokenKind::ArrayEnd | TokenKind::ObjectEnd => if c > 0 { (c - 1) as nat } else { 0 },
                _ => c,
            }
        })
    }),
{
    lemma_valid_token_is_next(input, token, pos);
    lemma_lex_from_unfold(input, pos);
    let lex = spec_lex_from(input, 0);
    let pushed = tokens.push(token);
    assert(pushed + spec_lex_from(input, token.end as nat) =~= lex);
    assert(lex.take(pushed.len() as int) =~= pushed) by {
        assert forall|k: int| 0 <= k < pushed.len() implies lex[k] == pushed[k] by {
            assert(lex[k] == (pushed + spec_lex_from(input, token.end as nat))[k]);
        }
    }
    assert(pushed.drop_last() =~= tokens);
}

} // verus!

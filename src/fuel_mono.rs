use crate::json_spec::*;
use crate::tokenizer::*;
use vstd::prelude::*;

verus! {

// =============================================================================
// Fuel lemmas for the parsing spec
//
// Monotonicity: increasing fuel never changes a successful parse result. This
// connects the exec parser (which uses a fixed gas for all siblings) to the
// spec (which tracks fuel).
//
// Sufficiency: a successful parse that consumes `k` tokens succeeds with the
// same result for any fuel >= `k`. So the fuel `tokens.len()` used by
// `spec_parse_json` is enough for any token stream that parses with some fuel.
// =============================================================================

/// Lemma: if spec_parse_value succeeds with fuel `f`, it returns the same result
/// with any fuel `f' >= f`.
pub(crate) proof fn lemma_parse_value_fuel_mono(input: Seq<u8>, tokens: Seq<Token>, idx: nat, f: nat, f2: nat)
    requires
        f <= f2,
        spec_parse_value(input, tokens, idx, f) is Some,
    ensures
        spec_parse_value(input, tokens, idx, f2) == spec_parse_value(input, tokens, idx, f),
    decreases f, tokens.len() - idx, 2nat,
{
    if f == 0 || idx >= tokens.len() {
        return;
    }
    let token = tokens[idx as int];
    match token.kind {
        TokenKind::Null | TokenKind::True | TokenKind::False | TokenKind::Number => {},
        TokenKind::String => {},
        TokenKind::ArrayStart => {
            lemma_parse_array_fuel_mono(input, tokens, idx + 1, f, f2);
        },
        TokenKind::ObjectStart => {
            lemma_parse_object_fuel_mono(input, tokens, idx + 1, f, f2);
        },
        _ => {},
    }
}

/// Lemma: fuel monotonicity for spec_parse_array.
pub(crate) proof fn lemma_parse_array_fuel_mono(input: Seq<u8>, tokens: Seq<Token>, idx: nat, f: nat, f2: nat)
    requires
        f <= f2,
        spec_parse_array(input, tokens, idx, f) is Some,
    ensures
        spec_parse_array(input, tokens, idx, f2) == spec_parse_array(input, tokens, idx, f),
    decreases f, tokens.len() - idx, 1nat,
{
    if f == 0 || idx >= tokens.len() {
        return;
    }
    if tokens[idx as int].kind == (TokenKind::ArrayEnd) {
        return;
    }
    lemma_parse_array_elements_fuel_mono(input, tokens, idx, Seq::empty(), f, f2);
}

/// Lemma: fuel monotonicity for spec_parse_array_elements.
pub(crate) proof fn lemma_parse_array_elements_fuel_mono(
    input: Seq<u8>, tokens: Seq<Token>, idx: nat, acc: Seq<JsonValueSpec>, f: nat, f2: nat,
)
    requires
        f <= f2,
        spec_parse_array_elements(input, tokens, idx, acc, f) is Some,
    ensures
        spec_parse_array_elements(input, tokens, idx, acc, f2)
            == spec_parse_array_elements(input, tokens, idx, acc, f),
    decreases f, tokens.len() - idx, 0nat,
{
    if f == 0 {
        return;
    }
    lemma_parse_value_fuel_mono(input, tokens, idx, (f - 1) as nat, (f2 - 1) as nat);
    match spec_parse_value(input, tokens, idx, (f - 1) as nat) {
        None => {},
        Some((val, next)) => {
            let new_acc = acc + seq![val];
            if next >= tokens.len() {
            } else if tokens[next as int].kind == (TokenKind::ArrayEnd) {
            } else if tokens[next as int].kind == (TokenKind::Comma) {
                if next + 1 <= idx {
                } else {
                    lemma_parse_array_elements_fuel_mono(input, tokens, next + 1, new_acc, f, f2);
                }
            }
        },
    }
}

/// Lemma: fuel monotonicity for spec_parse_object.
pub(crate) proof fn lemma_parse_object_fuel_mono(input: Seq<u8>, tokens: Seq<Token>, idx: nat, f: nat, f2: nat)
    requires
        f <= f2,
        spec_parse_object(input, tokens, idx, f) is Some,
    ensures
        spec_parse_object(input, tokens, idx, f2) == spec_parse_object(input, tokens, idx, f),
    decreases f, tokens.len() - idx, 1nat,
{
    if f == 0 || idx >= tokens.len() {
        return;
    }
    if tokens[idx as int].kind == (TokenKind::ObjectEnd) {
        return;
    }
    lemma_parse_object_members_fuel_mono(input, tokens, idx, Seq::empty(), f, f2);
}

/// Lemma: fuel monotonicity for spec_parse_object_members.
pub(crate) proof fn lemma_parse_object_members_fuel_mono(
    input: Seq<u8>, tokens: Seq<Token>, idx: nat, acc: Seq<(Seq<u8>, JsonValueSpec)>, f: nat, f2: nat,
)
    requires
        f <= f2,
        spec_parse_object_members(input, tokens, idx, acc, f) is Some,
    ensures
        spec_parse_object_members(input, tokens, idx, acc, f2)
            == spec_parse_object_members(input, tokens, idx, acc, f),
    decreases f, tokens.len() - idx, 0nat,
{
    if f == 0 || idx >= tokens.len() {
        return;
    }
    if !(tokens[idx as int].kind == (TokenKind::String)) {
        return;
    }
    let key_token = tokens[idx as int];
    match spec_decode_string_token(input, key_token.start as nat, key_token.end as nat) {
        None => {},
        Some(decoded_key) => {
            if spec_key_exists(acc, decoded_key) {
                return;
            }
            let after_key = idx + 1;
            if after_key >= tokens.len() {
                return;
            }
            if !(tokens[after_key as int].kind == (TokenKind::Colon)) {
                return;
            }
            let after_colon = after_key + 1;
            lemma_parse_value_fuel_mono(input, tokens, after_colon, (f - 1) as nat, (f2 - 1) as nat);
            match spec_parse_value(input, tokens, after_colon, (f - 1) as nat) {
                None => {},
                Some((val, next)) => {
                    let new_acc = acc + seq![(decoded_key, val)];
                    if next >= tokens.len() {
                    } else if tokens[next as int].kind == (TokenKind::ObjectEnd) {
                    } else if tokens[next as int].kind == (TokenKind::Comma) {
                        if next + 1 <= idx {
                        } else {
                            lemma_parse_object_members_fuel_mono(input, tokens, next + 1, new_acc, f, f2);
                        }
                    }
                },
            }
        },
    }
}

/// Lemma: a successful `spec_parse_value` from `idx` returns the same result with
/// any fuel `g` at least the number of tokens it consumes.
pub(crate) proof fn lemma_parse_value_fuel_sufficient(input: Seq<u8>, tokens: Seq<Token>, idx: nat, f: nat, g: nat)
    requires
        spec_parse_value(input, tokens, idx, f) is Some,
        g >= spec_parse_value(input, tokens, idx, f).unwrap().1 - idx,
    ensures
        spec_parse_value(input, tokens, idx, f).unwrap().1 > idx,
        spec_parse_value(input, tokens, idx, g) == spec_parse_value(input, tokens, idx, f),
    decreases f, tokens.len() - idx, 2nat,
{
    let token = tokens[idx as int];
    match token.kind {
        TokenKind::ArrayStart => {
            lemma_parse_array_fuel_sufficient(input, tokens, idx + 1, f, g);
        },
        TokenKind::ObjectStart => {
            lemma_parse_object_fuel_sufficient(input, tokens, idx + 1, f, g);
        },
        _ => {},
    }
}

/// Lemma: fuel sufficiency for spec_parse_array. `idx` is the position after
/// `[`, so the array consumes `end - idx + 1` tokens.
pub(crate) proof fn lemma_parse_array_fuel_sufficient(input: Seq<u8>, tokens: Seq<Token>, idx: nat, f: nat, g: nat)
    requires
        spec_parse_array(input, tokens, idx, f) is Some,
        g >= spec_parse_array(input, tokens, idx, f).unwrap().1 - idx + 1,
    ensures
        spec_parse_array(input, tokens, idx, f).unwrap().1 > idx,
        spec_parse_array(input, tokens, idx, g) == spec_parse_array(input, tokens, idx, f),
    decreases f, tokens.len() - idx, 1nat,
{
    if tokens[idx as int].kind != (TokenKind::ArrayEnd) {
        lemma_parse_array_elements_fuel_sufficient(input, tokens, idx, Seq::empty(), f, g);
    }
}

/// Lemma: fuel sufficiency for spec_parse_array_elements. `idx` is the position
/// of the next element; `end - idx` bounds the tokens of every remaining element.
pub(crate) proof fn lemma_parse_array_elements_fuel_sufficient(
    input: Seq<u8>, tokens: Seq<Token>, idx: nat, acc: Seq<JsonValueSpec>, f: nat, g: nat,
)
    requires
        spec_parse_array_elements(input, tokens, idx, acc, f) is Some,
        g >= spec_parse_array_elements(input, tokens, idx, acc, f).unwrap().1 - idx,
    ensures
        spec_parse_array_elements(input, tokens, idx, acc, f).unwrap().1 >= idx + 2,
        spec_parse_array_elements(input, tokens, idx, acc, g)
            == spec_parse_array_elements(input, tokens, idx, acc, f),
    decreases f, tokens.len() - idx, 0nat,
{
    let (val, next) = spec_parse_value(input, tokens, idx, (f - 1) as nat).unwrap();
    let new_acc = acc + seq![val];
    if tokens[next as int].kind == (TokenKind::Comma) {
        lemma_parse_array_elements_fuel_sufficient(input, tokens, next + 1, new_acc, f, g);
    }
    lemma_parse_value_fuel_sufficient(input, tokens, idx, (f - 1) as nat, (g - 1) as nat);
}

/// Lemma: fuel sufficiency for spec_parse_object. `idx` is the position after
/// `{`, so the object consumes `end - idx + 1` tokens.
pub(crate) proof fn lemma_parse_object_fuel_sufficient(input: Seq<u8>, tokens: Seq<Token>, idx: nat, f: nat, g: nat)
    requires
        spec_parse_object(input, tokens, idx, f) is Some,
        g >= spec_parse_object(input, tokens, idx, f).unwrap().1 - idx + 1,
    ensures
        spec_parse_object(input, tokens, idx, f).unwrap().1 > idx,
        spec_parse_object(input, tokens, idx, g) == spec_parse_object(input, tokens, idx, f),
    decreases f, tokens.len() - idx, 1nat,
{
    if tokens[idx as int].kind != (TokenKind::ObjectEnd) {
        lemma_parse_object_members_fuel_sufficient(input, tokens, idx, Seq::empty(), f, g);
    }
}

/// Lemma: fuel sufficiency for spec_parse_object_members. `idx` is the position
/// of the next key; `end - idx` bounds the tokens of every remaining value.
pub(crate) proof fn lemma_parse_object_members_fuel_sufficient(
    input: Seq<u8>, tokens: Seq<Token>, idx: nat, acc: Seq<(Seq<u8>, JsonValueSpec)>, f: nat, g: nat,
)
    requires
        spec_parse_object_members(input, tokens, idx, acc, f) is Some,
        g >= spec_parse_object_members(input, tokens, idx, acc, f).unwrap().1 - idx,
    ensures
        spec_parse_object_members(input, tokens, idx, acc, f).unwrap().1 >= idx + 2,
        spec_parse_object_members(input, tokens, idx, acc, g)
            == spec_parse_object_members(input, tokens, idx, acc, f),
    decreases f, tokens.len() - idx, 0nat,
{
    let key_token = tokens[idx as int];
    let decoded_key = spec_decode_string_token(input, key_token.start as nat, key_token.end as nat).unwrap();
    let after_colon = idx + 2;
    let (val, next) = spec_parse_value(input, tokens, after_colon, (f - 1) as nat).unwrap();
    let new_acc = acc + seq![(decoded_key, val)];
    if tokens[next as int].kind == (TokenKind::Comma) {
        lemma_parse_object_members_fuel_sufficient(input, tokens, next + 1, new_acc, f, g);
    }
    lemma_parse_value_fuel_sufficient(input, tokens, after_colon, (f - 1) as nat, (g - 1) as nat);
}

/// Theorem: if the token stream parses as one value consuming all tokens with
/// some fuel `f`, then `spec_parse_json` (which uses fuel `tokens.len()`)
/// returns that value.
pub(crate) proof fn lemma_parse_json_fuel_sufficient(input: Seq<u8>, tokens: Seq<Token>, f: nat)
    requires
        spec_parse_value(input, tokens, 0, f) is Some,
        spec_parse_value(input, tokens, 0, f).unwrap().1 == tokens.len(),
    ensures
        spec_parse_json(input, tokens) == Some(spec_parse_value(input, tokens, 0, f).unwrap().0),
{
    lemma_parse_value_fuel_sufficient(input, tokens, 0, f, tokens.len());
}

} // verus!

use crate::dedup::slices_equal;
use crate::escape::{decode_json_escapes_bytes, DecodeResult};
use crate::json_spec::*;
use crate::grammar_proofs::*;
use crate::grammar_spec::*;
use crate::token_lemmas::*;
use crate::tokenizer::{self, tokenize_all, Token, TokenKind, TokenizeError, MAX_NESTING_DEPTH};
use vstd::prelude::*;

verus! {

// =============================================================================
// JSON Value tree
// =============================================================================

pub enum JsonValue {
    Null { start: usize, end: usize },
    Bool { val: bool, start: usize, end: usize },
    Number { start: usize, end: usize },
    String { start: usize, end: usize, decoded: Vec<u8> },
    Array { elements: Vec<JsonValue>, start: usize, end: usize },
    Object { entries: Vec<ObjectEntry>, start: usize, end: usize },
}

pub struct ObjectEntry {
    pub key_start: usize,
    pub key_end: usize,
    /// The decoded key bytes (escape sequences resolved to UTF-8)
    pub decoded_key: Vec<u8>,
    pub value: JsonValue,
}

/// Parse error kinds
pub enum ParseError {
    UnexpectedToken { pos: usize },
    InvalidEscape { pos: usize },
    DuplicateKey { first_pos: usize, second_pos: usize },
}

pub(crate) enum ParseResult {
    Ok { value: JsonValue, next: usize },
    Err { err: ParseError },
}

// =============================================================================
// Parser
// =============================================================================

enum DecodeStringResult {
    Ok { bytes: Vec<u8> },
    Err { pos: usize },
}

/// Decode a string token (strip quotes, resolve escapes).
/// Proven to match `spec_decode_string_token`: on Ok the decoded bytes equal
/// the spec's escape-decoded content; on Err the spec also fails.
fn decode_string_token(input: &[u8], start: usize, end: usize) -> (result: DecodeStringResult)
    requires
        start < end,
        end <= input@.len(),
    ensures
        match result {
            DecodeStringResult::Ok { bytes } =>
                spec_decode_string_token(input@, start as nat, end as nat) == Some(bytes@),
            DecodeStringResult::Err { .. } =>
                spec_decode_string_token(input@, start as nat, end as nat) is None,
        },
{
    // String tokens include the quotes: input[start] == '"', input[end-1] == '"'
    if end - start < 2 {
        return DecodeStringResult::Ok { bytes: Vec::new() };
    }
    let content_start = start + 1;
    let content_end = end - 1;
    if content_start > content_end || content_end > input.len() {
        return DecodeStringResult::Ok { bytes: Vec::new() };
    }
    match decode_json_escapes_bytes(input, content_start, content_end) {
        DecodeResult::Ok { bytes } => DecodeStringResult::Ok { bytes },
        DecodeResult::NoEscapes => {
            // NoEscapes means spec_decode == Some(input[content_start..content_end])
            let mut raw: Vec<u8> = Vec::new();
            let mut k = content_start;
            while k < content_end
                invariant
                    content_start <= k <= content_end,
                    content_end <= input@.len(),
                    raw@ =~= input@.subrange(content_start as int, k as int),
                decreases content_end - k,
            {
                raw.push(input[k]);
                proof {
                    assert(raw@ =~= input@.subrange(content_start as int, (k + 1) as int));
                }
                k += 1;
            }
            DecodeStringResult::Ok { bytes: raw }
        }
        DecodeResult::Err { pos } => DecodeStringResult::Err { pos },
    }
}

/// Parse a JSON value. `input` is the raw source bytes (needed for string decoding).
//
// The `match` on token kind dispatches over exactly the seven RFC 8259 §3 value
// alternatives, and the `ensures` clause proves the result matches
// `spec_parse_value` — so these requirements hold by construction.
//= https://www.rfc-editor.org/rfc/rfc8259#section-3
//= type=implication
//# A JSON value MUST be an object, array, number, or string, or one of
//# the following three literal names:
//= https://www.rfc-editor.org/rfc/rfc8259#section-3
//= type=implication
//# value = false / null / true / object / array / number / string
pub(crate) fn parse_value(input: &[u8], tokens: &[Token], idx: usize, gas: usize) -> (result: ParseResult)
    requires
        idx <= tokens@.len(),
        forall|i: int| #![auto] 0 <= i && i < tokens@.len() ==>
            tokenizer::token_content_valid(tokens@[i], input@),
    ensures
        match result {
            ParseResult::Ok { value, next } => {
                &&& next > idx && next <= tokens@.len()
                &&& spec_parse_value(input@, tokens@, idx as nat, gas as nat) is Some
                &&& spec_parse_value(input@, tokens@, idx as nat, gas as nat).unwrap().1 == next as nat
                &&& value_matches_spec(value,
                        spec_parse_value(input@, tokens@, idx as nat, gas as nat).unwrap().0,
                        input@)
            },
            ParseResult::Err { .. } => spec_parse_value(input@, tokens@, idx as nat, gas as nat) is None,
        },
    decreases gas, 2nat,
{
    if gas == 0 || idx >= tokens.len() {
        return ParseResult::Err { err: ParseError::UnexpectedToken { pos: 0 } };
    }

    let token = &tokens[idx];
    match token.kind {
        TokenKind::Null => {
            proof {
                assert(spec_parse_value(input@, tokens@, idx as nat, gas as nat)
                    == Some((JsonValueSpec::Null, (idx + 1) as nat)));
            }
            ParseResult::Ok { value: JsonValue::Null { start: token.start, end: token.end }, next: idx + 1 }
        }
        TokenKind::True => {
            proof {
                assert(spec_parse_value(input@, tokens@, idx as nat, gas as nat)
                    == Some((JsonValueSpec::Bool { val: true }, (idx + 1) as nat)));
            }
            ParseResult::Ok { value: JsonValue::Bool { val: true, start: token.start, end: token.end }, next: idx + 1 }
        }
        TokenKind::False => {
            proof {
                assert(spec_parse_value(input@, tokens@, idx as nat, gas as nat)
                    == Some((JsonValueSpec::Bool { val: false }, (idx + 1) as nat)));
            }
            ParseResult::Ok { value: JsonValue::Bool { val: false, start: token.start, end: token.end }, next: idx + 1 }
        }
        TokenKind::Number => {
            proof {
                assert(spec_parse_value(input@, tokens@, idx as nat, gas as nat)
                    == Some((JsonValueSpec::Number {
                        bytes: input@.subrange(token.start as int, token.end as int),
                    }, (idx + 1) as nat)));
            }
            ParseResult::Ok { value: JsonValue::Number { start: token.start, end: token.end }, next: idx + 1 }
        }
        TokenKind::String => {
            if token.start >= token.end {
                return ParseResult::Err { err: ParseError::UnexpectedToken { pos: token.start } };
            }
            let decoded = decode_string_token(input, token.start, token.end);
            match decoded {
                DecodeStringResult::Ok { bytes } => {
                    ParseResult::Ok { value: JsonValue::String { start: token.start, end: token.end, decoded: bytes }, next: idx + 1 }
                }
                DecodeStringResult::Err { pos } => {
                    ParseResult::Err { err: ParseError::InvalidEscape { pos } }
                }
            }
        }
        TokenKind::ArrayStart => {
            parse_array_body(input, tokens, idx + 1, gas, token.start)
        }
        TokenKind::ObjectStart => {
            parse_object_body(input, tokens, idx + 1, gas, token.start)
        }
        _ => {
            ParseResult::Err { err: ParseError::UnexpectedToken { pos: token.start } }
        }
    }
}

/// Parse array body after '['.
//
// The loop below recognizes `begin-array [ value *( value-separator value ) ]
// end-array` (empty array, or values comma-separated, trailing comma rejected),
// and calls `parse_value` with no type restriction so elements may be
// heterogeneous. The `ensures` proves the result matches `spec_parse_array`, so
// these requirements hold by construction.
//
//= https://www.rfc-editor.org/rfc/rfc8259#section-5
//= type=implication
//# An array structure is represented as square brackets surrounding zero
//# or more values (or elements).  Elements are separated by commas.
//= https://www.rfc-editor.org/rfc/rfc8259#section-5
//= type=implication
//# array = begin-array [ value *( value-separator value ) ] end-array
fn parse_array_body(input: &[u8], tokens: &[Token], cur_start: usize, gas: usize, open_start: usize) -> (result: ParseResult)
    requires
        cur_start <= tokens@.len(),
        cur_start >= 1,
        gas > 0,
        forall|i: int| #![auto] 0 <= i && i < tokens@.len() ==>
            tokenizer::token_content_valid(tokens@[i], input@),
    ensures
        match result {
            ParseResult::Ok { value, next } => {
                &&& next > cur_start - 1 && next <= tokens@.len()
                &&& spec_parse_array(input@, tokens@, cur_start as nat, gas as nat) is Some
                &&& spec_parse_array(input@, tokens@, cur_start as nat, gas as nat).unwrap().1 == next as nat
                &&& value_matches_spec(value,
                        spec_parse_array(input@, tokens@, cur_start as nat, gas as nat).unwrap().0,
                        input@)
            },
            ParseResult::Err { .. } => spec_parse_array(input@, tokens@, cur_start as nat, gas as nat) is None,
        },
    decreases gas, 1nat,
{
    if cur_start < tokens.len() {
        match tokens[cur_start].kind {
            TokenKind::ArrayEnd => {
                proof {
                    // spec_parse_array with ArrayEnd at idx returns empty array
                    assert(spec_parse_array(input@, tokens@, cur_start as nat, gas as nat)
                        == Some((JsonValueSpec::Array { elements: Seq::empty() }, (cur_start + 1) as nat)));
                }
                return ParseResult::Ok {
                    value: JsonValue::Array { elements: Vec::new(), start: open_start, end: tokens[cur_start].end },
                    next: cur_start + 1,
                };
            }
            _ => {}
        }
    }

    let mut cur = cur_start;
    let mut elements: Vec<JsonValue> = Vec::new();
    let ghost mut spec_acc: Seq<JsonValueSpec> = Seq::empty();

    loop
        invariant
            cur_start <= cur <= tokens@.len(),
            cur_start >= 1,
            gas > 0,
            forall|i: int| #![auto] 0 <= i && i < tokens@.len() ==>
                tokenizer::token_content_valid(tokens@[i], input@),
            // The exec elements match the spec accumulator
            elements@.len() == spec_acc.len(),
            forall|i: int| 0 <= i && i < elements@.len() ==>
                value_matches_spec(#[trigger] elements@[i], spec_acc[i], input@),
            // Connection: spec from current position with accumulated elements
            // equals the overall spec_parse_array result
            spec_parse_array_elements(input@, tokens@, cur as nat, spec_acc, gas as nat)
                == spec_parse_array(input@, tokens@, cur_start as nat, gas as nat),
        decreases tokens@.len() - cur,
    {
        if cur >= tokens.len() {
            return ParseResult::Err { err: ParseError::UnexpectedToken { pos: 0 } };
        }

        let sub_gas = if gas > 1 { gas - 1 } else { 0 };
        match parse_value(input, tokens, cur, sub_gas) {
            ParseResult::Ok { value, next } => {
                proof {
                    // sub_gas == gas - 1, matching the fuel-1 used by spec_parse_array_elements
                    let spec_val = spec_parse_value(input@, tokens@, cur as nat, sub_gas as nat).unwrap().0;
                    spec_acc = spec_acc + seq![spec_val];
                }
                elements.push(value);
                cur = next;
            }
            ParseResult::Err { err } => {
                return ParseResult::Err { err };
            }
        }

        if cur >= tokens.len() {
            return ParseResult::Err { err: ParseError::UnexpectedToken { pos: 0 } };
        }
        match tokens[cur].kind {
            TokenKind::ArrayEnd => {
                return ParseResult::Ok {
                    value: JsonValue::Array { elements, start: open_start, end: tokens[cur].end },
                    next: cur + 1,
                };
            }
            TokenKind::Comma => {
                cur += 1;
            }
            _ => {
                return ParseResult::Err { err: ParseError::UnexpectedToken { pos: tokens[cur].start } };
            }
        }
    }
}

/// Spec: all decoded keys in entries are pairwise distinct
pub(crate) open spec fn keys_are_distinct(entries: Seq<ObjectEntry>) -> bool {
    forall|i: int, j: int|
        #![auto]
        0 <= i && i < j && j < entries.len()
        ==> !(entries[i].decoded_key@ =~= entries[j].decoded_key@)
}

/// Parse object body after '{'. Decodes keys and detects duplicates.
//
// The key/colon/value loop recognizes `begin-object [ member *( value-separator
// member ) ] end-object` where `member = string name-separator value`; the
// `ensures` proves the result matches `spec_parse_object`, so these hold by
// construction.
//
//= https://www.rfc-editor.org/rfc/rfc8259#section-4
//= type=implication
//# object = begin-object [ member *( value-separator member ) ]
//#          end-object
//
//= https://www.rfc-editor.org/rfc/rfc8259#section-4
//= type=implication
//# member = string name-separator value
//
//= https://www.rfc-editor.org/rfc/rfc8259#section-4
//# The names within an object SHOULD be unique.
//
// This implementation is stricter than the SHOULD: duplicate keys are
// rejected. Keys are compared on their DECODED bytes via `slices_equal`,
// and the postcondition guarantees `keys_are_distinct(entries@)`.
//
//= https://www.rfc-editor.org/rfc/rfc8259#section-8.3
//= type=spec
//= level=MUST
//# Implementations that transform the
//# textual representation into sequences of Unicode code units and then
//# perform the comparison numerically, code unit by code unit, are
//# interoperable in the sense that implementations will agree in all
//# cases on equality or inequality of two strings.
//
//= https://www.rfc-editor.org/rfc/rfc8259#section-8.3
//= type=implication
//# Implementations that transform the
//# textual representation into sequences of Unicode code units and then
//# perform the comparison numerically, code unit by code unit, are
//# interoperable in the sense that implementations will agree in all
//# cases on equality or inequality of two strings.
// Duplicate detection compares DECODED key bytes, so "a\\b" and "a\u005Cb"
// (both decode to [0x61,0x5C,0x62]) are correctly seen as equal.
fn parse_object_body(input: &[u8], tokens: &[Token], cur_start: usize, gas: usize, open_start: usize) -> (result: ParseResult)
    requires
        cur_start <= tokens@.len(),
        cur_start >= 1,
        gas > 0,
        forall|i: int| #![auto] 0 <= i && i < tokens@.len() ==>
            tokenizer::token_content_valid(tokens@[i], input@),
    ensures
        match result {
            ParseResult::Ok { value, next } => {
                &&& next > cur_start - 1 && next <= tokens@.len()
                &&& (match value {
                    JsonValue::Object { entries, .. } => keys_are_distinct(entries@),
                    _ => true,
                })
                &&& spec_parse_object(input@, tokens@, cur_start as nat, gas as nat) is Some
                &&& spec_parse_object(input@, tokens@, cur_start as nat, gas as nat).unwrap().1 == next as nat
                &&& value_matches_spec(value,
                        spec_parse_object(input@, tokens@, cur_start as nat, gas as nat).unwrap().0,
                        input@)
            },
            ParseResult::Err { .. } => spec_parse_object(input@, tokens@, cur_start as nat, gas as nat) is None,
        },
    decreases gas, 0nat,
{
    if cur_start < tokens.len() {
        match tokens[cur_start].kind {
            TokenKind::ObjectEnd => {
                let empty_entries: Vec<ObjectEntry> = Vec::new();
                assert(keys_are_distinct(empty_entries@));
                proof {
                    assert(spec_parse_object(input@, tokens@, cur_start as nat, gas as nat)
                        == Some((JsonValueSpec::Object { entries: Seq::empty() }, (cur_start + 1) as nat)));
                }
                return ParseResult::Ok {
                    value: JsonValue::Object { entries: empty_entries, start: open_start, end: tokens[cur_start].end },
                    next: cur_start + 1,
                };
            }
            _ => {}
        }
    }

    let mut cur = cur_start;
    let mut entries: Vec<ObjectEntry> = Vec::new();
    let ghost mut spec_acc: Seq<(Seq<u8>, JsonValueSpec)> = Seq::empty();

    loop
        invariant
            cur_start <= cur <= tokens@.len(),
            cur_start >= 1,
            gas > 0,
            forall|i: int| #![auto] 0 <= i && i < tokens@.len() ==>
                tokenizer::token_content_valid(tokens@[i], input@),
            keys_are_distinct(entries@),
            // Exec entries match spec accumulator
            entries@.len() == spec_acc.len(),
            forall|i: int| 0 <= i && i < entries@.len() ==> {
                let e = #[trigger] entries@[i];
                let s = spec_acc[i];
                e.decoded_key@ =~= s.0
                && value_matches_spec(e.value, s.1, input@)
            },
            // Connection: spec from current position equals overall result
            spec_parse_object_members(input@, tokens@, cur as nat, spec_acc, gas as nat)
                == spec_parse_object(input@, tokens@, cur_start as nat, gas as nat),
        decreases tokens@.len() - cur,
    {
        // Key (string)
        if cur >= tokens.len() {
            return ParseResult::Err { err: ParseError::UnexpectedToken { pos: 0 } };
        }
        let key_start;
        let key_end;
        match tokens[cur].kind {
            TokenKind::String => {
                key_start = tokens[cur].start;
                key_end = tokens[cur].end;
                cur = cur + 1;
            }
            _ => {
                return ParseResult::Err { err: ParseError::UnexpectedToken { pos: tokens[cur].start } };
            }
        }

        // Decode the key (strip quotes, resolve escapes)
        let decoded_key = match decode_string_token(input, key_start, key_end) {
            DecodeStringResult::Ok { bytes } => bytes,
            DecodeStringResult::Err { pos } => {
                return ParseResult::Err { err: ParseError::InvalidEscape { pos } };
            }
        };
        proof {
            assert(spec_decode_string_token(input@, key_start as nat, key_end as nat) == Some(decoded_key@));
        }

        // Duplicate key check: compare against all previous decoded keys
        let mut dup_idx: usize = 0;
        let mut found_dup = false;
        while dup_idx < entries.len() && !found_dup
            invariant
                dup_idx <= entries@.len(),
                found_dup ==> dup_idx < entries@.len()
                    && entries@[dup_idx as int].decoded_key@ =~= decoded_key@,
                // All entries before dup_idx differ from decoded_key
                !found_dup ==> forall|k: int| #![auto] 0 <= k && k < dup_idx as int ==>
                    !(entries@[k].decoded_key@ =~= decoded_key@),
            decreases entries@.len() - dup_idx, (!found_dup) as int,
        {
            if slices_equal(entries[dup_idx].decoded_key.as_slice(), decoded_key.as_slice()) {
                found_dup = true;
            } else {
                dup_idx = dup_idx + 1;
            }
        }
        if found_dup {
            let first_pos = entries[dup_idx].key_start;
            return ParseResult::Err { err: ParseError::DuplicateKey { first_pos, second_pos: key_start } };
        }
        // At this point: decoded_key differs from all existing entries' keys
        assert(forall|k: int| #![auto] 0 <= k && k < entries@.len() ==>
            !(entries@[k].decoded_key@ =~= decoded_key@));
        proof {
            // Connect to spec: !spec_key_exists(spec_acc, decoded_key@)
            // We know entries@[i].decoded_key@ =~= spec_acc[i].0 for all i (invariant)
            // We know entries@[i].decoded_key@ != decoded_key@ for all i (from dup check)
            // Therefore spec_acc[i].0 != decoded_key@ for all i
            assert forall|i: int| 0 <= i && i < spec_acc.len()
                implies !(#[trigger] spec_acc[i].0 =~= decoded_key@)
            by {
                assert(entries@[i].decoded_key@ =~= spec_acc[i].0);
                assert(!(entries@[i].decoded_key@ =~= decoded_key@));
            }
            assert(!spec_key_exists(spec_acc, decoded_key@));
        }

        // Colon
        if cur >= tokens.len() {
            return ParseResult::Err { err: ParseError::UnexpectedToken { pos: 0 } };
        }
        match tokens[cur].kind {
            TokenKind::Colon => {
                cur = cur + 1;
            }
            _ => {
                return ParseResult::Err { err: ParseError::UnexpectedToken { pos: tokens[cur].start } };
            }
        }

        // Value
        if cur > tokens.len() {
            return ParseResult::Err { err: ParseError::UnexpectedToken { pos: 0 } };
        }
        let sub_gas = if gas > 1 { (gas - 1) as usize } else { 0 };
        match parse_value(input, tokens, cur, sub_gas) {
            ParseResult::Ok { value, next } => {
                proof {
                    let spec_val = spec_parse_value(input@, tokens@, cur as nat, sub_gas as nat).unwrap().0;
                    spec_acc = spec_acc + seq![(decoded_key@, spec_val)];
                }
                entries.push(ObjectEntry { key_start, key_end, decoded_key, value });
                cur = next;
            }
            ParseResult::Err { err } => {
                return ParseResult::Err { err };
            }
        }

        // ',' or '}'
        if cur >= tokens.len() {
            return ParseResult::Err { err: ParseError::UnexpectedToken { pos: 0 } };
        }
        match tokens[cur].kind {
            TokenKind::ObjectEnd => {
                return ParseResult::Ok {
                    value: JsonValue::Object { entries, start: open_start, end: tokens[cur].end },
                    next: cur + 1,
                };
            }
            TokenKind::Comma => {
                cur = cur + 1;
            }
            _ => {
                return ParseResult::Err { err: ParseError::UnexpectedToken { pos: tokens[cur].start } };
            }
        }
    }
}

/// Parse a complete JSON document from tokens.
fn parse(input: &[u8], tokens: &[Token]) -> (result: ParseResult)
    requires
        forall|i: int| #![auto] 0 <= i && i < tokens@.len() ==>
            tokenizer::token_content_valid(tokens@[i], input@),
    ensures
        match result {
            ParseResult::Ok { value, next } => {
                &&& next == tokens@.len()
                &&& spec_parse_json(input@, tokens@) is Some
                &&& value_matches_spec(value, spec_parse_json(input@, tokens@).unwrap(), input@)
            },
            ParseResult::Err { .. } => spec_parse_json(input@, tokens@) is None,
        },
{
    let gas = tokens.len();
    match parse_value(input, tokens, 0, gas) {
        ParseResult::Ok { value, next } => {
            if next == tokens.len() {
                ParseResult::Ok { value, next }
            } else if next < tokens.len() {
                ParseResult::Err { err: ParseError::UnexpectedToken { pos: tokens[next].start } }
            } else {
                ParseResult::Err { err: ParseError::UnexpectedToken { pos: 0 } }
            }
        }
        ParseResult::Err { err } => ParseResult::Err { err },
    }
}

// =============================================================================
// Top-level entry point: tokenize + parse in one step
// =============================================================================

/// Error from `parse_json`: either a tokenization error or a parse error.
#[allow(inconsistent_fields)]
pub enum ParseJsonError {
    Tokenize { err: TokenizeError },
    Parse { err: ParseError },
}

/// Tokenize and parse a complete JSON document from raw bytes.
///
/// This is the primary entry point that combines tokenization and parsing
/// in verified code. [`parse_json`] has no `requires` clauses. Against the
/// byte-level grammar `spec_json_text`, it ensures:
/// - soundness: on success, the input is a JSON text and the returned value
///   matches the value it denotes;
/// - completeness: every JSON text nested at most `MAX_NESTING_DEPTH` deep is
///   accepted, with a value matching the one it denotes.
//
// Completeness holds for the RFC 8259 grammar restricted to distinct object
// keys and paired surrogate escapes (see `grammar_spec`), up to the nesting
// limit that §9 allows. Texts with duplicate keys or unpaired surrogate
// escapes conform to the RFC grammar and are rejected.
//
// `tokenize_all` strips leading/inner/trailing whitespace and `parse` consumes
// exactly one value over all tokens, so on success the document is `ws value ws`
// (a single serialized value) by construction.
//
//= https://www.rfc-editor.org/rfc/rfc8259#section-2
//= type=implication
//# A JSON text is a serialized value.
//
//= https://www.rfc-editor.org/rfc/rfc8259#section-2
//= type=implication
//# JSON-text = ws value ws
//
// Completeness:
//= https://www.rfc-editor.org/rfc/rfc8259#section-9
//= type=exception
//= reason=Proven complete for the grammar in grammar_spec, nested at most MAX_NESTING_DEPTH deep. Texts with duplicate object keys or unpaired surrogate escapes conform to the RFC grammar but are rejected on purpose.
//# A JSON parser MUST accept all texts that conform to the JSON grammar.
//
pub fn parse_json(input: &[u8]) -> (result: Result<JsonValue, ParseJsonError>)
    ensures
        match result {
            Ok(value) => exists|tokens: Seq<Token>|
                tokenizer::spec_is_tokenization_of(input@, tokens)
                && spec_parse_json(input@, tokens) is Some
                && value_matches_spec(value, #[trigger] spec_parse_json(input@, tokens).unwrap(), input@),
            Err(ParseJsonError::Tokenize { err: TokenizeError::NestingTooDeep { .. } }) => true,
            Err(ParseJsonError::Tokenize { .. }) => !tokenizer::spec_tokenizable(input@),
            Err(ParseJsonError::Parse { .. }) => exists|tokens: Seq<Token>|
                tokenizer::spec_is_tokenization_of(input@, tokens)
                && #[trigger] spec_parse_json(input@, tokens) is None,
        },
        // Soundness against the byte-level grammar
        result is Ok ==> exists|s: JsonValueSpec|
            #[trigger] spec_json_text(input@, s) && value_matches_spec(result->Ok_0, s, input@),
        // Completeness against the byte-level grammar, up to the nesting limit
        forall|s: JsonValueSpec|
            #[trigger] spec_json_text(input@, s) && spec_depth_le(s, MAX_NESTING_DEPTH as nat)
            ==> result is Ok && value_matches_spec(result->Ok_0, s, input@),
{
    proof {
        let n = input.len();
        assert(input@.len() == n);
    }
    let tokens = match tokenize_all(input) {
        Ok(tokens) => tokens,
        Err(err) => {
            proof {
                lemma_tokenize_err_no_text(input@);
            }
            return Err(ParseJsonError::Tokenize { err });
        }
    };
    proof {
        lemma_tokenization_parses_text(input@, tokens@);
    }
    match parse(input, tokens.as_slice()) {
        ParseResult::Ok { value, next: _ } => {
            proof {
                lemma_json_text_sound(input@, tokens@);
            }
            Ok(value)
        }
        ParseResult::Err { err } => Err(ParseJsonError::Parse { err }),
    }
}

} // verus!

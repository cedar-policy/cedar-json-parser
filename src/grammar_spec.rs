//! Byte-level specification of the JSON texts this parser accepts.
//!
//! This is the RFC 8259 grammar, written as relations over byte spans of the
//! input, with two restrictions we chose explicitly:
//! - object keys are pairwise distinct after decoding (RFC 8259 §4 says SHOULD);
//! - a `\u` escape of a high surrogate must be directly followed by a `\u`
//!   escape of a low surrogate, and a lone low surrogate escape is rejected
//!   (RFC 8259 §8.2 allows unpaired surrogates).
//!
//! Unescaped string content must be UTF-8 encoded Unicode scalar values
//! (RFC 8259 §8.1). Decoded strings are UTF-8 bytes.
//!
//! The spec does not refer to tokens, the tokenizer, or the token-level parse
//! spec in `json_spec`. It uses the value type `JsonValueSpec` and these
//! definitions from `byte_specs`:
//! - byte constants (`QUOTATION_MARK()`, `LOWER_N()`, `BACKSPACE()`, ...);
//! - `spec_is_whitespace`, `spec_is_ascii_digit`, `spec_is_hex_quad`, `spec_decode_hex4`;
//! - `is_high_surrogate`, `is_low_surrogate`, `is_surrogate`, `is_unicode_scalar`,
//!   `surrogate_pair_value`;
//! - `spec_encode_code_point` (UTF-8 encoding of a code point).
//!
//! A value's span excludes surrounding whitespace. The ABNF attaches `ws` to the
//! structural characters (`begin-array = ws %x5B ws`, ...); here that whitespace
//! is part of the enclosing array or object, and `spec_json_text` allows it
//! around the top-level value. We believe both describe the same language; this
//! is not proven.
//!
//! Example texts that the spec accepts or rejects are proven in `grammar_spec_examples`.

use crate::byte_specs::*;
use crate::json_spec::JsonValueSpec;
use vstd::prelude::*;

verus! {

// =============================================================================
// Whitespace and structural characters (RFC 8259 §2)
// =============================================================================

/// `input[a..b)` is `ws`.
pub open spec fn spec_ws(input: Seq<u8>, a: nat, b: nat) -> bool {
    &&& a <= b && b <= input.len()
    &&& forall|k: int| a <= k < b ==> spec_is_whitespace(#[trigger] input[k])
}

/// `input[a..b)` is `ws c ws` for the structural character `c`.
pub open spec fn spec_structural(input: Seq<u8>, a: nat, b: nat, c: u8) -> bool {
    exists|p: nat| #[trigger] spec_ws(input, a, p) && p < b && input[p as int] == c
        && spec_ws(input, p + 1, b)
}

/// `input[a..b)` is exactly the bytes `lit`.
pub open spec fn spec_literal(input: Seq<u8>, a: nat, b: nat, lit: Seq<u8>) -> bool {
    &&& b == a + lit.len() && b <= input.len()
    &&& input.subrange(a as int, b as int) =~= lit
}

// =============================================================================
// Numbers (RFC 8259 §6)
// =============================================================================

/// `input[a..b)` is `*DIGIT`.
pub open spec fn spec_digits(input: Seq<u8>, a: nat, b: nat) -> bool {
    &&& a <= b && b <= input.len()
    &&& forall|k: int| a <= k < b ==> spec_is_ascii_digit(#[trigger] input[k])
}

/// `input[a..b)` is `1*DIGIT`.
pub open spec fn spec_at_least_one_digit(input: Seq<u8>, a: nat, b: nat) -> bool {
    a < b && spec_digits(input, a, b)
}

/// `int = zero / ( digit1-9 *DIGIT )`
pub open spec fn spec_int(input: Seq<u8>, a: nat, b: nat) -> bool {
    &&& a < b && b <= input.len()
    &&& if input[a as int] == ZERO() {
        b == a + 1
    } else {
        ZERO() < input[a as int] <= NINE() && spec_digits(input, a + 1, b)  // digit1-9
    }
}

/// `[ frac ]` where `frac = decimal-point 1*DIGIT`
pub open spec fn spec_opt_frac(input: Seq<u8>, a: nat, b: nat) -> bool {
    a == b || (input[a as int] == DOT() && spec_at_least_one_digit(input, a + 1, b))
}

/// `[ exp ]` where `exp = e [ minus / plus ] 1*DIGIT`
pub open spec fn spec_opt_exp(input: Seq<u8>, a: nat, b: nat) -> bool {
    a == b || {
        &&& a < b && b <= input.len()
        &&& (input[a as int] == LOWER_E() || input[a as int] == UPPER_E())
        &&& if input[(a + 1) as int] == DASH() || input[(a + 1) as int] == PLUS() {
            spec_at_least_one_digit(input, a + 2, b)
        } else {
            spec_at_least_one_digit(input, a + 1, b)
        }
    }
}

/// `number = [ minus ] int [ frac ] [ exp ]`
pub open spec fn spec_number(input: Seq<u8>, a: nat, b: nat) -> bool {
    exists|int_start: nat, frac_start: nat, exp_start: nat|
        a <= int_start && int_start <= frac_start && frac_start <= exp_start && exp_start <= b
        && (int_start == a || (int_start == a + 1 && input[a as int] == DASH()))
        && #[trigger] spec_int(input, int_start, frac_start)
        && #[trigger] spec_opt_frac(input, frac_start, exp_start)
        && #[trigger] spec_opt_exp(input, exp_start, b)
}

// =============================================================================
// Strings (RFC 8259 §7, §8.1, §8.2)
// =============================================================================

/// The byte denoted by a two-character escape `\c`, if `c` is one of the
/// eight characters allowed after `\` other than `u`.
pub open spec fn spec_escaped_byte(c: u8) -> Option<u8> {
    if c == QUOTATION_MARK() { Some(QUOTATION_MARK()) }         // \"
    else if c == REVERSE_SOLIDUS() { Some(REVERSE_SOLIDUS()) }  // \\
    else if c == SOLIDUS() { Some(SOLIDUS()) }                  // \/
    else if c == LOWER_B() { Some(BACKSPACE()) }                // \b
    else if c == LOWER_F() { Some(FORMFEED()) }                 // \f
    else if c == LOWER_N() { Some(NEWLINE()) }                  // \n
    else if c == LOWER_R() { Some(CR()) }                       // \r
    else if c == LOWER_T() { Some(TAB()) }                      // \t
    else { None }
}

/// `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF`, restricted to Unicode
/// scalar values, since the text is UTF-8 (RFC 8259 §8.1).
pub open spec fn spec_unescaped_code_point(cp: u32) -> bool {
    &&& is_unicode_scalar(cp)
    // No upper bound needed: `is_unicode_scalar` implies `cp <= 0x10FFFF`.
    &&& (0x20 <= cp <= 0x21 || 0x23 <= cp <= 0x5B || 0x5D <= cp)
}

/// `input[a..a+6)` is `\uXXXX`.
pub open spec fn spec_u_escape(input: Seq<u8>, a: nat) -> bool {
    &&& a + 6 <= input.len()
    &&& input[a as int] == REVERSE_SOLIDUS() && input[(a + 1) as int] == LOWER_U()
    &&& spec_is_hex_quad(input, a + 2)
}

/// The code unit written by the `\uXXXX` escape at `a`.
pub open spec fn spec_u_escape_value(input: Seq<u8>, a: nat) -> u32 {
    spec_decode_hex4(input, a + 2) as u32
}

/// `input[a..b)` is one `char` that decodes to the UTF-8 bytes `out`.
pub open spec fn spec_char(input: Seq<u8>, a: nat, b: nat, out: Seq<u8>) -> bool {
    // unescaped, UTF-8 encoded
    ||| exists|cp: u32| spec_unescaped_code_point(cp)
        && #[trigger] spec_encode_code_point(cp) =~= out
        && spec_literal(input, a, b, out)
    // \" \\ \/ \b \f \n \r \t
    ||| {
        &&& b == a + 2 && b <= input.len()
        &&& input[a as int] == REVERSE_SOLIDUS()
        &&& spec_escaped_byte(input[(a + 1) as int]) is Some
        &&& out =~= seq![spec_escaped_byte(input[(a + 1) as int]).unwrap()]
    }
    // \uXXXX, not a surrogate
    ||| {
        &&& b == a + 6 && spec_u_escape(input, a)
        &&& !is_surrogate(spec_u_escape_value(input, a))
        &&& out =~= spec_encode_code_point(spec_u_escape_value(input, a))
    }
    // \uHHHH\uLLLL, a surrogate pair
    ||| {
        &&& b == a + 12 && spec_u_escape(input, a) && spec_u_escape(input, a + 6)
        &&& is_high_surrogate(spec_u_escape_value(input, a))
        &&& is_low_surrogate(spec_u_escape_value(input, a + 6))
        &&& out =~= spec_encode_code_point(
            surrogate_pair_value(spec_u_escape_value(input, a), spec_u_escape_value(input, a + 6)))
    }
}

/// `input[a..b)` is `*char` and decodes to `out`. Char `i` occupies
/// `cuts[i] .. cuts[i+1]` and decodes to `outs[i]`.
pub open spec fn spec_chars(input: Seq<u8>, a: nat, b: nat, out: Seq<u8>) -> bool {
    exists|cuts: Seq<nat>, outs: Seq<Seq<u8>>|
        #![trigger cuts.len(), outs.flatten()]
        cuts.len() == outs.len() + 1 && cuts[0] == a && cuts[outs.len() as int] == b
        && (forall|i: int| 0 <= i < outs.len() ==>
            spec_char(input, cuts[i], #[trigger] cuts[i + 1], outs[i]))
        && out =~= outs.flatten()
}

/// `string = quotation-mark *char quotation-mark`, decoding to `decoded`.
pub open spec fn spec_string(input: Seq<u8>, a: nat, b: nat, decoded: Seq<u8>) -> bool {
    &&& a + 2 <= b && b <= input.len()
    &&& input[a as int] == QUOTATION_MARK() && input[(b - 1) as int] == QUOTATION_MARK()
    &&& spec_chars(input, a + 1, (b - 1) as nat, decoded)
}

// =============================================================================
// Values, arrays, objects (RFC 8259 §3, §4, §5)
// =============================================================================

/// Where an array element is in the input: `input[start..end)`.
pub struct ValueSpan {
    pub start: nat,
    pub end: nat,
}

/// Where an object member is in the input: its key is `input[key_start..key_end)`
/// and its value is `input[value_start..value_end)`.
pub struct MemberSpan {
    pub key_start: nat,
    pub key_end: nat,
    pub value_start: nat,
    pub value_end: nat,
}

/// Layout of an array's elements inside `input[a..b)`, where `input[a]` is `[`
/// and `input[b-1]` is `]`. Element `i` occupies `spans[i]`, and the gaps are
/// `ws` after `[`, `ws , ws` between elements, and `ws` before `]`.
pub open spec fn spec_array_layout(input: Seq<u8>, a: nat, b: nat, spans: Seq<ValueSpan>) -> bool {
    let n = spans.len();
    &&& a + 2 <= b && b <= input.len()
    &&& input[a as int] == BEGIN_ARRAY() && input[(b - 1) as int] == END_ARRAY()
    &&& if n == 0 {
        spec_ws(input, a + 1, (b - 1) as nat)
    } else {
        &&& spec_ws(input, a + 1, spans[0].start)
        &&& spec_ws(input, spans[n - 1].end, (b - 1) as nat)
        &&& forall|i: int| 0 <= i < n ==> (#[trigger] spans[i]).start < spans[i].end
        &&& forall|i: int| 0 <= i < n - 1 ==>
            spec_structural(input, (#[trigger] spans[i]).end, spans[i + 1].start, VALUE_SEPARATOR())
    }
}

/// Layout of an object's members inside `input[a..b)`, where `input[a]` is `{`
/// and `input[b-1]` is `}`. Member `i` occupies `spans[i]`, and the gaps are `ws` after `{`,
/// `ws : ws` between key and value, `ws , ws` between members, and `ws` before `}`.
pub open spec fn spec_object_layout(
    input: Seq<u8>, a: nat, b: nat, spans: Seq<MemberSpan>,
) -> bool {
    let n = spans.len();
    &&& a + 2 <= b && b <= input.len()
    &&& input[a as int] == BEGIN_OBJECT() && input[(b - 1) as int] == END_OBJECT()
    &&& if n == 0 {
        spec_ws(input, a + 1, (b - 1) as nat)
    } else {
        &&& spec_ws(input, a + 1, spans[0].key_start)
        &&& spec_ws(input, spans[n - 1].value_end, (b - 1) as nat)
        &&& forall|i: int| 0 <= i < n ==> {
            &&& (#[trigger] spans[i]).key_start < spans[i].key_end
            &&& spans[i].value_start < spans[i].value_end
            &&& spec_structural(input, spans[i].key_end, spans[i].value_start, NAME_SEPARATOR())
        }
        &&& forall|i: int| 0 <= i < n - 1 ==>
            spec_structural(input, (#[trigger] spans[i]).value_end, spans[i + 1].key_start, VALUE_SEPARATOR())
    }
}

/// Object keys are pairwise distinct (our restriction of RFC 8259 §4's SHOULD).
pub open spec fn spec_distinct_keys(entries: Seq<(Seq<u8>, JsonValueSpec)>) -> bool {
    forall|i: int, j: int| 0 <= i < j < entries.len() ==>
        !(#[trigger] entries[i].0 =~= #[trigger] entries[j].0)
}

/// `input[a..b)` is a `value` (without surrounding whitespace) denoting `v`.
pub open spec fn spec_value(input: Seq<u8>, a: nat, b: nat, v: JsonValueSpec) -> bool
    decreases v,
{
    match v {
        // null
        JsonValueSpec::Null =>
            spec_literal(input, a, b, seq![LOWER_N(), LOWER_U(), LOWER_L(), LOWER_L()]),
        // true
        JsonValueSpec::Bool { val: true } =>
            spec_literal(input, a, b, seq![LOWER_T(), LOWER_R(), LOWER_U(), LOWER_E()]),
        // false
        JsonValueSpec::Bool { val: false } =>
            spec_literal(input, a, b, seq![LOWER_F(), LOWER_A(), LOWER_L(), LOWER_S(), LOWER_E()]),
        JsonValueSpec::Number { bytes } =>
            spec_number(input, a, b) && bytes =~= input.subrange(a as int, b as int),
        JsonValueSpec::String { decoded } => spec_string(input, a, b, decoded),
        JsonValueSpec::Array { elements } => exists|spans: Seq<ValueSpan>|
            #[trigger] spec_array_layout(input, a, b, spans)
            && spans.len() == elements.len()
            && forall|i: int| 0 <= i < elements.len() ==>
                spec_value(input, spans[i].start, spans[i].end, #[trigger] elements[i]),
        JsonValueSpec::Object { entries } => exists|spans: Seq<MemberSpan>|
            #[trigger] spec_object_layout(input, a, b, spans)
            && spans.len() == entries.len()
            && spec_distinct_keys(entries)
            && forall|i: int| 0 <= i < entries.len() ==> {
                &&& spec_string(input, spans[i].key_start, spans[i].key_end, (#[trigger] entries[i]).0)
                &&& spec_value(input, spans[i].value_start, spans[i].value_end, entries[i].1)
            },
    }
}

/// `JSON-text = ws value ws`: the whole input is a JSON text denoting `v`.
pub open spec fn spec_json_text(input: Seq<u8>, v: JsonValueSpec) -> bool {
    exists|a: nat, b: nat| #[trigger] spec_ws(input, 0, a) && spec_value(input, a, b, v)
        && #[trigger] spec_ws(input, b, input.len())
}

/// `v` is nested at most `d` deep: scalars have depth 0, and an array or object
/// has depth 1 + the maximum depth of its elements or values (so `[]` has depth 1).
pub open spec fn spec_depth_le(v: JsonValueSpec, d: nat) -> bool
    decreases v,
{
    match v {
        JsonValueSpec::Array { elements } => d >= 1 && forall|i: int| 0 <= i < elements.len() ==>
            spec_depth_le(#[trigger] elements[i], (d - 1) as nat),
        JsonValueSpec::Object { entries } => d >= 1 && forall|i: int| 0 <= i < entries.len() ==>
            spec_depth_le((#[trigger] entries[i]).1, (d - 1) as nat),
        _ => true,
    }
}

} // verus!

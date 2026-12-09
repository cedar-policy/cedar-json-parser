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
//! spec in `json_spec`. It only uses byte constants, character classes, and the
//! UTF-8 encoding from `byte_specs`, and the value type `JsonValueSpec`.
//!
//! A value's span excludes surrounding whitespace. The ABNF attaches `ws` to the
//! structural characters (`begin-array = ws %x5B ws`, ...); here that whitespace
//! is part of the enclosing array or object, and `spec_json_text` allows it
//! around the top-level value. Both describe the same language.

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

/// `int = zero / ( digit1-9 *DIGIT )`
pub open spec fn spec_int(input: Seq<u8>, a: nat, b: nat) -> bool {
    &&& a < b && b <= input.len()
    &&& if input[a as int] == ZERO() {
        b == a + 1
    } else {
        0x31 <= input[a as int] <= 0x39 && spec_digits(input, a + 1, b)
    }
}

/// `[ frac ]` where `frac = decimal-point 1*DIGIT`
pub open spec fn spec_opt_frac(input: Seq<u8>, a: nat, b: nat) -> bool {
    a == b || (a + 1 < b && input[a as int] == DOT() && spec_digits(input, a + 1, b))
}

/// `[ exp ]` where `exp = e [ minus / plus ] 1*DIGIT`
pub open spec fn spec_opt_exp(input: Seq<u8>, a: nat, b: nat) -> bool {
    a == b || {
        &&& a < b && b <= input.len()
        &&& (input[a as int] == LOWER_E() || input[a as int] == UPPER_E())
        &&& if input[(a + 1) as int] == DASH() || input[(a + 1) as int] == PLUS() {
            a + 2 < b && spec_digits(input, a + 2, b)
        } else {
            a + 1 < b && spec_digits(input, a + 1, b)
        }
    }
}

/// `number = [ minus ] int [ frac ] [ exp ]`
pub open spec fn spec_number(input: Seq<u8>, a: nat, b: nat) -> bool {
    exists|m0: nat, m1: nat, m2: nat|
        a <= m0 && m0 <= m1 && m1 <= m2 && m2 <= b
        && (m0 == a || (m0 == a + 1 && input[a as int] == DASH()))
        && #[trigger] spec_int(input, m0, m1)
        && #[trigger] spec_opt_frac(input, m1, m2)
        && #[trigger] spec_opt_exp(input, m2, b)
}

// =============================================================================
// Strings (RFC 8259 §7, §8.1, §8.2)
// =============================================================================

/// The byte denoted by a two-character escape `\c`, if `c` is one of the
/// eight characters allowed after `\` other than `u`.
pub open spec fn spec_escaped_byte(c: u8) -> Option<u8> {
    if c == 0x22 { Some(0x22) }       // \"  quotation mark
    else if c == 0x5C { Some(0x5C) }  // \\  reverse solidus
    else if c == 0x2F { Some(0x2F) }  // \/  solidus
    else if c == 0x62 { Some(0x08) }  // \b  backspace
    else if c == 0x66 { Some(0x0C) }  // \f  form feed
    else if c == 0x6E { Some(0x0A) }  // \n  line feed
    else if c == 0x72 { Some(0x0D) }  // \r  carriage return
    else if c == 0x74 { Some(0x09) }  // \t  tab
    else { None }
}

/// `unescaped = %x20-21 / %x23-5B / %x5D-10FFFF`, restricted to Unicode
/// scalar values, since the text is UTF-8 (RFC 8259 §8.1).
pub open spec fn spec_unescaped_code_point(cp: u32) -> bool {
    &&& is_unicode_scalar(cp)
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

/// Layout of an array's elements inside `input[a..b)`, where `input[a]` is `[`
/// and `input[b-1]` is `]`. Element `i` occupies `spans[i]`, and the gaps are
/// `ws` after `[`, `ws , ws` between elements, and `ws` before `]`.
pub open spec fn spec_array_layout(input: Seq<u8>, a: nat, b: nat, spans: Seq<(nat, nat)>) -> bool {
    let n = spans.len();
    &&& a + 2 <= b && b <= input.len()
    &&& input[a as int] == BEGIN_ARRAY() && input[(b - 1) as int] == END_ARRAY()
    &&& if n == 0 {
        spec_ws(input, a + 1, (b - 1) as nat)
    } else {
        &&& spec_ws(input, a + 1, spans[0].0)
        &&& spec_ws(input, spans[n - 1].1, (b - 1) as nat)
        &&& forall|i: int| 0 <= i < n ==> (#[trigger] spans[i]).0 < spans[i].1
        &&& forall|i: int| 0 <= i < n - 1 ==>
            spec_structural(input, (#[trigger] spans[i]).1, spans[i + 1].0, VALUE_SEPARATOR())
    }
}

/// Layout of an object's members inside `input[a..b)`, where `input[a]` is `{`
/// and `input[b-1]` is `}`. Member `i` has its key in `spans[i].0 .. spans[i].1`
/// and its value in `spans[i].2 .. spans[i].3`. The gaps are `ws` after `{`,
/// `ws : ws` between key and value, `ws , ws` between members, and `ws` before `}`.
pub open spec fn spec_object_layout(
    input: Seq<u8>, a: nat, b: nat, spans: Seq<(nat, nat, nat, nat)>,
) -> bool {
    let n = spans.len();
    &&& a + 2 <= b && b <= input.len()
    &&& input[a as int] == BEGIN_OBJECT() && input[(b - 1) as int] == END_OBJECT()
    &&& if n == 0 {
        spec_ws(input, a + 1, (b - 1) as nat)
    } else {
        &&& spec_ws(input, a + 1, spans[0].0)
        &&& spec_ws(input, spans[n - 1].3, (b - 1) as nat)
        &&& forall|i: int| 0 <= i < n ==> {
            &&& (#[trigger] spans[i]).0 < spans[i].1
            &&& spans[i].2 < spans[i].3
            &&& spec_structural(input, spans[i].1, spans[i].2, NAME_SEPARATOR())
        }
        &&& forall|i: int| 0 <= i < n - 1 ==>
            spec_structural(input, (#[trigger] spans[i]).3, spans[i + 1].0, VALUE_SEPARATOR())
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
        JsonValueSpec::Null => spec_literal(input, a, b, seq![0x6Eu8, 0x75, 0x6C, 0x6C]),
        JsonValueSpec::Bool { val: true } => spec_literal(input, a, b, seq![0x74u8, 0x72, 0x75, 0x65]),
        JsonValueSpec::Bool { val: false } =>
            spec_literal(input, a, b, seq![0x66u8, 0x61, 0x6C, 0x73, 0x65]),
        JsonValueSpec::Number { bytes } =>
            spec_number(input, a, b) && bytes =~= input.subrange(a as int, b as int),
        JsonValueSpec::String { decoded } => spec_string(input, a, b, decoded),
        JsonValueSpec::Array { elements } => exists|spans: Seq<(nat, nat)>|
            #[trigger] spec_array_layout(input, a, b, spans)
            && spans.len() == elements.len()
            && forall|i: int| 0 <= i < elements.len() ==>
                spec_value(input, spans[i].0, spans[i].1, #[trigger] elements[i]),
        JsonValueSpec::Object { entries } => exists|spans: Seq<(nat, nat, nat, nat)>|
            #[trigger] spec_object_layout(input, a, b, spans)
            && spans.len() == entries.len()
            && spec_distinct_keys(entries)
            && forall|i: int| 0 <= i < entries.len() ==> {
                &&& spec_string(input, spans[i].0, spans[i].1, (#[trigger] entries[i]).0)
                &&& spec_value(input, spans[i].2, spans[i].3, entries[i].1)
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

// =============================================================================
// Examples: the spec accepts some concrete texts
// =============================================================================

/// `null`
proof fn example_null() {
    let input = seq![0x6Eu8, 0x75, 0x6C, 0x6C];
    assert(spec_value(input, 0, 4, JsonValueSpec::Null));
    assert(spec_ws(input, 0, 0) && spec_ws(input, 4, 4));
    assert(spec_json_text(input, JsonValueSpec::Null));
}

/// ` [1, "a"] `
proof fn example_array() {
    let input = seq![0x20u8, 0x5B, 0x31, 0x2C, 0x20, 0x22, 0x61, 0x22, 0x5D, 0x20];
    let one = JsonValueSpec::Number { bytes: seq![0x31u8] };
    let a = JsonValueSpec::String { decoded: seq![0x61u8] };
    let v = JsonValueSpec::Array { elements: seq![one, a] };

    assert(spec_int(input, 2, 3));
    assert(spec_opt_frac(input, 3, 3) && spec_opt_exp(input, 3, 3));
    assert(spec_number(input, 2, 3));
    assert(input.subrange(2, 3) =~= seq![0x31u8]);
    assert(spec_value(input, 2, 3, one));

    assert(spec_encode_code_point(0x61) =~= seq![0x61u8]);
    assert(spec_char(input, 6, 7, seq![0x61u8]));
    let cuts = seq![6nat, 7nat];
    let outs = seq![seq![0x61u8]];
    assert(outs.flatten() =~= seq![0x61u8]) by {
        reveal_with_fuel(Seq::flatten, 2);
    }
    assert(cuts.len() == 2 && outs.len() == 1);
    assert(cuts[0] == 6 && cuts[1] == 7 && outs[0] == seq![0x61u8]);
    assert(forall|i: int| 0 <= i < outs.len() ==>
        spec_char(input, cuts[i], #[trigger] cuts[i + 1], outs[i]));
    assert(spec_chars(input, 6, 7, seq![0x61u8]));
    assert(spec_value(input, 5, 8, a));

    let spans = seq![(2nat, 3nat), (5nat, 8nat)];
    assert(spec_ws(input, 3, 3) && spec_ws(input, 4, 5));
    assert(spec_structural(input, 3, 5, VALUE_SEPARATOR()));
    assert(spec_array_layout(input, 1, 9, spans));
    assert(spec_value(input, 1, 9, v));
    assert(spec_ws(input, 0, 1) && spec_ws(input, 9, 10));
    assert(spec_json_text(input, v));
}

/// `{"k":true}`
proof fn example_object() {
    let input = seq![0x7Bu8, 0x22, 0x6B, 0x22, 0x3A, 0x74, 0x72, 0x75, 0x65, 0x7D];
    let k = seq![0x6Bu8];
    let v = JsonValueSpec::Object { entries: seq![(k, JsonValueSpec::Bool { val: true })] };

    assert(spec_encode_code_point(0x6B) =~= k);
    assert(spec_char(input, 2, 3, k));
    let cuts = seq![2nat, 3nat];
    let outs = seq![k];
    assert(outs.flatten() =~= k) by {
        reveal_with_fuel(Seq::flatten, 2);
    }
    assert(cuts.len() == 2 && outs.len() == 1);
    assert(cuts[0] == 2 && cuts[1] == 3 && outs[0] == k);
    assert(forall|i: int| 0 <= i < outs.len() ==>
        spec_char(input, cuts[i], #[trigger] cuts[i + 1], outs[i]));
    assert(spec_chars(input, 2, 3, k));
    assert(spec_string(input, 1, 4, k));
    assert(spec_value(input, 5, 9, JsonValueSpec::Bool { val: true }));

    let spans = seq![(1nat, 4nat, 5nat, 9nat)];
    assert(spec_ws(input, 4, 4) && spec_ws(input, 5, 5));
    assert(spec_structural(input, 4, 5, NAME_SEPARATOR()));
    assert(spec_ws(input, 1, 1) && spec_ws(input, 9, 9));
    assert(spec_object_layout(input, 0, 10, spans));
    assert(spec_value(input, 0, 10, v));
    assert(spec_ws(input, 0, 0) && spec_ws(input, 10, 10));
    assert(spec_json_text(input, v));
}

/// `"\uD834\uDD1E"` (U+1D11E) decodes to its 4-byte UTF-8 encoding.
proof fn example_surrogate_pair() {
    let input = seq![
        0x22u8,
        0x5C, 0x75, 0x44, 0x38, 0x33, 0x34,
        0x5C, 0x75, 0x44, 0x44, 0x31, 0x45,
        0x22,
    ];
    let out = seq![0xF0u8, 0x9D, 0x84, 0x9E];
    assert(spec_u_escape(input, 1) && spec_u_escape(input, 7));
    assert(spec_u_escape_value(input, 1) == 0xD834);
    assert(spec_u_escape_value(input, 7) == 0xDD1E);
    assert(surrogate_pair_value(0xD834, 0xDD1E) == 0x1D11E);
    assert(spec_encode_code_point(0x1D11E) =~= out) by (compute);
    assert(spec_char(input, 1, 13, out));
    let cuts = seq![1nat, 13nat];
    let outs = seq![out];
    assert(outs.flatten() =~= out) by {
        reveal_with_fuel(Seq::flatten, 2);
    }
    assert(cuts.len() == 2 && outs.len() == 1);
    assert(cuts[0] == 1 && cuts[1] == 13 && outs[0] == out);
    assert(forall|i: int| 0 <= i < outs.len() ==>
        spec_char(input, cuts[i], #[trigger] cuts[i + 1], outs[i]));
    assert(spec_chars(input, 1, 13, out));
    assert(spec_string(input, 0, 14, out));
}

/// `01` is not a number: `int` does not allow a leading zero.
proof fn example_leading_zero_rejected() {
    let input = seq![0x30u8, 0x31];
    assert(!spec_number(input, 0, 2));
}

} // verus!

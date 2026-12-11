//! Lemmas relating the tokenizer's lexical specs (`spec_number_end`,
//! `spec_string_end`, `spec_decode`) to the byte-level grammar in `grammar_spec`.

use crate::byte_specs::*;
use crate::escape::*;
use crate::grammar_spec::*;
use crate::tokenizer::*;
use vstd::prelude::*;
use vstd::utf8::*;

verus! {

// =============================================================================
// UTF-8: vstd's decoder vs. `spec_encode_code_point`
// =============================================================================

proof fn lemma_w2_decode_encode(b0: u8, b1: u8)
    by (bit_vector)
    requires
        0xC0 <= b0 <= 0xDF,
        0x80 <= b1 <= 0xBF,
    ensures
        codepoint_width_2(b0, b1) <= 0x7FF,
        (0xC0u32 | (codepoint_width_2(b0, b1) >> 6)) as u8 == b0,
        (0x80u32 | (codepoint_width_2(b0, b1) & 0x3F)) as u8 == b1,
{
}

proof fn lemma_w3_decode_encode(b0: u8, b1: u8, b2: u8)
    by (bit_vector)
    requires
        0xE0 <= b0 <= 0xEF,
        0x80 <= b1 <= 0xBF,
        0x80 <= b2 <= 0xBF,
    ensures
        codepoint_width_3(b0, b1, b2) <= 0xFFFF,
        (0xE0u32 | (codepoint_width_3(b0, b1, b2) >> 12)) as u8 == b0,
        (0x80u32 | ((codepoint_width_3(b0, b1, b2) >> 6) & 0x3F)) as u8 == b1,
        (0x80u32 | (codepoint_width_3(b0, b1, b2) & 0x3F)) as u8 == b2,
{
}

proof fn lemma_w4_decode_encode(b0: u8, b1: u8, b2: u8, b3: u8)
    by (bit_vector)
    requires
        0xF0 <= b0 <= 0xF7,
        0x80 <= b1 <= 0xBF,
        0x80 <= b2 <= 0xBF,
        0x80 <= b3 <= 0xBF,
    ensures
        (0xF0u32 | (codepoint_width_4(b0, b1, b2, b3) >> 18)) as u8 == b0,
        (0x80u32 | ((codepoint_width_4(b0, b1, b2, b3) >> 12) & 0x3F)) as u8 == b1,
        (0x80u32 | ((codepoint_width_4(b0, b1, b2, b3) >> 6) & 0x3F)) as u8 == b2,
        (0x80u32 | (codepoint_width_4(b0, b1, b2, b3) & 0x3F)) as u8 == b3,
{
}

proof fn lemma_w2_encode_decode(cp: u32)
    by (bit_vector)
    requires
        0x80 <= cp <= 0x7FF,
    ensures
        0xC2 <= (0xC0u32 | (cp >> 6)) as u8 <= 0xDF,
        0x80 <= (0x80u32 | (cp & 0x3F)) as u8 <= 0xBF,
        codepoint_width_2((0xC0u32 | (cp >> 6)) as u8, (0x80u32 | (cp & 0x3F)) as u8) == cp,
{
}

proof fn lemma_w3_encode_decode(cp: u32)
    by (bit_vector)
    requires
        0x800 <= cp <= 0xFFFF,
    ensures
        0xE0 <= (0xE0u32 | (cp >> 12)) as u8 <= 0xEF,
        0x80 <= (0x80u32 | ((cp >> 6) & 0x3F)) as u8 <= 0xBF,
        0x80 <= (0x80u32 | (cp & 0x3F)) as u8 <= 0xBF,
        codepoint_width_3(
            (0xE0u32 | (cp >> 12)) as u8,
            (0x80u32 | ((cp >> 6) & 0x3F)) as u8,
            (0x80u32 | (cp & 0x3F)) as u8,
        ) == cp,
{
}

proof fn lemma_w4_encode_decode(cp: u32)
    by (bit_vector)
    requires
        0x10000 <= cp <= 0x10FFFF,
    ensures
        0xF0 <= (0xF0u32 | (cp >> 18)) as u8 <= 0xF4,
        0x80 <= (0x80u32 | ((cp >> 12) & 0x3F)) as u8 <= 0xBF,
        0x80 <= (0x80u32 | ((cp >> 6) & 0x3F)) as u8 <= 0xBF,
        0x80 <= (0x80u32 | (cp & 0x3F)) as u8 <= 0xBF,
        codepoint_width_4(
            (0xF0u32 | (cp >> 18)) as u8,
            (0x80u32 | ((cp >> 12) & 0x3F)) as u8,
            (0x80u32 | ((cp >> 6) & 0x3F)) as u8,
            (0x80u32 | (cp & 0x3F)) as u8,
        ) == cp,
{
}

/// An unescaped char accepted by `spec_string_end` (a valid UTF-8 scalar that
/// is not a control character, `"` or `\`) is a grammar `unescaped` char.
pub(crate) proof fn lemma_unescaped_sound(input: Seq<u8>, p: nat)
    requires
        p < input.len(),
        valid_first_scalar(input.subrange(p as int, input.len() as int)),
        input[p as int] >= 0x20,
        input[p as int] != QUOTATION_MARK(),
        input[p as int] != REVERSE_SOLIDUS(),
    ensures ({
        let s = input.subrange(p as int, input.len() as int);
        let n = length_of_first_scalar(s);
        let cp = decode_first_scalar(s);
        &&& spec_unescaped_code_point(cp)
        &&& n == spec_encode_code_point(cp).len()
        &&& p + n <= input.len()
        &&& input.subrange(p as int, p as int + n) =~= spec_encode_code_point(cp)
    }),
{
    let s = input.subrange(p as int, input.len() as int);
    let cp = decode_first_scalar(s);
    if is_leading_byte_width_1(s[0]) {
        let b0 = s[0];
        assert((b0 & 0x7F) as u32 == b0 as u32) by (bit_vector) requires b0 <= 0x7F;
    } else if is_leading_byte_width_2(s[0]) {
        lemma_w2_decode_encode(s[0], s[1]);
    } else if is_leading_byte_width_3(s[0]) {
        lemma_w3_decode_encode(s[0], s[1], s[2]);
    } else {
        lemma_w4_decode_encode(s[0], s[1], s[2], s[3]);
    }
}

/// A grammar `unescaped` char is accepted by `spec_string_end`'s UTF-8 branch.
pub(crate) proof fn lemma_unescaped_complete(input: Seq<u8>, p: nat, cp: u32)
    requires
        spec_unescaped_code_point(cp),
        p + spec_encode_code_point(cp).len() <= input.len(),
        input.subrange(p as int, (p + spec_encode_code_point(cp).len()) as int) =~= spec_encode_code_point(cp),
    ensures ({
        let s = input.subrange(p as int, input.len() as int);
        &&& valid_first_scalar(s)
        &&& length_of_first_scalar(s) == spec_encode_code_point(cp).len()
        &&& input[p as int] >= 0x20
        &&& input[p as int] != QUOTATION_MARK()
        &&& input[p as int] != REVERSE_SOLIDUS()
    }),
{
    let e = spec_encode_code_point(cp);
    let s = input.subrange(p as int, input.len() as int);
    assert(forall|k: int| 0 <= k < e.len() ==> s[k] == e[k]) by {
        assert forall|k: int| 0 <= k < e.len() implies s[k] == e[k] by {
            assert(input.subrange(p as int, (p + e.len()) as int)[k] == e[k]);
        }
    }
    assert(input[p as int] == e[0]);
    if cp <= 0x7F {
        assert((cp as u8 & 0x7F) as u32 == cp) by (bit_vector) requires cp <= 0x7F;
        assert(s[0] == cp as u8);
    } else if cp <= 0x7FF {
        lemma_w2_encode_decode(cp);
        assert(s[0] == e[0] && s[1] == e[1]);
    } else if cp <= 0xFFFF {
        lemma_w3_encode_decode(cp);
        assert(s[0] == e[0] && s[1] == e[1] && s[2] == e[2]);
    } else {
        lemma_w4_encode_decode(cp);
        assert(s[0] == e[0] && s[1] == e[1] && s[2] == e[2] && s[3] == e[3]);
    }
}

// =============================================================================
// Numbers
// =============================================================================

/// `spec_consume_digits` stops exactly at the end of a maximal digit run.
pub(crate) proof fn lemma_consume_digits_exact(input: Seq<u8>, p: nat, q: nat)
    requires
        spec_digits(input, p, q),
        q >= input.len() || !spec_is_ascii_digit(input[q as int]),
    ensures
        spec_consume_digits(input, p) == q,
    decreases q - p,
{
    if p < q {
        lemma_consume_digits_exact(input, p + 1, q);
    }
}

/// `spec_digits` holds on the run consumed by `spec_consume_digits`.
pub(crate) proof fn lemma_consume_digits_spec(input: Seq<u8>, p: nat)
    requires
        p <= input.len(),
    ensures
        spec_digits(input, p, spec_consume_digits(input, p)),
{
    lemma_consume_digits_geq(input, p);
    lemma_consume_digits_bounded(input, p);
    lemma_consume_digits_all_digits(input, p);
    assert forall|k: int| p <= k < spec_consume_digits(input, p) implies
        spec_is_ascii_digit(#[trigger] input[k]) by {
        assert(spec_is_ascii_digit(input[(k as nat) as int]));
    }
}

/// A byte that can follow a number in a JSON text without extending it.
pub open spec fn spec_number_follow(input: Seq<u8>, b: nat) -> bool {
    b >= input.len() || {
        let c = input[b as int];
        !spec_is_ascii_digit(c) && c != DOT() && c != LOWER_E() && c != UPPER_E()
    }
}

/// Soundness: the number recognized by the tokenizer is a grammar `number`.
pub(crate) proof fn lemma_number_sound(input: Seq<u8>, a: nat, b: nat)
    requires
        a <= input.len(),
        spec_number_end(input, a) == Some(b),
    ensures
        spec_number(input, a, b),
{
    let m0: nat = if a < input.len() && input[a as int] == DASH() { (a + 1) as nat } else { a };
    let m1 = spec_int_part_end(input, m0).unwrap();
    let m2 = spec_frac_part_end(input, m1).unwrap();
    if input[m0 as int] != ZERO() {
        lemma_consume_digits_spec(input, m0 + 1);
    }
    assert(spec_int(input, m0, m1));
    if m1 < input.len() && input[m1 as int] == DOT() {
        lemma_consume_digits_spec(input, m1 + 1);
        lemma_consume_digits_geq(input, m1 + 2);
    }
    assert(spec_opt_frac(input, m1, m2));
    if m2 < input.len() && (input[m2 as int] == LOWER_E() || input[m2 as int] == UPPER_E()) {
        let after_e = m2 + 1;
        let after_sign: nat =
            if after_e < input.len() && (input[after_e as int] == PLUS() || input[after_e as int] == DASH()) {
                (after_e + 1) as nat
            } else {
                after_e
            };
        lemma_consume_digits_spec(input, after_sign);
        lemma_consume_digits_geq(input, after_sign + 1);
    }
    assert(spec_opt_exp(input, m2, b));
}

/// Completeness: a grammar `number` followed by a byte that cannot extend it
/// is recognized by the tokenizer with the same end.
pub(crate) proof fn lemma_number_complete(input: Seq<u8>, a: nat, b: nat)
    requires
        spec_number(input, a, b),
        spec_number_follow(input, b),
    ensures
        spec_number_end(input, a) == Some(b),
{
    let (m0, m1, m2) = choose|m0: nat, m1: nat, m2: nat|
        a <= m0 && m0 <= m1 && m1 <= m2 && m2 <= b
        && (m0 == a || (m0 == a + 1 && input[a as int] == DASH()))
        && #[trigger] spec_int(input, m0, m1)
        && #[trigger] spec_opt_frac(input, m1, m2)
        && #[trigger] spec_opt_exp(input, m2, b);
    // The byte after each part (if any) does not extend that part.
    assert(m1 < input.len() ==> !spec_is_ascii_digit(input[m1 as int]));
    assert(m2 < input.len() ==> !spec_is_ascii_digit(input[m2 as int]));
    if input[m0 as int] != ZERO() {
        lemma_consume_digits_exact(input, m0 + 1, m1);
    }
    assert(spec_int_part_end(input, m0) == Some(m1));
    if m1 < m2 {
        lemma_consume_digits_exact(input, m1 + 1, m2);
    }
    assert(spec_frac_part_end(input, m1) == Some(m2));
    if m2 < b {
        if input[(m2 + 1) as int] == DASH() || input[(m2 + 1) as int] == PLUS() {
            lemma_consume_digits_exact(input, m2 + 2, b);
        } else {
            lemma_consume_digits_exact(input, m2 + 1, b);
        }
    }
    assert(spec_exp_part_end(input, m2) == Some(b));
}

// =============================================================================
// Strings
// =============================================================================

proof fn lemma_escaped_byte_simple(c: u8)
    ensures
        (spec_escaped_byte(c) is Some) == spec_is_simple_escape(c),
        spec_escaped_byte(c) is Some ==> spec_escaped_byte(c).unwrap() == spec_simple_escape_byte(c),
{
}

/// `spec_string_end` from `q` ends after `q`, within the input.
pub(crate) proof fn lemma_string_end_bounds(input: Seq<u8>, q: nat)
    requires
        spec_string_end(input, q) is Some,
    ensures
        q < spec_string_end(input, q).unwrap() <= input.len(),
    decreases input.len() - q,
{
    if input[q as int] == QUOTATION_MARK() {
    } else if input[q as int] == REVERSE_SOLIDUS() {
        if spec_is_simple_escape(input[(q + 1) as int]) {
            lemma_string_end_bounds(input, q + 2);
        } else {
            lemma_string_end_bounds(input, q + 6);
        }
    } else {
        let len = length_of_first_scalar(input.subrange(q as int, input.len() as int));
        lemma_string_end_bounds(input, (q + len) as nat);
    }
}

/// Decoding a run of bytes without `\` copies them.
proof fn lemma_decode_plain_run(input: Seq<u8>, p: nat, q: nat, e: nat)
    requires
        p <= q <= e <= input.len(),
        forall|k: int| p <= k < q ==> input[k] != REVERSE_SOLIDUS(),
    ensures
        spec_decode(input, p, e) is Some <==> spec_decode(input, q, e) is Some,
        spec_decode(input, q, e) is Some ==>
            spec_decode(input, p, e).unwrap() =~= input.subrange(p as int, q as int) + spec_decode(input, q, e).unwrap(),
    decreases q - p,
{
    if p < q {
        lemma_decode_plain_run(input, p + 1, q, e);
        if spec_decode(input, q, e) is Some {
            assert(input.subrange(p as int, q as int)
                =~= seq![input[p as int]] + input.subrange(p as int + 1, q as int));
        }
    }
}

/// The bytes of a valid UTF-8 scalar other than `\` contain no `\`.
proof fn lemma_scalar_no_backslash(input: Seq<u8>, p: nat)
    requires
        p < input.len(),
        valid_first_scalar(input.subrange(p as int, input.len() as int)),
        input[p as int] != REVERSE_SOLIDUS(),
    ensures ({
        let n = length_of_first_scalar(input.subrange(p as int, input.len() as int));
        &&& 1 <= n <= 4 && p + n <= input.len()
        &&& forall|k: int| p <= k < p + n ==> input[k] != REVERSE_SOLIDUS()
    }),
{
    let s = input.subrange(p as int, input.len() as int);
    assert(forall|k: int| 0 <= k < s.len() ==> s[k] == input[p + k]);
}

/// `outs.skip(i).flatten()` unfolds one element at a time.
proof fn lemma_flatten_skip(outs: Seq<Seq<u8>>, i: int)
    requires
        0 <= i < outs.len(),
    ensures
        outs.skip(i).flatten() =~= outs[i] + outs.skip(i + 1).flatten(),
{
    assert(outs.skip(i).drop_first() =~= outs.skip(i + 1));
}

/// Completeness: the body of a grammar string, from char `i` on, is accepted
/// by `spec_string_end` and decoded by `spec_decode` to the remaining chars' bytes.
proof fn lemma_chars_complete_from(
    input: Seq<u8>, b: nat, cuts: Seq<nat>, outs: Seq<Seq<u8>>, i: int,
)
    requires
        1 <= b <= input.len(),
        input[b - 1] == QUOTATION_MARK(),
        cuts.len() == outs.len() + 1,
        cuts[outs.len() as int] == b - 1,
        forall|j: int| 0 <= j < outs.len() ==> spec_char(input, cuts[j], #[trigger] cuts[j + 1], outs[j]),
        0 <= i <= outs.len(),
    ensures
        spec_string_end(input, cuts[i]) == Some(b),
        spec_decode(input, cuts[i], (b - 1) as nat) == Some(outs.skip(i).flatten()),
    decreases outs.len() - i,
{
    let e = (b - 1) as nat;
    if i == outs.len() {
        assert(outs.skip(i).len() == 0);
        return;
    }
    let c = cuts[i];
    let d = cuts[i + 1];
    assert(spec_char(input, c, d, outs[i]));
    lemma_chars_complete_from(input, b, cuts, outs, i + 1);
    lemma_flatten_skip(outs, i);
    // Positions only increase along the cuts, so `d <= e`.
    lemma_cuts_le(input, cuts, outs, i + 1);
    if exists|cp: u32| spec_unescaped_code_point(cp)
        && #[trigger] spec_encode_code_point(cp) =~= outs[i]
        && spec_literal(input, c, d, outs[i])
    {
        let cp = choose|cp: u32| spec_unescaped_code_point(cp)
            && #[trigger] spec_encode_code_point(cp) =~= outs[i]
            && spec_literal(input, c, d, outs[i]);
        lemma_unescaped_complete(input, c, cp);
        lemma_scalar_no_backslash(input, c);
        lemma_decode_plain_run(input, c, d, e);
    } else if d == c + 2 && input[c as int] == REVERSE_SOLIDUS()
        && spec_escaped_byte(input[(c + 1) as int]) is Some
    {
        lemma_escaped_byte_simple(input[(c + 1) as int]);
    } else if d == c + 6 {
        assert(!spec_is_simple_escape(LOWER_U()));
    } else {
        assert(!spec_is_simple_escape(LOWER_U()));
        assert(spec_string_end(input, c + 6) == spec_string_end(input, c + 12));
    }
}

/// Cut points are increasing, so every cut from `i` on is at most the last.
proof fn lemma_cuts_le(input: Seq<u8>, cuts: Seq<nat>, outs: Seq<Seq<u8>>, i: int)
    requires
        cuts.len() == outs.len() + 1,
        forall|j: int| 0 <= j < outs.len() ==> spec_char(input, cuts[j], #[trigger] cuts[j + 1], outs[j]),
        0 <= i <= outs.len(),
    ensures
        cuts[i] <= cuts[outs.len() as int],
    decreases outs.len() - i,
{
    if i < outs.len() {
        assert(spec_char(input, cuts[i], cuts[i + 1], outs[i]));
        lemma_cuts_le(input, cuts, outs, i + 1);
    }
}

/// Completeness: a grammar string is a string token whose body decodes to `decoded`.
pub(crate) proof fn lemma_string_complete(input: Seq<u8>, a: nat, b: nat, decoded: Seq<u8>)
    requires
        spec_string(input, a, b, decoded),
    ensures
        a + 2 <= b <= input.len(),
        input[a as int] == QUOTATION_MARK(),
        spec_string_end(input, a + 1) == Some(b),
        spec_decode(input, a + 1, (b - 1) as nat) == Some(decoded),
{
    let (cuts, outs) = choose|cuts: Seq<nat>, outs: Seq<Seq<u8>>|
        #![trigger cuts.len(), outs.flatten()]
        cuts.len() == outs.len() + 1 && cuts[0] == a + 1 && cuts[outs.len() as int] == b - 1
        && (forall|i: int| 0 <= i < outs.len() ==>
            spec_char(input, cuts[i], #[trigger] cuts[i + 1], outs[i]))
        && decoded =~= outs.flatten();
    lemma_chars_complete_from(input, b, cuts, outs, 0);
    assert(outs.skip(0) =~= outs);
}

/// Soundness: a string body accepted by `spec_string_end` from `p` and decoded
/// by `spec_decode` is a grammar `*char` with the same decoding.
proof fn lemma_chars_sound_from(input: Seq<u8>, p: nat, b: nat)
    requires
        spec_string_end(input, p) == Some(b),
        spec_decode(input, p, (b - 1) as nat) is Some,
    ensures
        spec_chars(input, p, (b - 1) as nat, spec_decode(input, p, (b - 1) as nat).unwrap()),
    decreases b - p,
{
    let e = (b - 1) as nat;
    lemma_string_end_bounds(input, p);
    if input[p as int] == QUOTATION_MARK() {
        let cuts = seq![p];
        let outs: Seq<Seq<u8>> = seq![];
        assert(cuts.len() == outs.len() + 1 && outs.flatten() =~= Seq::<u8>::empty());
        return;
    }
    let (q, out) = if input[p as int] == REVERSE_SOLIDUS() {
        let esc = input[(p + 1) as int];
        if spec_is_simple_escape(esc) {
            lemma_escaped_byte_simple(esc);
            ((p + 2) as nat, seq![spec_simple_escape_byte(esc)])
        } else {
            let cp = spec_decode_hex4(input, (p + 2) as nat) as u32;
            lemma_string_end_bounds(input, p + 6);
            if is_high_surrogate(cp) {
                assert(p + 12 <= e && input[(p + 6) as int] == REVERSE_SOLIDUS()
                    && input[(p + 7) as int] == LOWER_U() && spec_is_hex_quad(input, p + 8));
                assert(!spec_is_simple_escape(LOWER_U()));
                assert(spec_string_end(input, p + 6) == spec_string_end(input, p + 12));
                let low = spec_decode_hex4(input, (p + 8) as nat) as u32;
                ((p + 12) as nat, spec_encode_code_point(surrogate_pair_value(cp, low)))
            } else {
                ((p + 6) as nat, spec_encode_code_point(cp))
            }
        }
    } else {
        lemma_unescaped_sound(input, p);
        lemma_scalar_no_backslash(input, p);
        let n = length_of_first_scalar(input.subrange(p as int, input.len() as int));
        lemma_string_end_bounds(input, (p + n) as nat);
        lemma_decode_plain_run(input, p, (p + n) as nat, e);
        ((p + n) as nat, input.subrange(p as int, p as int + n))
    };
    lemma_string_end_bounds(input, q);
    assert(spec_char(input, p, q, out));
    assert(spec_decode(input, p, e).unwrap() =~= out + spec_decode(input, q, e).unwrap());
    lemma_chars_sound_from(input, q, b);
    let rest = spec_decode(input, q, e).unwrap();
    let (cuts, outs) = choose|cuts: Seq<nat>, outs: Seq<Seq<u8>>|
        #![trigger cuts.len(), outs.flatten()]
        cuts.len() == outs.len() + 1 && cuts[0] == q && cuts[outs.len() as int] == e
        && (forall|i: int| 0 <= i < outs.len() ==>
            spec_char(input, cuts[i], #[trigger] cuts[i + 1], outs[i]))
        && rest =~= outs.flatten();
    let cuts2 = seq![p] + cuts;
    let outs2 = seq![out] + outs;
    assert(outs2.drop_first() =~= outs);
    assert(outs2.flatten() =~= out + rest);
    assert forall|i: int| 0 <= i < outs2.len() implies
        spec_char(input, cuts2[i], #[trigger] cuts2[i + 1], outs2[i]) by {
        if i > 0 {
            assert(cuts2[i] == cuts[i - 1] && cuts2[i + 1] == cuts[i] && outs2[i] == outs[i - 1]);
        }
    }
    assert(cuts2.len() == outs2.len() + 1 && cuts2[outs2.len() as int] == e);
}

/// Soundness: a string token whose body decodes to `decoded` is a grammar string.
pub(crate) proof fn lemma_string_sound(input: Seq<u8>, a: nat, b: nat, decoded: Seq<u8>)
    requires
        a < input.len(),
        input[a as int] == QUOTATION_MARK(),
        spec_string_end(input, a + 1) == Some(b),
        spec_decode(input, a + 1, (b - 1) as nat) == Some(decoded),
    ensures
        spec_string(input, a, b, decoded),
{
    lemma_string_end_bounds(input, a + 1);
    lemma_string_end_last_quote(input, a + 1);
    lemma_chars_sound_from(input, a + 1, b);
}

/// `spec_string_end` stops right after a `"`.
proof fn lemma_string_end_last_quote(input: Seq<u8>, q: nat)
    requires
        spec_string_end(input, q) is Some,
    ensures
        input[spec_string_end(input, q).unwrap() - 1] == QUOTATION_MARK(),
    decreases input.len() - q,
{
    if input[q as int] == QUOTATION_MARK() {
    } else if input[q as int] == REVERSE_SOLIDUS() {
        if spec_is_simple_escape(input[(q + 1) as int]) {
            lemma_string_end_last_quote(input, q + 2);
        } else {
            lemma_string_end_last_quote(input, q + 6);
        }
    } else {
        let len = length_of_first_scalar(input.subrange(q as int, input.len() as int));
        lemma_string_end_last_quote(input, (q + len) as nat);
    }
}

} // verus!

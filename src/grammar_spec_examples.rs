//! Example texts the byte-level grammar in `grammar_spec` accepts or rejects.
//! These check that the spec is not vacuous; they are not part of the spec.

use crate::byte_specs::*;
use crate::grammar_spec::*;
use crate::json_spec::JsonValueSpec;
use vstd::prelude::*;

verus! {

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

    let spans = seq![ValueSpan { start: 2, end: 3 }, ValueSpan { start: 5, end: 8 }];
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

    let spans = seq![MemberSpan { key_start: 1, key_end: 4, value_start: 5, value_end: 9 }];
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

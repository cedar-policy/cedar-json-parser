//! # cedar-json-parser
//!
//! A formally verified JSON parser (RFC 8259) built with [Verus](https://github.com/verus-lang/verus).
//!
//! This crate provides a single entry point, [`parse_json`], which tokenizes and parses
//! a byte slice as a JSON document. The implementation is proven correct against the
//! RFC 8259 grammar using Verus's SMT-backed verification. When reading the RFC 8259 specification,
//! we interpret the following "SHOULD" in "the names within an object SHOULD be unique" as a
//! "MUST"; we enforce uniqueness of keys in objects.
//!
//! ## Verified properties
//!
//! - **Soundness**: if `parse_json` returns `Ok(v)`, the input is a JSON text under the byte-level
//!   grammar `grammar_spec::spec_json_text` and `v` matches the value it denotes.
//! - **Completeness**: if the input is a JSON text under `grammar_spec::spec_json_text` nested at
//!   most [`MAX_NESTING_DEPTH`] deep (see `grammar_spec::spec_depth_le`), `parse_json` returns
//!   `Ok(v)` with `v` matching that value.
//! - **Safety**: the parser never panics on arbitrary inputs, unless an out-of-memory or a
//!   stack overflow occurs. The tokenizer does limit nesting to [`tokenizer::MAX_NESTING_DEPTH`]
//!   to avoid such cases.
//!
//! [`grammar_spec`] is the RFC 8259 grammar with two restrictions: object keys must be distinct
//! after decoding, and `\u` escapes of surrogates must form a high/low pair. Texts that use
//! duplicate keys or unpaired surrogate escapes conform to RFC 8259 but are rejected.
//!
//! ## Usage
//!
//! ```
//! use cedar_json_parser::{parse_json, JsonValue};
//!
//! let input = br#"{"key": [1, 2, 3]}"#;
//! match parse_json(input) {
//!     Ok(value) => { /* process JsonValue tree */ }
//!     Err(e) => { /* handle ParseJsonError */ }
//! }
//! ```

// Verus `use` statements and spec functions are erased during normal compilation,
// which causes spurious unused-import and dead-code warnings.
#![allow(unused_imports, dead_code)]

#[allow(non_snake_case)]
pub(crate) mod byte_specs;
pub(crate) mod conformance;
pub(crate) mod decimal;
pub(crate) mod dedup;
pub(crate) mod escape;
pub(crate) mod fuel_mono;
pub(crate) mod grammar_proofs;
pub mod grammar_spec;
mod grammar_spec_examples;
pub mod json_spec;
pub(crate) mod lexical_lemmas;
mod parser;
pub(crate) mod token_lemmas;
pub(crate) mod tokenizer;
pub(crate) mod utf8_validation;

pub use json_spec::JsonValueSpec;
pub use parser::{parse_json, JsonValue, ObjectEntry, ParseError, ParseJsonError};
pub use tokenizer::{Token, TokenKind, TokenizeError, MAX_NESTING_DEPTH};

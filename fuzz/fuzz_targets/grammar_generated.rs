// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2114: grammar-derived complete units through the S1-to-S4 spine compile
//! (parse, select, check and package).
//! The bytes select a target production and steer the grammar's choices,
//! optional parts and repetitions; every outcome must be a result, a typed
//! refusal located in the source, or a stated limit
//! (`fsl_bench::grammar_generator::oracle`).

#![no_main]

use fsl_bench::grammar_generator::{compile, from_bytes, oracle};
use fsl_cst::ParserContext;
use ix_trace_rs::trace;
use libfuzzer_sys::fuzz_target;

#[trace("TC-903")]
fn grammar_generated(data: &[u8]) {
    let sentence = from_bytes(data);
    let outcome = compile(&sentence.source, &ParserContext::new());
    if let Err(violation) = oracle(&outcome) {
        panic!("{violation:?}\n{}", sentence.source);
    }
}

fuzz_target!(|data: &[u8]| grammar_generated(data));

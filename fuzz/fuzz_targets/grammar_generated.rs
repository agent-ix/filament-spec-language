// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2114: grammar-derived complete units through the S1-S3 compile path.

#![no_main]

use fsl_cst::ParserContext;
use ix_trace_rs::trace;
use libfuzzer_sys::fuzz_target;

#[trace("TC-903")]
fn grammar_generated(data: &[u8]) {
    let sentence = fsl_bench::grammar_generator::from_bytes(data);
    let input = fsl_bench::deep_input::DeepInput {
        shape: fsl_bench::deep_input::Shape::Expression(Vec::new()),
        source: sentence.source,
    };
    let _outcome = input.compile_with_context(&ParserContext::new());
}

fuzz_target!(|data: &[u8]| grammar_generated(data));

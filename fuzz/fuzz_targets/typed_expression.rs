// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2115: bounded typed expressions through linked checking.

#![no_main]

use fsl_cst::ParserContext;
use ix_trace_rs::trace;
use libfuzzer_sys::fuzz_target;

#[trace("FR-091-AC-40", "TC-1028")]
fn typed_expression(data: &[u8]) {
    let ill_typed = data.get(1).is_some_and(|byte| byte & 1 == 1);
    let input = fsl_bench::typed_expression::from_bytes(data, ill_typed);
    let result = fsl_bench::typed_expression::check(&input, &ParserContext::new());
    if input.ill_typed {
        let refusal = result
            .expect_err("the generated mismatch must be refused")
            .into_refused()
            .expect("a type mismatch is an input refusal");
        assert_eq!(refusal.code(), fsl_foundation::Code::IllTyped);
    } else {
        assert!(result.is_ok(), "{}", input.source);
    }
}

fuzz_target!(|data: &[u8]| typed_expression(data));

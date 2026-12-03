// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded temporal trace mutations; run with `make fuzz-temporal_trace`.
#![no_main]

use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| fsl_bench::temporal_trace::fuzz(data));

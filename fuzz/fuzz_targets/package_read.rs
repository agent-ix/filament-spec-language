// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fuzz the production I2 package reader and package-only evaluator.

#![no_main]

use std::sync::OnceLock;

use fsl_bench::package_read::PackageRead;
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    static READER: OnceLock<PackageRead> = OnceLock::new();
    let reader =
        READER.get_or_init(|| PackageRead::prepare().expect("repository seed packages compile"));
    reader.exercise(data);
});

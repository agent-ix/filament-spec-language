// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-4184: no non-test function in the scanned crates spans more than 1,000
//! lines; `cargo xtask function-size` runs the same scan. The default-crates scan
//! returns as a test with the last split.

#[ix_trace_rs::trace("QSL-4184")]
#[test]
fn a_crate_with_a_function_over_the_limit_fails_and_names_it() {
    let directory = tempfile::tempdir().expect("temporary directory");
    let source = directory.path().join("sample").join("src");
    std::fs::create_dir_all(&source).expect("source directory");
    let body = "    let _x = 1;\n".repeat(1_001);
    std::fs::write(
        source.join("lib.rs"),
        format!("fn long() {{\n{body}}}\nfn short() {{}}\n"),
    )
    .expect("source file");
    let error = xtask::function_size::run(directory.path(), &["sample".to_owned()])
        .expect_err("a 1,003 line function is over the limit");
    let text = error.to_string();
    assert!(text.contains("fn long is 1003 lines"), "{text}");
    assert!(!text.contains("fn short"), "{text}");
}

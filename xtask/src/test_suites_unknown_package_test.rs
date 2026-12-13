// SPDX-License-Identifier: AGPL-3.0-or-later
#[test]
#[trace("TC-950", "NFR-014-AC-1")]
fn an_unknown_package_is_refused_by_cargo_before_the_guard_checks_anything() {
    let dir = doc_workspace("test = false\n");
    let error = run_doc_workspace(&dir, DOC_FIXTURE_E_EMPTY, &["-p", "no-such-package"])
        .expect_err("cargo refuses an unknown package");
    assert!(
        matches!(
            error,
            Error::TestSuitesCargoFailed {
                step: "cargo test --no-run",
                ..
            }
        ),
        "{error}"
    );
    assert_eq!(i32::from(error.exit_code()), {
        let direct = direct_cargo_code(&dir, &["test", "--no-run", "-p", "no-such-package"]);
        assert_ne!(direct, 0);
        direct
    });
}

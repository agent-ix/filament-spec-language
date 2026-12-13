// SPDX-License-Identifier: AGPL-3.0-or-later
/// FR-286-AC-40: only the `missing_import`/`missing-selection` pair carries
/// a `selection`; any other diagnostic is left as built.
#[trace("TC-3203", "FR-286-AC-40")]
#[test]
fn a_selection_is_written_only_on_the_missing_selection_pair() {
    for (cause, code) in [
        (Some("invalid-value"), "missing_import"),
        (None, "missing_import"),
        (Some("missing-selection"), "ill_typed"),
    ] {
        let built = OutcomeDiagnostic::new(cause, code, None, "m");
        let marked = built
            .clone()
            .with_selection(Some(hint::MissingSelection::Model));
        assert_eq!(marked, built, "{code}/{cause:?}");
        assert_eq!(marked.selection, None);
    }
    let pair = OutcomeDiagnostic::new(Some("missing-selection"), "missing_import", None, "m");
    assert_eq!(pair.clone().with_selection(None), pair);
}

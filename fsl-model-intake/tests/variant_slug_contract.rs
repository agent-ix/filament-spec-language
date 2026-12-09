// SPDX-License-Identifier: AGPL-3.0-or-later
//! Contract coverage for variant case identity and its extracted slug.

use ix_trace_rs::trace;

#[trace("FR-056-AC-75")]
#[test]
fn fsl_variant_case_identity_matches_fcd_slug_for_hand_derived_names() {
    for (name, expected_slug) in [("Gold", "Gold"), ("gold", "gold"), ("A  B", "A-B")] {
        let slug = agent_ix_extraction_frontend::slug(name).expect("accepted name has slug");
        assert_eq!(slug, expected_slug);
        assert_eq!(
            fsl_semantics::model::intake::variant_case_identity("acme/orders", "Tier", name)
                .as_deref(),
            Some(format!("ix://acme/orders/variant/Tier-{slug}").as_str())
        );
    }

    assert!(agent_ix_extraction_frontend::slug("é").is_err());
    assert_eq!(
        fsl_semantics::model::intake::variant_case_identity("acme/orders", "Tier", "é"),
        None
    );
}

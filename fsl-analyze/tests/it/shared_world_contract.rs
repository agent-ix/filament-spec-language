// SPDX-License-Identifier: AGPL-3.0-or-later
//! The shared fixture's contract: the bytes of its snapshot writer, which
//! feed document digests, and the stages its pipeline stops at. No acceptance
//! criterion states either, so these tests carry no trace tag.

use serde_json::json;

use crate::shared_world::{
    declarations, ModelDocuments, OperationClauses, UnitFailure, UnitSource,
};

#[test]
fn the_snapshot_writer_provisions_the_exact_envelope_bytes() {
    let mut documents = ModelDocuments::without_models();
    let label = documents.write("s7", "test/m", vec![json!({"population": "p"})]);

    assert_eq!(
        (label.authority.as_str(), label.identity.as_str()),
        ("test", "s7")
    );
    let provisioned: Vec<_> = documents.snapshot_bytes().collect();
    let [(reference, bytes)] = provisioned.as_slice() else {
        panic!("one snapshot: {provisioned:?}");
    };
    assert_eq!(**reference, label);
    assert_eq!(
        std::str::from_utf8(bytes).expect("UTF-8"),
        "{\"anchor\":{\"kind\":\"initialization\",\"name\":\"start\"},\
         \"format\":\"filament.state.snapshot/v1\",\
         \"identity\":{\"authority\":\"test\",\"identity\":\"s7\"},\
         \"model\":{\"identity\":\"test/m\"},\"observation\":\"current\",\
         \"populations\":[{\"population\":\"p\"}]}"
    );
}

#[test]
fn the_pipeline_names_the_stage_a_unit_stops_at() {
    let documents = ModelDocuments::without_models();
    let source = UnitSource {
        authority: "agent-ix",
        identity: "shared-world",
        path: "shared.native",
    };
    let stopped = |text: &str| {
        declarations(
            text,
            &source,
            "package",
            &documents.packages,
            OperationClauses::Parsed,
            Vec::new(),
        )
        .err()
    };
    let header = "language \"ix:native\" edition \"1-draft\";\n\
                  profile v = \"filament.value.complete/v1\";\n";

    assert!(matches!(
        stopped("not a unit"),
        Some(UnitFailure::Syntax(_))
    ));
    assert!(matches!(
        stopped(&format!("{header}model M = \"test/absent\";\n")),
        Some(UnitFailure::Admission(_))
    ));
    assert!(stopped(&format!(
        "{header}function f using v(): Boolean pure {{ true }}\n"
    ))
    .is_none());
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-280-AC-12: the executor support types are usable by an external crate.

use fsl_command::command::{
    GeneratePackageRequirementRows, GeneratePreparation, GenerateRegistryEntry, GenerateRouteInputs,
};
use ix_trace_rs::trace;

/// An external caller can build the preparation tuple.
fn prepared(record: GenerateRegistryEntry) -> GeneratePreparation<()> {
    Ok(((), Vec::new(), vec![record]))
}

#[test]
#[trace("FR-280-AC-12")]
fn generate_executor_support_types_have_public_construction_paths() {
    let subject = fsl_analyze::analyze::document::SubjectSelection::default();
    let mut budget = fsl_package::NativeJoinLimits::new(100, 100).budget();
    let _context = GenerateRouteInputs {
        subject: &subject,
        model_input: None,
        hybrid_read: None,
        native_join_budget: &mut budget,
        hybrid_work_limit: 100,
    };
    let _route = GeneratePackageRequirementRows::route_context;
    let record = GenerateRegistryEntry {
        backend: fsl_foundation::BackendId::new("external-construction-fixture"),
        tool: fsl_analyze::analyze::BackendTool::new("fixture", "1").unwrap(),
    };
    let (_, _, registry) = prepared(record).unwrap();
    assert_eq!(
        registry[0].wire()["tool"],
        serde_json::json!({"name":"fixture", "version":"1"})
    );
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The emission requests the emitter tests share.

use super::*;

/// Compare a fresh ordinary emission with the current canonical fixture.
/// A timed fixture exercises both internal time-source append helpers.
pub(super) fn assert_checked_owner_bytes(package: &CheckedPackage, expected: &[u8]) {
    assert!(!crate::has_original_source_operation(package));
    assert!(crate::remembered_emission(package).is_none());
    let emission = crate::emit(package, &crate::EmitRequest::new(ceiling()))
        .expect("the ordinary entry emits");
    assert_eq!(emission.package().bytes(), expected);
    let wire: Value = serde_json::from_slice(expected).unwrap();
    assert!(!wire["lock"].to_string().contains("filament.value.accounting/"));
}

/// The entry with the fixture ceiling the caller must state. A package that
/// carries its original prepared owner emits through that explicit operation.
pub(super) fn emit_checked(package: &CheckedPackage) -> Result<Emission, EmitRefusal> {
    emit_checked_with_limits(package, ceiling())
}

pub(super) fn emit_checked_with_typed_graph(
    package: &CheckedPackage,
) -> (
    Emission,
    (
        Vec<filament_contract_model::CheckedSemanticNodeV2>,
        Vec<filament_contract_model::CheckedSourceMapEntry>,
    ),
) {
    let mut typed_graph = None;
    let mut observer = |event: crate::test_support::EmitProbeEvent<'_>| {
        if let crate::test_support::EmitProbeEvent::TypedGraph(nodes, map) = event {
            typed_graph = Some((nodes.to_vec(), map.to_vec()));
        }
    };
    let emission = {
        let probe = std::cell::RefCell::new(crate::test_support::EmissionProbe::new(&mut observer));
        crate::emit(package, &crate::EmitRequest::new(ceiling()).probe(&probe))
            .expect("the package emits")
    };
    (
        emission,
        typed_graph.expect("the observer received the typed graph"),
    )
}

/// The entry with an explicit ceiling for a measured large fixture.
pub(super) fn emit_checked_with_limits(
    package: &CheckedPackage,
    limits: crate::EmitLimits,
) -> Result<Emission, EmitRefusal> {
    if crate::has_original_source_operation(package) {
        crate::original_source_operation(package)?
            .emit(&crate::EmitRequest::new(limits))
    } else {
        crate::emit(package, &crate::EmitRequest::new(limits))
    }
}

pub(super) fn protocol_results(
    package: &CheckedPackage,
) -> Result<ProtocolEmission<'_>, EmitRefusal> {
    crate::emit(
        package,
        &crate::EmitRequest::new(ceiling())
            .through_original_operation()
            .protocol_results(),
    )
}

pub(super) fn emit_package(
    package: &CheckedPackage,
    regions: impl Fn(&Location) -> Option<SourceRegion>,
) -> Result<Emission, EmitRefusal> {
    if crate::has_original_source_operation(package) {
        crate::original_source_operation(package)?
            .emit(&crate::EmitRequest::new(ceiling()).regions(&regions))
    } else {
        crate::emit(
            package,
            &crate::EmitRequest::new(ceiling()).regions(&regions),
        )
    }
}

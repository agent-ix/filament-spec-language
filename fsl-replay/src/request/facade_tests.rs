// SPDX-License-Identifier: AGPL-3.0-or-later
//! Decoded requests that exercise the upper executor and diagnostic writer.
use super::decoder::{decode, to_wire};
use super::fixture::wire;
use super::ReplayRequestRefusal;
use crate::target::{ReplayTarget, ReplayTargetMembers, RequestTargetWire};
use filament_exact::Identifier;
use fsl_foundation::QualifiedName;
use fsl_semantics::library::LibraryName;
use ix_trace_rs::trace;

/// FR-865-AC-21, FR-286-AC-40: the refusal of a package reference with no
/// byte-provision entry is `missing_import`/`missing-selection` and its
/// diagnostic carries the `byte-provision` kind and that row's hint.
#[trace("TC-3199", "FR-865-AC-21", "FR-865-AC-24", "FR-286-AC-40")]
#[test]
fn incomplete_byte_provision_diagnostic_carries_its_selection() {
    let mut incomplete = wire(1);
    incomplete.byte_provision.clear();
    let refused = decode(incomplete, crate::ReplayLimits::default()).unwrap_err();
    let document =
        crate::OutcomeDocument::from_replay_refusal(&crate::ReplayRefusal::Request(refused));
    let diagnostic = document.diagnostics().first().expect("one diagnostic");
    let wire = crate::outcome_diagnostic_fixture::assert_diagnostic_valid(diagnostic);
    let diagnostic = &wire;
    assert_eq!(diagnostic["code"], "missing_import", "{wire}");
    assert_eq!(diagnostic["cause"], "missing-selection", "{wire}");
    assert_eq!(diagnostic["selection"], "byte-provision", "{wire}");
    assert_eq!(
        diagnostic["hint"],
        "Add a byte_provision entry for the named source to the replay request.",
        "{wire}"
    );
}

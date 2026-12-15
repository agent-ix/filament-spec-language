// SPDX-License-Identifier: AGPL-3.0-or-later
//! Clockless admitted clauses keep an absent optional binding channel.

use super::*;
use crate::refinement_cas::{World, UNLIMITED};
use filament_exact::{Cancel, Origin, Role};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::PackageModelInput;
use fsl_package_base::{EmitLimits, V2ReadLimits};
use fsl_package_read::bare::{BarePackage, BareSupply};
use fsl_package_write::EmitRequest;
use ix_trace_rs::trace;
use std::sync::{Arc, Mutex};

#[test]
#[trace("FR-1051-AC-43")]
fn an_infinite_native_reading_accepts_its_absent_optional_binding_table() {
    let world = World::new(
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
        temporal Clockless using inf over (c: Impl::Counter) clock \"model-steps\" on origin {\n\
        always holds(c.value >= 0) }\n",
    );
    let emission =
        fsl_package_write::emit(world.package(), &EmitRequest::new(EmitLimits::fixture())).unwrap();
    let limits = V2ReadLimits::fixture();
    let admitted = fsl_package_read::internal::package_admission::admit_checked_package(
        emission.package().bytes(),
        world.package_provision(),
        limits,
    )
    .unwrap();
    assert!(
        admitted.temporal_bindings().is_none(),
        "the genuine writer omits the unused optional channel"
    );
    let mut budget = limits.native_join_budget();
    let identities = fsl_package_read::identity_rows(&emission, &admitted, &mut budget).unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: None,
            },
            &mut budget,
        )
        .unwrap();
    let cancel = Cancel::new();
    let input = PackageModelInput::of_with_native_budget(
        &bare,
        world.package_provision(),
        Default::default(),
        &cancel,
        Some(&mut budget),
    )
    .unwrap()
    .with_reference_budget(
        Arc::new(Mutex::new(budget)),
        IdentityLimits {
            input_bytes: 1_000_000,
        },
    );
    let named = admitted
        .temporal_clause_names()
        .unwrap()
        .iter()
        .find(|row| row.name.as_ref() == "Clockless")
        .unwrap();
    let claim = OccurrenceKey::new(
        bare.node_key(&named.declaration).unwrap(),
        Origin::new(Role::new("claim"), named.occurrence),
    );
    let simulation = world.concrete_request(UNLIMITED);
    let subject = CheckedSubject {
        package: SubjectPackage::Package(&input),
        binding: super::super::subject::SubjectBinding {
            packages: simulation.packages,
            snapshots: simulation.snapshots,
            initial: simulation.initial,
            universe_selectors: Vec::new(),
            universes: simulation.universes,
        },
        limits: simulation.limits,
        proof_bounds: Vec::new(),
        reference_budget: None,
    };
    for selected in [
        SettlementClockSelection::RetainedNative,
        SettlementClockSelection::Configured(Vec::new()),
    ] {
        validate_settlement_clocks(
            &subject,
            CheckItem::Clause { claim: &claim },
            &[],
            &selected,
        )
        .expect("an infinite clause requires no clock row in either explicit mode");
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The independent plan checker reads counted policies on both original routes.

use std::collections::BTreeMap;

use filament_eval::StorageLimits;
use filament_exact::Cancel;
use fsl_eval::simulation::model::{ModelSimState, ModelSimulationRequest, ModelSystem};
use fsl_foundation::budget::Budget;
use fsl_replay::{
    check_plan_certificate, checked_subject, PlanCertificateCheckRequest, PlanCertificateOutcome,
    PlanCertificateRule, PlanCertificateSelection, SourcePlanSelection,
};
use fsl_replay_base::test_support::fixture_storage;
use fsl_replay_spine::route::{route_bounds, route_ctx, test_limits};
use ix_trace_rs::trace;

use super::plan_counter_subject::{two_entry_transport, with_counter_subject};

/// The same real native prefix leaves the goal undefined under either
/// window. The cut and terminal stutter calibrations carry the origin
/// capture across the switch from value 1 to value 2.
#[test]
#[trace("FR-1012-AC-15", "FSpec-FR-803-AC-5")]
fn independent_event_windows_preserve_undefined_on_both_original_routes() {
    const DECLARATIONS: &str = r#"
        type Lengths = Int[1,1];
        post Advance using v on M::Counter::inc {
            (pre(self.value) = 1 and self.value = 2)
            or (pre(self.value) = 2 and self.value = 3)
        }
        pre NoDouble using v on M::Counter::double { false }
        synthesis Reach using v grammar M::Counter domain Lengths satisfies { true };
        temporal Before using positions over (c: M::Counter) clock "model-steps" on origin {
            capture start: Integer = c.value;
            eventually[1,1] holds(q(c.value - start) = 0)
        }
        temporal After using positions over (c: M::Counter) clock "model-steps" on origin {
            capture start: Integer = c.value;
            eventually[0,2] holds(q(start + 1 - c.value) = 0)
        }
        temporal Stutter using positions over (c: M::Counter) clock "model-steps" on origin {
            capture start: Integer = c.value;
            eventually[2,2] holds(q(c.value) = 0 and c.value = 2 and start = 1)
        }
    "#;

    for (last_enabled, terminal) in [(1, true), (2, false)] {
        let declarations = format!(
            "{DECLARATIONS}\npre IncEnabled using v on M::Counter::inc \
             {{ self.value <= {last_enabled} }}",
        );
        with_counter_subject(
            &declarations,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            "profile positions = \"filament.temporal.event-position.false-extension/v1\";\n",
            false,
            |request, system, initial| {
                check_event_window_routes(
                    request,
                    system,
                    initial,
                    terminal,
                    &[
                        ("Before", PlanCertificateOutcome::Accepted),
                        ("After", PlanCertificateOutcome::Accepted),
                        (
                            "Stutter",
                            PlanCertificateOutcome::Rejected {
                                rule: PlanCertificateRule::GoalFree,
                                entry: 1,
                            },
                        ),
                    ],
                )
            },
        );
    }
}

#[test]
#[trace("FR-1012-AC-22")]
fn independent_compound_counted_routes_agree_on_required_undefined_letters() {
    let declarations = r#"
        type Lengths = Int[1,1];
        post Advance using v on M::Counter::inc { self.value = 2 }
        pre IncEnabled using v on M::Counter::inc { self.value = 1 }
        pre NoDouble using v on M::Counter::double { false }
        synthesis Reach using v grammar M::Counter domain Lengths satisfies { true };
        temporal Masked using positions over (c: M::Counter) clock "model-steps" on origin {
            always[0,0] (holds(c.value = 1) or holds(q(c.value - 1) >= 0))
        }
        temporal Outside using positions over (c: M::Counter) clock "model-steps" on origin {
            always[0,0] (holds(c.value = 1) and holds(q(c.value - 2) >= 0))
        }
        temporal Refuted using positions over (c: M::Counter) clock "model-steps" on origin {
            always[0,1] (holds(q(c.value - 2) > 0) and holds(true))
        }
        temporal Inactive using positions over (c: M::Counter) clock "model-steps"
            on each (q0: M::Counter) when (q0.value < 0) {
            capture e: Integer = q(q0.value - 1);
            always[0,0] (holds(q(c.value - 1) >= 0) or holds(e >= 0))
        }
    "#;
    with_counter_subject(
        declarations,
        Default::default(),
        "profile positions = \"filament.temporal.event-position.false-extension/v1\";\n",
        false,
        |request, system, initial| {
            check_event_window_routes(
                request,
                system,
                initial,
                true,
                &[
                    ("Masked", PlanCertificateOutcome::Accepted),
                    (
                        "Outside",
                        PlanCertificateOutcome::Rejected {
                            rule: PlanCertificateRule::GoalFree,
                            entry: 1,
                        },
                    ),
                    (
                        "Refuted",
                        PlanCertificateOutcome::Rejected {
                            rule: PlanCertificateRule::Initial,
                            entry: 0,
                        },
                    ),
                    ("Inactive", PlanCertificateOutcome::Accepted),
                ],
            )
        },
    );
}

fn check_event_window_routes(
    request: &ModelSimulationRequest<'_>,
    system: &ModelSystem<'_>,
    initial: ModelSimState,
    terminal: bool,
    cases: &[(&str, PlanCertificateOutcome)],
) {
    use std::sync::Arc;

    use filament_contract_model::ClockConfiguration;
    use filament_exact::{Origin, Role};
    use filament_semantic_value::identity_limits::IdentityLimits;
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_eval::simulation::model::{PackageModelInput, ReferenceExecution};
    use fsl_foundation::intake_limits::IntakeLimits;
    use fsl_package::{emit, temporal_clock_selection, EmitRequest};
    use fsl_package_base::{EmitLimits, V2ReadLimits};
    use fsl_package_read::equality_file::ReadEqualityRows;
    use fsl_package_read::internal::package_admission::{
        admit_checked_package_with_evidence_bounded, checked_package_evidence,
    };
    use fsl_package_read::source_read::{equality_witness, identity_rows};
    use fsl_package_read::{BarePackage, BareSupply, ReadIdentityRows};

    let source = request
        .source_package()
        .expect("the kernel-checked source unit");
    let graph = source.checker_record();
    let synthesis = graph
        .syntheses()
        .iter()
        .find(|item| item.name() == "Reach")
        .expect("the checked Reach declaration");
    let policy_nodes = source.checked().temporal_clauses();
    let clocks: Vec<_> = graph
        .temporal_clause_facts()
        .iter()
        .map(|facts| {
            temporal_clock_selection(
                graph.source().clone(),
                facts.span(),
                ClockConfiguration::EventPosition {
                    sequence_authority: "model-steps".into(),
                },
            )
        })
        .collect();
    let emission = emit(
        source,
        &EmitRequest {
            temporal_selections: Some(&clocks),
            ..EmitRequest::new(EmitLimits::fixture())
        },
    )
    .expect("the actual kernel-checked source, modulo function and policies emit");

    let limits = V2ReadLimits::fixture();
    let cancel = Cancel::new();
    let bounds = route_bounds(test_limits(), &cancel);
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let storage = ctx.builder().clone();
    let evidence = checked_package_evidence(request.packages, &BTreeMap::new())
        .expect("the original model evidence");
    let document = admit_checked_package_with_evidence_bounded(
        emission.package().bytes(),
        &evidence,
        limits,
        &bounds,
        &storage,
    )
    .expect("the strict package reader admits the emitted bytes");
    let identity_bytes = identity_rows(&emission, &document, &bounds, &storage)
        .expect("the original identity rows")
        .to_bytes(&document, &bounds, &storage)
        .unwrap();
    let equality_bytes = equality_witness(&emission, &document, &bounds, &storage)
        .expect("the original equality rows")
        .to_bytes(&document, &bounds, &storage)
        .unwrap();
    let identities = ReadIdentityRows::read(&identity_bytes, &document, &bounds, &storage)
        .expect("the strict package reader admits the identity file");
    let equality = ReadEqualityRows::read(&equality_bytes, &document, &bounds, &storage)
        .expect("the strict package reader admits the equality file");
    let bare = BarePackage::new(&document)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &bounds,
            &storage,
        )
        .expect("the package admits its emitted witnesses");

    let package_owner = PackageModelInput::of_bounded(
        &bare,
        request.packages,
        request.limits.normalization,
        &bounds,
        &storage,
    )
    .expect("the source-free package model input admits")
    .with_reference_budget(
        Arc::new(ReferenceExecution::new(&bounds, &storage)),
        IdentityLimits::default(),
    );
    let package_request = ModelSimulationRequest {
        input: package_owner.input(),
        ..request.clone()
    };
    let source_subject = checked_subject(request, Vec::new()).expect("the source subject");
    let package_subject =
        checked_subject(&package_request, Vec::new()).expect("the package subject");
    let package_synthesis = &document
        .claim_names()
        .unwrap()
        .iter()
        .find(|row| row.name.as_ref() == "Reach")
        .expect("the emitted Reach row")
        .declaration;

    let certificate = |ctx: &mut fsl_eval::context::EvalContext<'_>| {
        let mut certificate = two_entry_transport(system, initial.clone());
        certificate.config.min_length = 1;
        assert_eq!(
            certificate.entries.len(),
            2,
            "the real first inc has one native post"
        );
        let last = &certificate.entries[1].state;
        assert_eq!(
            system.actions(last, ctx).unwrap().unwrap().is_empty(),
            terminal,
            "the last state is terminal only in the first case",
        );
        let mut prefix = Vec::new();
        let mut traces = Vec::new();
        let mut trace_ids = Vec::new();
        for entry in &mut certificate.entries {
            prefix.push(entry.state.clone());
            let monitor = fsl_eval::automaton::retain_policy_trace(
                system,
                0,
                prefix.clone(),
                Vec::new(),
                &mut traces,
                &mut trace_ids,
                ctx,
            )
            .expect("retain the native prefix state keys used by the monitor transport");
            entry.monitors = vec![monitor.clone()];
            entry.key.monitors = vec![monitor];
        }
        certificate
    };

    for &(name, ref expected) in cases {
        let policy = policy_nodes
            .iter()
            .find(|node| node.clause().name() == name)
            .unwrap();
        let source_policies = [policy];
        let source_selection = PlanCertificateSelection::Source(SourcePlanSelection::new(
            source,
            synthesis,
            &source_policies,
        ));
        let row = document
            .temporal_clause_names()
            .unwrap()
            .iter()
            .find(|row| row.name.as_ref() == name)
            .expect("the emitted policy row");
        let key = package_owner
            .prepare_node_key(&bare, &row.declaration, &bounds, &storage)
            .expect("the exact emitted policy declaration");
        let role = Role::construct("claim".to_owned(), &bounds, &storage)
            .expect("the claim role admits");
        let origin = Origin::construct(role, row.occurrence, &bounds, &storage)
            .expect("the original claim occurrence admits");
        let occurrence = OccurrenceKey::new(key, origin);
        let package_policies = [(&row.declaration, occurrence)];
        let package_selection = PlanCertificateSelection::Package {
            package: &bare,
            declaration: package_synthesis,
            policies: &package_policies,
        };
        for (route, subject, selection) in [
            ("source", &source_subject, &source_selection),
            ("package", &package_subject, &package_selection),
        ] {
            let checked = check_plan_certificate(
                PlanCertificateCheckRequest {
                    subject,
                    selection,
                    transport: certificate(&mut ctx),
                    budget: Budget::from_settings(&IntakeLimits::default(), &cancel),
                    plan_value: None,
                },
                &mut ctx,
            )
            .unwrap_or_else(|stop| panic!("{route} {name}, terminal={terminal}: {stop:?}"));
            assert_eq!(&checked, expected, "{route} {name}, terminal={terminal}");
        }
    }
}

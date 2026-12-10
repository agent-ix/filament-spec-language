// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual native unavailable reads, finalized after a later caller cancel.

use filament_exact::Cancel;
use fsl_foundation::budget::DiagnosticBudget;
use ix_trace_rs::trace;

use super::*;
use crate::simulation::protocol::history::point_preparation::prepare_source_points;
use crate::simulation::protocol::history::source_tests::{with_fixture, LIMITS, SESSION};

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn actual_native_unavailable_slot_resolves_without_post_stop_work_or_key_search() {
    with_fixture(|source, _, _| {
        for binding in [Binding::Rejected, Binding::Unvisited] {
            let owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
            let mut producers = Producers::new(&owner);
            let protocol = source
                .checked()
                .protocol("Frames")
                .expect("actual source protocol");
            let body = &protocol.obligations().captures()[2].initializer();
            let keys = source
                .checked()
                .protocol_node_keys("Frames")
                .expect("actual native keys");
            let expression = keys
                .expressions()
                .iter()
                .find(|expression| expression.location() == body.root().location())
                .expect("original body binder inputs");
            let flag = expression
                .binders()
                .iter()
                .find(|binder| binder.level() == 2)
                .expect("native flag local slot");
            let points =
                prepare_source_points(source.checked(), &[body], &owner, &mut producers, SESSION)
                    .unwrap_or_else(|_| panic!("real source point preparation"));
            producers
                .retain_node(&flag.node())
                .expect("actual binder input");
            let observation = ObjectEnvironment::default();
            // This is a native runner component control. Fixture frame buffers
            // are ready before the measured read; full Source frame costs are
            // separately covered by the actual Source invocation controls.
            let frame = ProtocolFrame {
                frame: vec![None, None, None],
                reference_origins: vec![ReferenceOrigins::default(); 3],
                unavailable: BTreeMap::from([(2, (flag.node().clone(), unavailable_marker()))]),
                binder_slots: BTreeMap::from([(2, flag.node().clone())]),
            };
            let original = producers
                .with_copy_inputs(|budget| {
                    source.evaluate_protocol_slot_with_points_diagnostic(
                        body,
                        frame,
                        &observation,
                        (
                            SESSION,
                            filament_semantic_value::identity_limits::IdentityLimits::default(),
                        ),
                        &owner,
                        (&points, budget),
                    )
                })
                .expect("same original request inputs")
                .expect("actual native local read");
            assert!(matches!(
                &original,
                DiagnosticEvaluation::Unavailable {
                    slot: 2,
                    location: Some(_),
                    ..
                }
            ));
            let selected = points.selected_index();
            let prefix = owner.usage();
            owner.cancel(filament_exact::CancelCause::Requested);
            let resolved =
                resolve_availability(original, &[Binding::Unvisited, Binding::Unvisited, binding])
                    .expect("actual native slot already identifies its supplying producer");
            assert_eq!(owner.usage(), prefix);
            assert_eq!(points.selected_index(), selected);
            let expected = match binding {
                Binding::Rejected => {
                    DiagnosticContextUnavailable::RequiredProducerContextUnavailable
                }
                Binding::Unvisited => DiagnosticContextUnavailable::DependencyUnvisited,
                Binding::Produced(_) => unreachable!("closed fixture inputs"),
            };
            assert!(matches!(resolved, DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::ContextUnavailable(actual), location: Some(_), ..
            } if actual == expected));
        }
    });
}

#[trace("FR-226-AC-13", "FR-226-AC-16", "FR-390-AC-64")]
#[test]
fn source_and_strict_bare_function_local_does_not_read_a_shadowed_unavailable_root_slot() {
    use crate::simulation::protocol::history::source_tests::with_source;
    use crate::value::{
        CheckedPackageEvaluation, ProtocolSlot, ProtocolSlotEvaluation, ProtocolSupply,
        SuppliedValue,
    };
    use fsl_package::{BarePackage, BareSupply, V2ReadLimits};

    let models = fsl_model_intake::package_input([include_bytes!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../examples/config-version/model.semantic-ir.json"
    ))
    .as_slice()])
    .expect("actual model fixture");
    with_source(
        r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile p = "filament.protocol.finite-global/v1";
model M = "example/config-version";
function echoBoolean using v(item: Boolean): Boolean pure { item }
protocol Lazy using p over (input: Boolean) on origin {
  capture safe: Boolean = echoBoolean(true) or input;
  capture required: Boolean = echoBoolean(false) or input;
  role Observer on M::ConfigVersion;
  run sequence Main { check Ready using v { true }; }
  finish End as (finished: Boolean) { true };
}
"#,
        &models,
        |source, _| {
            let read = fsl_package::read_evaluation_package(
                source,
                fsl_semantics::library::LibraryName::new("history-source-frame").expect("library"),
                &models,
                V2ReadLimits::fixture(),
                fsl_package::EmitLimits::fixture(),
            )
            .expect("actual checked emission strictly reads");
            let identities = read
                .emission()
                .identity_rows(
                    read.admitted(),
                    &mut V2ReadLimits::fixture().native_join_budget(),
                )
                .expect("native identities");
            let equality = read
                .emission()
                .equality_witness(
                    read.admitted(),
                    &mut V2ReadLimits::fixture().native_join_budget(),
                )
                .expect("native equality witness");
            let bare = BarePackage::new(read.admitted())
                .with_supply(
                    BareSupply {
                        identities: &identities,
                        equality: Some(&equality),
                    },
                    &mut V2ReadLimits::fixture().native_join_budget(),
                )
                .expect("actual strict Bare supply");
            let keys = source
                .checked()
                .protocol_node_keys("Lazy")
                .expect("original native keys");
            let input = &keys
                .binders()
                .iter()
                .find(|binder| binder.name() == "input")
                .expect("original input source")
                .node();
            let protocol = source.checked().protocol("Lazy").expect("actual protocol");
            for (index, expected_read) in [(0, false), (1, true)] {
                let slot = ProtocolSlot {
                    node: keys.clause().cloned().expect("actual protocol owner"),
                    member: "captures".to_owned(),
                    index: Some(index),
                };
                let supply = ProtocolSupply {
                    binders: vec![(
                        (*input).clone(),
                        SuppliedValue::Unavailable(unavailable_marker()).into(),
                    )],
                    observation: None,
                };
                for evaluated in [
                    CheckedPackageEvaluation::evaluate_protocol_slot(
                        source,
                        &slot,
                        &supply,
                        &mut filament_exact::Meter::new(LIMITS),
                    ),
                    CheckedPackageEvaluation::evaluate_protocol_slot(
                        &bare,
                        &slot,
                        &supply,
                        &mut filament_exact::Meter::new(LIMITS),
                    ),
                ] {
                    let evaluated = evaluated.expect("real native ordinary frame");
                    if expected_read {
                        let ProtocolSlotEvaluation::Unavailable {
                            binder, charges, ..
                        } = evaluated
                        else {
                            panic!("the second branch genuinely reads original input");
                        };
                        assert_eq!(&binder, *input);
                        assert!(charges.binder(input).is_some());
                    } else {
                        let ProtocolSlotEvaluation::Evaluated(evaluation, charges) = evaluated
                        else {
                            panic!("helper local0 must not read unavailable caller root0");
                        };
                        assert!(matches!(
                            evaluation.outcome,
                            filament_eval::FamilyOutcome::Evaluated(
                                filament_exact::Outcome::Completed(filament_exact::Value::Boolean(
                                    true
                                ))
                            )
                        ));
                        assert!(
                            charges.binder(input).is_none(),
                            "unread root stays absent from native binder charges"
                        );
                    }
                }
                // The actual diagnostic Source adapter uses that SAME Machine.
                let owner = DiagnosticBudget::new(100_000_000, LIMITS, &Cancel::new());
                let mut producers = Producers::new(&owner);
                let body = &protocol.obligations().captures()[index].initializer();
                let points = prepare_source_points(
                    source.checked(),
                    &[body],
                    &owner,
                    &mut producers,
                    SESSION,
                )
                .unwrap_or_else(|_| panic!("same original point preparation"));
                let observation = ObjectEnvironment::default();
                let native = Source {
                    evaluator: source,
                    keys,
                    observation: &observation,
                    session: SESSION,
                    identity: filament_semantic_value::identity_limits::IdentityLimits::default(),
                    owner: &owner,
                };
                let actual = native
                    .evaluate_with_points(body, &[Binding::Unvisited], &mut producers, &points)
                    .expect("actual diagnostic native invocation");
                if expected_read {
                    assert!(matches!(
                        actual,
                        DiagnosticEvaluation::Stopped {
                            cause: DiagnosticStop::ContextUnavailable(
                                DiagnosticContextUnavailable::DependencyUnvisited
                            ),
                            location: Some(_),
                            ..
                        }
                    ));
                } else {
                    assert!(matches!(
                        actual,
                        DiagnosticEvaluation::Completed {
                            value: filament_exact::Value::Boolean(true),
                            ..
                        }
                    ));
                }
            }
        },
    );
}

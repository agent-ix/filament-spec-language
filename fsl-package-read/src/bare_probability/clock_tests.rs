// SPDX-License-Identifier: AGPL-3.0-or-later
//! Representation decoding is independent of the public package policy.

use super::*;
use crate::{BareSupply, ReadEqualityRows, ReadIdentityRows};
use filament_checked::model::probabilistic::{Bound, ProbForm};
use filament_contract_model::{NativeJoinBudget, NativeJoinLocus, NativeJoinLocusSource};
use filament_exact::Cancel;
use fsl_package_base::{wire_id::WireGraph, V2ReadLimits};
use ix_trace_rs::trace;
use std::sync::{
    atomic::{AtomicBool, AtomicUsize, Ordering},
    Arc, OnceLock,
};

struct Fixture {
    package: &'static [u8],
    identities: &'static [u8],
    equality: &'static [u8],
    domains: &'static [&'static [u8]],
}

const PLACES: Fixture = Fixture {
    package: include_bytes!("fixtures/places/package.json"),
    identities: include_bytes!("fixtures/places/identities.json"),
    equality: include_bytes!("fixtures/places/equality.json"),
    domains: &[include_bytes!("fixtures/places/domain-0.json")],
};

const FOREIGN: Fixture = Fixture {
    package: include_bytes!("fixtures/foreign/package.json"),
    identities: include_bytes!("fixtures/foreign/identities.json"),
    equality: include_bytes!("fixtures/foreign/equality.json"),
    domains: &[
        include_bytes!("fixtures/foreign/domain-0.json"),
        include_bytes!("fixtures/foreign/domain-1.json"),
    ],
};

fn with_fixture<R>(
    fixture: &Fixture,
    original: &mut NativeJoinBudget,
    cancel: &Cancel,
    check: impl FnOnce(&BarePackage<'_>, &TimedReadContext<'_, '_>) -> R,
) -> R {
    let packages = fsl_model_intake::package_input(fixture.domains.iter().copied()).unwrap();
    let admitted = crate::package_admission::admit_checked_package(
        fixture.package,
        &packages,
        V2ReadLimits::fixture(),
    )
    .unwrap();
    let identities = ReadIdentityRows::read(fixture.identities, &admitted, original).unwrap();
    let equality = ReadEqualityRows::read(fixture.equality, &admitted).unwrap();
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            original,
        )
        .unwrap();
    let mut preparation = crate::input_preparation::InputPreparation::new(
        Some(original),
        cancel,
        NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "timed-model-input",
        },
    );
    let keys = WireGraph::try_of_admitted_package_native(&admitted, &mut preparation).unwrap();
    let timed = TimedModelNodes::from_admitted_funded(&admitted, &mut preparation).unwrap();
    let context = TimedReadContext {
        roots: &timed,
        keys: &keys,
        preparation: std::cell::RefCell::new(&mut preparation),
    };
    check(&bare, &context)
}

fn occurrence(
    bare: &BarePackage<'_>,
    context: &TimedReadContext<'_, '_>,
    name: &str,
) -> OccurrenceKey {
    let selected = crate::AnalysisView::claim_name(bare, name).unwrap();
    OccurrenceKey::new(
        context.key(&selected.declaration).unwrap(),
        filament_exact::Origin::new(
            filament_exact::Role::new("claim"),
            selected.occurrence.ordinal,
        ),
    )
}

// Exercise only the existing representation decoder. Product calls always
// enter probability_claim_form and its policy gate.
fn decode(
    bare: &BarePackage<'_>,
    claim: &OccurrenceKey,
    context: &TimedReadContext<'_, '_>,
) -> Result<PackageProbabilityClaimForm, ProbabilityReadFailure> {
    context.work(1)?;
    let (_, read, row) = bare.probability_claim_read_in(claim, Some(context))?;
    let projected = bare
        .additional_probability_form(claim, read, row, context)?
        .expect("the fixture's additional representation");
    bare.complete_probability_form(claim, read, row, projected, context)
}

fn number(value: u64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

#[trace("FR-254-AC-16", "FR-940-AC-67")]
#[test]
fn predicate_policy_requires_the_graph_of_the_held_package() {
    use crate::input_preparation::{InputPreparation, InputPreparationStop};
    use filament_contract_model::{
        CheckedOperandEntry, CheckedTraversalBudgetError, NativeJoinChargeKind, ScalarTypeForm,
    };

    let mut original = V2ReadLimits::fixture().native_join_budget();
    let cancel = Cancel::new();
    with_fixture(&PLACES, &mut original, &cancel, |bare, context| {
        let claim = occurrence(bare, context, "Alpha");
        let held = bare.package();
        let graph = held.resolved_graph();
        let [claim_row, clock_row, scalar_row] = [2, 14, 20];
        assert_eq!(
            held.node_kinds()[clock_row],
            CheckedNodeKind::Expression(ExpressionForm::ClockPredicate)
        );
        assert_eq!(
            held.node_kinds()[scalar_row],
            CheckedNodeKind::ScalarType(ScalarTypeForm::Rational)
        );
        let mut ids: Vec<CheckedNodeId> =
            serde_json::from_slice::<serde_json::Value>(PLACES.package).unwrap()["semantic_graph"]
                ["nodes"]
                .as_array()
                .unwrap()
                .iter()
                .map(|row| serde_json::from_value(row["node_id"].clone()).unwrap())
                .collect();
        let mut rows = graph.operand_rows.clone();
        ids.swap(clock_row, scalar_row);
        rows.swap(clock_row, scalar_row);
        assert_eq!(rows[claim_row][8], CheckedOperandEntry::Node(14));
        rows[claim_row][8] = CheckedOperandEntry::Node(20);

        let mut preparation = context.preparation.borrow_mut();
        let crossed =
            WireGraph::try_with_operand_rows_native(&ids, &rows, &mut **preparation).unwrap();
        assert_eq!(&crossed.keys()[claim_row], claim.node());
        assert_eq!(
            crossed.keys()[scalar_row],
            context.keys.keys()[clock_row],
            "the same clock key is offered at the held scalar row"
        );

        // Even matching keys cannot transfer the capability of an independent read.
        let packages = fsl_model_intake::package_input(PLACES.domains.iter().copied()).unwrap();
        let separately_admitted = crate::package_admission::admit_checked_package(
            PLACES.package,
            &packages,
            V2ReadLimits::fixture(),
        )
        .unwrap();
        let unrelated =
            WireGraph::try_of_admitted_package_native(&separately_admitted, &mut **preparation)
                .unwrap();
        assert_eq!(unrelated.keys(), context.keys.keys());
        for keys in [&crossed, &unrelated] {
            for error in [
                bare.probability_claim_policy(&claim, context.roots, keys, &mut **preparation)
                    .unwrap_err(),
                bare.probability_claim_form(&claim, context.roots, keys, &mut **preparation)
                    .unwrap_err(),
            ] {
                let ProbabilityReadFailure::Form(BareClauseRefusal::Selection(
                    BareSelectionFailure::Slot(SlotSelectionFailure::MalformedNode(node)),
                )) = error
                else {
                    panic!("graph provenance must fail selection: {error:?}");
                };
                assert_eq!(&node, claim.node());
            }
        }
        let Err(ProbabilityReadFailure::Policy(policy)) =
            bare.probability_claim_policy(&claim, context.roots, context.keys, &mut **preparation)
        else {
            panic!("the genuine graph reaches clock policy");
        };
        assert_eq!(policy.construct, TimedConstruct::ClockReadingPredicate);
        assert_eq!(policy.fact, "probabilistic-clock-predicate");
        assert_eq!(context.keys.key(&policy.node).unwrap(), *claim.node());

        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::Package,
            form: "timed-model-input",
        };
        let mut ledger = NativeJoinBudget::new(1, u64::MAX);
        let mut limited = InputPreparation::new(Some(&mut ledger), &cancel, locus);
        limited.work(1).unwrap();
        for keys in [&crossed, context.keys] {
            let Err(ProbabilityReadFailure::Preparation(failure)) =
                bare.probability_claim_policy(&claim, context.roots, keys, &mut limited)
            else {
                panic!("the first native denial precedes provenance and policy");
            };
            assert_eq!(failure.stop(), limited.first_stop());
        }
        let Some(InputPreparationStop::Native(CheckedTraversalBudgetError::Exhausted {
            denied,
            paid,
            bound,
            locus: original_locus,
        })) = limited.first_stop()
        else {
            panic!("the original work ledger must stop");
        };
        assert_eq!(bound, 1);
        assert_eq!(denied.kind, NativeJoinChargeKind::Work);
        assert_eq!(denied.amount, 1);
        assert_eq!(original_locus, locus);
        assert_eq!(paid.work, 1);
        assert_eq!(paid.storage, 0);
        assert_eq!(ledger.consumed(), paid);
        assert_eq!(ledger.first_unpaid(), Some(denied));
        assert_eq!(ledger.first_unpaid_locus(), Some(locus));
    });
}

#[trace("FR-940-AC-67")]
#[test]
fn predicate_policy_preserves_mid_key_and_between_position_cancellation() {
    for between in [false, true] {
        let polls = Arc::new(AtomicUsize::new(0));
        let trip = Arc::new(AtomicUsize::new(usize::MAX));
        let armed = Arc::new(AtomicBool::new(false));
        let retained = Arc::new(OnceLock::<Cancel>::new());
        let weak = Arc::downgrade(&retained);
        let seen = Arc::clone(&polls);
        let threshold = Arc::clone(&trip);
        let active = Arc::clone(&armed);
        let cancel = Cancel::observing(move || {
            if active.load(Ordering::SeqCst)
                && seen.fetch_add(1, Ordering::SeqCst) + 1 == threshold.load(Ordering::SeqCst)
            {
                weak.upgrade()
                    .unwrap()
                    .get()
                    .unwrap()
                    .cancel(filament_exact::CancelCause::Deadline);
            }
        });
        retained.set(cancel.clone()).unwrap();
        let mut original = NativeJoinBudget::new(u64::MAX, u64::MAX);
        let stopped = with_fixture(&PLACES, &mut original, &cancel, |bare, context| {
            let occurrence = occurrence(bare, context, "Alpha");
            let (_, read, _) = bare
                .probability_claim_read_in(&occurrence, Some(context))
                .unwrap();
            let ProbabilisticClaimForm::ExpectedElapsed { until, .. } = &read.form else {
                panic!("the real emitted timed claim")
            };
            let form = decode(bare, &occurrence, context).unwrap();
            let (claim, _) = fsl_semantics::check::package_claim(form);
            let ProbForm::MeanTime { until: decoded, .. } = claim.form() else {
                panic!("the real decoded timed claim")
            };
            let data = decoded.clock_parts().unwrap()[0]
                .data()
                .unwrap()
                .package_node()
                .unwrap();
            let plain = &context.node(bare, data).unwrap().unwrap().node_id;
            armed.store(true, Ordering::SeqCst);
            assert!(!bare
                .reads_a_clock_predicate(&occurrence, [plain], context)
                .unwrap());
            let first_position_polls = polls.swap(0, Ordering::SeqCst);
            assert!(first_position_polls > 17);
            let boundary = if between {
                first_position_polls.checked_add(1).unwrap()
            } else {
                17
            };
            trip.store(boundary, Ordering::SeqCst);
            let mut first = None;
            for _ in 0..2 {
                let error = bare
                    .reads_a_clock_predicate(&occurrence, [plain, until], context)
                    .unwrap_err();
                let ProbabilityReadFailure::Preparation(original) = error else {
                    panic!("the original cancellation, not policy")
                };
                let stop = original.stop().unwrap();
                assert!(matches!(
                    stop,
                    crate::input_preparation::InputPreparationStop::Native(
                        filament_contract_model::CheckedTraversalBudgetError::Cancelled {
                            cause: filament_exact::CancelCause::Deadline,
                            ..
                        }
                    )
                ));
                assert_eq!(*first.get_or_insert(stop), stop);
                assert_eq!(polls.load(Ordering::SeqCst), boundary);
            }
            first.unwrap()
        });
        let crate::input_preparation::InputPreparationStop::Native(
            filament_contract_model::CheckedTraversalBudgetError::Cancelled { paid, .. },
        ) = stopped
        else {
            panic!("the original native stop")
        };
        assert_eq!(original.consumed(), paid);
        assert_eq!(original.first_unpaid(), None);
    }
}

#[trace("FR-254-AC-14", "FR-230-AC-32")]
#[test]
fn clock_parts_preserve_the_original_place_order_and_package_predicates() {
    let mut original = V2ReadLimits::fixture().native_join_budget();
    with_fixture(&PLACES, &mut original, &Cancel::new(), |bare, context| {
        let [root] = context.roots else {
            panic!("one timed owner")
        };
        assert_eq!(root.clock_places.len(), 2);
        let mut actual_clocks = Vec::new();
        for (name, field) in [("Zebra", "zebra"), ("Alpha", "alpha")] {
            let occurrence = occurrence(bare, context, name);
            let form = decode(bare, &occurrence, context).unwrap();
            assert!(form.over_node.is_some());
            assert_eq!(
                form.time_unit,
                Some(context.key(&root.source.unit).unwrap())
            );
            let (claim, _) = fsl_semantics::check::package_claim(form);
            let ProbForm::MeanTime { bound, until } = claim.form() else {
                panic!("a timed mean")
            };
            assert_eq!(bound, &Bound::AtMost(number(5)));
            let [part] = until.clock_parts().expect("a package clock predicate") else {
                panic!("one convex part")
            };
            let data = part.data().expect("the actual data predicate");
            assert!(data.body().is_none());
            assert_eq!(data.package_claim(), Some(&occurrence));
            assert!(data.package_node().is_some());
            let [constraint] = part.clocks() else {
                panic!("one actual clock constraint")
            };
            let index = root.clock_places.iter().position(|place| {
                matches!(place.path.as_slice(), [crate::ClockPathStep::Field(name)] if name == field)
            }).expect("the original declared field");
            assert_eq!(
                constraint.clock(),
                filament_checked::model::timed::ClockId::from_index(index)
            );
            assert_eq!(
                constraint.op(),
                filament_checked::model::task::ClockOp::GreaterOrEqual
            );
            assert_eq!(constraint.bound(), &number(3));
            assert!(constraint.via().is_empty());
            assert!(constraint.slots().is_empty());
            assert_eq!(constraint.parameter(), None);
            assert!(constraint.binding().is_none());
            actual_clocks.push(constraint.clock());
        }
        assert_ne!(actual_clocks[0], actual_clocks[1]);
        assert!(actual_clocks.contains(&filament_checked::model::timed::ClockId::from_index(1)));
    });
}

fn model_root<'a>(
    bare: &BarePackage<'_>,
    context: &'a TimedReadContext<'_, '_>,
    identity: &str,
) -> &'a TimedModelNodes {
    let mut matching = context.roots.iter().filter(|root| {
        bare.package().resolved_graph().nodes.iter().any(|node| {
            context.keys.key(&node.node_id).unwrap() == context.keys.key(&root.model).unwrap()
                && matches!(&node.owner, Some(filament_contract_model::CheckedNodeOwner::Model { identity: owner, .. }) if owner.as_ref() == identity)
        })
    });
    let root = matching.next().expect("the declared model owner");
    assert!(matching.next().is_none());
    root
}

#[trace("FR-254-AC-14", "FR-230-AC-32")]
#[test]
fn the_decoder_rejects_a_foreign_place_model_without_losing_real_parts() {
    let mut original = V2ReadLimits::fixture().native_join_budget();
    with_fixture(&FOREIGN, &mut original, &Cancel::new(), |bare, context| {
        let left = model_root(bare, context, "example/config-version");
        let right = model_root(bare, context, "example/other-config");
        for name in ["LeftClock", "RightClock"] {
            let occurrence = occurrence(bare, context, name);
            let form = decode(bare, &occurrence, context).unwrap();
            let (claim, _) = fsl_semantics::check::package_claim(form);
            let ProbForm::MeanTime { until, .. } = claim.form() else {
                panic!("an elapsed target")
            };
            let [part] = until.clock_parts().unwrap() else {
                panic!("one convex part")
            };
            assert_eq!(part.clocks().len(), 1);
            assert_eq!(part.clocks()[0].bound(), &number(3));
            assert_eq!(part.data().unwrap().package_claim(), Some(&occurrence));
        }
        let mut crossed = context.roots.to_vec();
        let selected = crossed
            .iter_mut()
            .find(|root| root.model == left.model)
            .unwrap();
        for place in &mut selected.clock_places {
            place.model = right.model.clone();
        }
        let claim = occurrence(bare, context, "LeftClock");
        let mut loan = context.preparation.borrow_mut();
        let crossed_context = TimedReadContext {
            roots: &crossed,
            keys: context.keys,
            preparation: std::cell::RefCell::new(&mut **loan),
        };
        let ProbabilityReadFailure::Form(BareClauseRefusal::Pending { fact, .. }) =
            decode(bare, &claim, &crossed_context).unwrap_err()
        else {
            panic!("the decoder retains the exact foreign-owner refusal")
        };
        assert_eq!(fact, "probabilistic-clock-predicate");
    });
}

#[trace("FR-254-AC-14")]
#[test]
fn the_decoder_requires_its_joined_witness_while_policy_needs_no_witness() {
    let mut original = V2ReadLimits::fixture().native_join_budget();
    with_fixture(&PLACES, &mut original, &Cancel::new(), |bare, context| {
        let claim = occurrence(bare, context, "Alpha");
        assert_eq!(decode(bare, &claim, context).unwrap().occurrence, claim);
        let without = BarePackage::new(bare.package());
        assert!(matches!(
            decode(&without, &claim, context),
            Err(ProbabilityReadFailure::Form(BareClauseRefusal::Selection(
                BareSelectionFailure::Identity(crate::IdentityWitnessRefusal::Missing)
            )))
        ));
        let mut preparation = context.preparation.borrow_mut();
        let ProbabilityReadFailure::Policy(policy) = without
            .probability_claim_form(&claim, context.roots, context.keys, &mut **preparation)
            .unwrap_err()
        else {
            panic!("public policy precedes the unrelated missing witness")
        };
        assert_eq!(policy.construct, TimedConstruct::ClockReadingPredicate);
        assert_eq!(policy.fact, "probabilistic-clock-predicate");
        assert_eq!(context.keys.key(&policy.node).unwrap(), *claim.node());
    });
}

#[trace("FR-254-AC-16", "FR-1012-AC-24")]
#[test]
fn ordinary_projection_refuses_a_physical_clock_predicate_at_its_original_node() {
    let mut original = V2ReadLimits::fixture().native_join_budget();
    let cancel = Cancel::new();
    with_fixture(&PLACES, &mut original, &cancel, |bare, context| {
        let claim = occurrence(bare, context, "Alpha");
        let source = &bare.package().resolved_graph().nodes[14].node_id;
        assert_eq!(
            bare.package().node_kinds()[14],
            CheckedNodeKind::Expression(ExpressionForm::ClockPredicate),
        );
        let predicate = context.key(source).unwrap();
        let Err(rejected) = bare.project_probability_predicate_node(&claim, &predicate) else {
            panic!("ordinary projection must refuse the original physical clock predicate");
        };
        let BareSelectionFailure::Unsupported(view) = rejected else {
            panic!("clock predicate requires a typed unsupported view: {rejected:?}");
        };
        assert_eq!(
            view.catalog(),
            ("unknown_required_feature", "unsupported-feature")
        );
        assert_eq!(view.locus().key(), Some(&predicate));
        assert_eq!(
            view.reason().name(),
            "missing-operation-projection:expression/clock_predicate"
        );
    });
}

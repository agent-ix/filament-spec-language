// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-358 (TC-907): a composite equality-parity claim settles `Diverged`,
//! `Agrees` or refused when falsified, and by rows V-1 to V-5 when verified.

use filament_exact::{Integer, LimitKind, ValueLimits};
use filament_semantic_value::bound::DomainKey;
use filament_semantic_value::declaration::EqualityOperator;
use fsl_foundation::bound::DomainKind;
use fsl_foundation::bound::{FiniteBound, FiniteBoundKind, ProofBound};
use ix_trace_rs::trace;

use super::*;
use crate::execute::composite_site::locate;
use crate::execute::parity_identity::parity_obligation;
use crate::execute::scalar_site::{equality_operator, in_body};
use crate::execute::ParityBoundRefusal;
use fsl_replay_base::identity::DeclaredDomain;
use fsl_replay_base::test_support::prelude::*;
use crate::scalar::{OperandIdentity, ScalarClaim};
use fsl_replay_base::witness::{WitnessField, WitnessSlot};
use crate::scalar::ScalarAgreementView;
use crate::composite::parity::{identity_tie, parity_preimage};
use crate::composite::{CompositeParityReport, CompositeParityResult, IncompleteStage, VerifiedShadowReport, VerifiedShadowResult};
use crate::scalar::{CompositeParityClaim, EmittedSourceDigest, EqualityOutcome, FalsifiedParity, NativeCause, NativeParityObservation, Refinement, VerifiedShadow};
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::supplied_stop::{SuppliedLimitKind, SuppliedLimits};

fn replay_composite_parity_with_input(
    wire: fsl_replay_certificate_check::request::decoder::ReplayRequestWire,
    claim: CompositeParityClaim,
    evidence: FalsifiedParity,
    limits: fsl_replay_base::bounds::ReplayLimits,
) -> CompositeParityReport {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let fixture = FixtureContext::new();
    crate::composite::replay_composite_parity(
        wire,
        &packages,
        claim,
        evidence,
        limits,
        fixture.bounds().cancel(),
    )
    .expect("composite parity test request settles")
}

fn settle_verified_shadow_with_input(
    wire: fsl_replay_certificate_check::request::decoder::ReplayRequestWire,
    claim: CompositeParityClaim,
    evidence: VerifiedShadow,
    limits: fsl_replay_base::bounds::ReplayLimits,
) -> VerifiedShadowReport {
    let packages = crate::replay_packages::package_input_for_wire(&wire);
    let fixture = FixtureContext::new();
    crate::composite::settle_verified_shadow(
        wire,
        &packages,
        claim,
        evidence,
        limits,
        fixture.bounds().cancel(),
    )
    .expect("verified shadow test request settles")
}

const UNIT: &str = "record Q { x: Int[0, 9]; s: Sequence<Int[0, 9]>[0, 3]; }\n\
     function f using v(a: Q, b: Q): Boolean pure { a = b }\n\
     function g using v(a: Q): Boolean pure { a != Q { x: 1, s: sequence[] } }\n\
     function n using v(a: Int[0, 9], b: Int[0, 9]): Boolean pure { a = b }\n\
     record List { head: Int[0, 9]; tail: List?; }\n\
     function h using v(a: List, b: List): Boolean pure { a = b }\n\
     enum Color { Red, Green, Blue }\n\
     function c using v(a: Color, b: Color): Boolean pure { a = b }\n\
     record R { x: Int[0, 9]; label: Text[0, 4; nfc]; }\n\
     function t using v(a: R, b: R): Boolean pure { a = b }\n\
     function d using v(a: Q, b: Q): Boolean pure { (a = b) and (a = b) }\n\
     function k using v(a: Integer): Boolean pure { a = 3 }\n\
     function m using v(a: Int[0, 9]): Boolean pure { a = 3 }\n";

struct Unit {
    source: String,
    compiled: Recompiled,
    composed: ComposedUnit,
}

fn unit() -> Unit {
    use fsl_replay_certificate_check::execute::compilation::recompile_request;
    use fsl_replay_spine::spine::{compile::{CompileRequest, CompileUnit}, DependencyInput};

    let source = format!("language \"ix:native\" edition \"1-draft\";\n{PROFILE}{UNIT}");
    let identity = SourceIdentity::new(AUTHORITY, IDENTITY);
    let limits = SpineLimits::default();
    let fixture = FixtureContext::new();
    let exec = fixture.exec();
    let (compiled, _) = recompile_request::<fsl_package::UseEmissionBudget>(CompileRequest::new(
        CompileUnit {
            source: identity.clone(),
            package_name: "fixture".to_owned(),
            path: IDENTITY,
            bytes: source.as_bytes(),
        },
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        Default::default(),
        Default::default(),
    ), &exec)
    .expect("the selected Text law checks and emits");
    let composed = crate::composition_fixture::compose(
        identity,
        IDENTITY,
        source.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        limits,
    )
    .expect("the unit composes");
    Unit {
        source,
        compiled,
        composed,
    }
}

fn int(value: i64) -> WitnessValue {
    WitnessValue::ExactInteger(fixture_integer_value(i128::from(value)))
}

fn present(name: &str, value: WitnessValue) -> WitnessField {
    WitnessField {
        name: name.to_owned(),
        slot: WitnessSlot::Present(value),
    }
}

fn range(lower: i64, upper: i64) -> FiniteBound {
    let fixture = FixtureContext::new();
    let bounds = fixture.bounds();
    let exec = fixture.exec();
    FiniteBound::integer_range(
        fixture_integer_value(i128::from(lower)),
        fixture_integer_value(i128::from(upper)),
        bounds,
        exec.storage().budget(),
    )
    .unwrap()
}

fn bound(node: NodeKey, path: &[u32], bound: FiniteBound) -> ProofBound {
    let kind = match bound.kind() {
        FiniteBoundKind::Cardinality => Some(DomainKind::Collection),
        FiniteBoundKind::IntegerRange => Some(DomainKind::Integer),
        FiniteBoundKind::Depth => Some(DomainKind::Recursive),
        FiniteBoundKind::Variants => None,
    };
    let domain = DomainKey::Node {
        node,
        path: path.to_vec(),
    };
    ProofBound::new(domain, kind, bound).unwrap()
}

fn outcome(equal: bool, pair_count: u64) -> EqualityOutcome {
    EqualityOutcome {
        equal,
        pair_count: Some(pair_count),
    }
}

impl Unit {
    fn parameter(&self, function: &str, index: usize) -> NodeKey {
        let package = self.compiled.checked.package();
        let callable = package
            .checked()
            .functions()
            .callable(function)
            .expect("declared");
        let keys = callable_parameter_keys(package, &callable).unwrap();
        keys[index].clone()
    }

    /// The claimed equality node in `function`'s body.
    fn node(&self, function: &str) -> NodeKey {
        let graph = self.compiled.checked.package().checker_record();
        let identity = graph
            .checked()
            .functions()
            .callable(function)
            .expect("declared")
            .identity();
        let semantic = graph.semantic_graph();
        let found = semantic
            .nodes()
            .find(|node| {
                equality_operator(node).is_some() && in_body(semantic, identity, node.key())
            })
            .expect("the function applies an equality");
        found.key().clone()
    }

    /// The `index`th occurrence (in the package's own order) of `function`'s
    /// equality node in the function's body.
    fn occurrence_n(&self, function: &str, index: usize) -> filament_exact::Origin {
        let graph = self.compiled.checked.package().checker_record();
        let identity = graph
            .checked()
            .functions()
            .callable(function)
            .expect("declared")
            .identity();
        let semantic = graph.semantic_graph();
        let key = semantic
            .nodes()
            .find(|node| {
                equality_operator(node).is_some() && in_body(semantic, identity, node.key())
            })
            .expect("the function applies an equality")
            .key();
        let fixture = FixtureContext::new();
        let bounds = fixture.bounds();
        let exec = fixture.exec();
        graph
            .occurrences(bounds, exec.storage().budget())
            .unwrap()
            .filter(|(node, _, location)| {
                *node == key
                    && matches!(&location.origin,
                        filament_semantic_value::location::ExpressionOwner::Body { function: name, .. }
                            if name == function)
            })
            .map(|(_, origin, _)| origin.clone())
            .nth(index)
            .expect("the occurrence exists")
    }

    fn record_id(&self, name: &str) -> NodeKey {
        let types = self.compiled.checked.package().checked().scope().types();
        let record = types
            .composites()
            .find(|declaration| declaration.name() == name)
            .expect("a declared record");
        record.key().clone()
    }

    /// `Q { x, s }`.
    fn q(&self, x: i64, s: &[i64]) -> WitnessValue {
        WitnessValue::Record {
            declaration: self.record_id("Q"),
            fields: vec![
                present("x", int(x)),
                present(
                    "s",
                    WitnessValue::Sequence(s.iter().map(|e| int(*e)).collect()),
                ),
            ],
        }
    }

    /// `B`: the covering harness bounds of `f`.
    fn covering(&self) -> Vec<ProofBound> {
        let mut bounds = Vec::new();
        for index in 0..2 {
            let parameter = self.parameter("f", index);
            bounds.push(bound(parameter.clone(), &[0], range(0, 9)));
            bounds.push(bound(parameter.clone(), &[1], FiniteBound::cardinality(3)));
            bounds.push(bound(parameter, &[1, 0], range(0, 9)));
        }
        bounds
    }

    fn claim(
        &self,
        function: &str,
        operator: EqualityOperator,
        harness_bounds: Vec<ProofBound>,
    ) -> CompositeParityClaim {
        self.claim_at(function, 0, operator, harness_bounds)
    }

    /// The claim at the `index`th occurrence of `function`'s equality node.
    fn claim_at(
        &self,
        function: &str,
        index: usize,
        operator: EqualityOperator,
        harness_bounds: Vec<ProofBound>,
    ) -> CompositeParityClaim {
        CompositeParityClaim {
            node: self.node(function),
            occurrence: self.occurrence_n(function, index),
            operator,
            obligation_kind: "bounded_shadow".to_owned(),
            harness_bounds,
            limits: fsl_replay_base::limits::default_value_limits(),
            emitted_source: Some(EmittedSourceDigest::from_sha256([0x53; 32])),
        }
    }

    /// The request of `function` whose `obligation_identity` is FR-358
    /// step 6's identity of `claim`, with the proving run's `domains`.
    fn wire(
        &self,
        function: &str,
        claim: &CompositeParityClaim,
        domains: Vec<DeclaredDomain>,
    ) -> ReplayRequestWire {
        let mut wire = request(
            self.source.as_bytes(),
            &self.composed,
            name(&[function]),
            ReplaySource::Input(vec![]),
        );
        wire.declared_domains = domains;
        let decoded = fsl_replay_certificate_check::request::decoder::decode(wire, ReplayLimits::default()).unwrap();
        let mut wire = fsl_replay_certificate_check::request::decoder::to_wire(
            &decoded,
            &fsl_replay_base::test_support::fixture_bounds(),
            &fsl_replay_base::test_support::fixture_storage(),
        )
            .expect("decoded request is admitted under fixture limits")
            .expect("the test route has an external replay target");
        let limits = request_limits(
            decoded.stage_limits(),
            decoded.value_limits(),
            ReplayLimits::default(),
        )
        .unwrap();
        let packages = crate::replay_packages::package_input_for_wire(&wire);
        let fixture = FixtureContext::new();
        let bounds = fixture.bounds();
        let exec = fixture.exec();
        let compiled = recompile::<fsl_package::UseEmissionBudget>(&decoded, &packages, &limits, &exec).unwrap();
        let mut ctx = fsl_replay_spine::route::route_ctx(bounds, filament_eval::StorageLimits::default());
        let site = locate(
            &compiled,
            crate::execute::function_target(&decoded, fsl_replay_base::target::ReplayEntry::Replay).unwrap(),
            &claim.node,
            &claim.occurrence,
            claim.operator,
            &mut ctx,
        )
        .expect("the claim names a node of the function");
        // A claim whose bounds are defective has no identity: the refusals
        // that name the defect come before the tie.
        wire.obligation_identity = parity_preimage(&compiled, &site, claim, &ctx)
            .ok()
            .and_then(|preimage| parity_obligation(&preimage).ok())
            .unwrap_or_else(|| fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(0), None, 0));
        wire
    }
}

fn falsified(left: WitnessValue, right: WitnessValue, shadow: EqualityOutcome) -> FalsifiedParity {
    FalsifiedParity {
        operands: [left, right],
        shadow,
        native: NativeParityObservation::Completed(shadow),
        refinement: Refinement::Exhausted,
    }
}

fn verified(success_checks: u32, refinement: Refinement) -> VerifiedShadow {
    VerifiedShadow {
        success_checks,
        refinement,
    }
}

fn not_refuted(value: &TerminalValue) {
    assert!(!matches!(value, TerminalValue::Refuted));
}

fn assert_failed(value: &TerminalValue) {
    assert!(matches!(value, TerminalValue::Failed));
    assert_eq!(value.category(), Category::InternalFailure);
}

fn assert_resource_exhausted(value: &TerminalValue) {
    assert!(matches!(
        value,
        TerminalValue::Incomplete(fsl_replay_base::result::terminal_data::IncompleteCause::ResourceExhausted)
    ));
    assert_eq!(value.category(), Category::Incomplete);
}

fn assert_refused_input(report: &CompositeParityReport, index: usize) {
    let CompositeParityResult::RefusedInput(refusal) = report.result() else {
        panic!("expected RefusedInput, got {:?}", report.result());
    };
    assert_eq!(refusal.index, index);
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert!(matches!(report.result(), CompositeParityResult::RefusedInput(_)));
}

/// The settlement of a verified item over `bounds` at `function`.
fn settle(
    unit: &Unit,
    function: &str,
    bounds: Vec<ProofBound>,
    domains: Vec<DeclaredDomain>,
    evidence: VerifiedShadow,
) -> VerifiedShadowReport {
    let claim = unit.claim(function, EqualityOperator::Equal, bounds);
    let wire = unit.wire(function, &claim, domains);
    settle_verified_shadow_with_input(wire, claim, evidence, ReplayLimits::default())
}

fn declared(node: NodeKey, path: &[u32], finite: FiniteBound) -> DeclaredDomain {
    DeclaredDomain::new(bound(node, path, finite))
}

/// FR-358-AC-1 (TC-907 step 1): at `E`, with operands that differ in one
/// element, the exact verdict is `false`; a shadow that differs in the
/// verdict settles `Diverged`, and a shadow with that verdict settles
/// `Agrees` whatever pair count it reports.
#[trace("TC-907", "FR-358-AC-1")]
#[test]
fn tc_907_a_falsified_item_settles_diverged_or_agrees() {
    let unit = unit();
    let claim = || unit.claim("f", EqualityOperator::Equal, unit.covering());
    let operands = || (unit.q(1, &[2]), unit.q(1, &[3]));
    for native in [
        None,
        Some(NativeParityObservation::Refused(Code::InvalidRuntimeInput)),
    ] {
        for shadow in [outcome(true, 4), outcome(true, 3)] {
            let (left, right) = operands();
            let mut evidence = falsified(left, right, shadow);
            if let Some(native) = native.clone() {
                evidence.native = native;
            }
            let report = replay_composite_parity_with_input(
                unit.wire("f", &claim(), vec![]),
                claim(),
                evidence,
                ReplayLimits::default(),
            );
            let CompositeParityResult::Diverged {
                exact,
                shadow: kept,
                ..
            } = report.result()
            else {
                panic!("expected Diverged, got {:?}", report.result());
            };
            assert_eq!(
                *exact,
                EqualityOutcome {
                    equal: false,
                    pair_count: None
                }
            );
            assert_eq!(*kept, shadow);
            assert_failed(&report.into_terminal_value());
        }
        // The pair count is diagnostic: another count with the same verdict
        // agrees.
        let (left, right) = operands();
        let mut evidence = falsified(left, right, outcome(false, 3));
        if let Some(native) = native.clone() {
            evidence.native = native;
        }
        let report = replay_composite_parity_with_input(
            unit.wire("f", &claim(), vec![]),
            claim(),
            evidence,
            ReplayLimits::default(),
        );
        let CompositeParityResult::Agrees { agreement, .. } = report.result() else {
            panic!("expected Agrees, got {:?}", report.result());
        };
        assert!(matches!(
            agreement.claim(),
            Some(ScalarClaim::CompositeEquality(_))
        ));
        assert!(matches!(
            agreement.outcome(),
            Some(ScalarOutcome::Equality(EqualityOutcome {
                equal: false,
                pair_count: None,
            }))
        ));
        let terminal = report.into_terminal_value();
        assert_eq!(terminal.category(), Category::Inconclusive);
        assert!(matches!(
            terminal,
            TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(_))
        ));
        not_refuted(&terminal);
    }
    // At `N`, `a != Q { x: 1, s: sequence[] }`: the verdict is the negation of
    // `Equal`'s, over the same three pairs.
    let g = |shadow: EqualityOutcome| {
        let claim = unit.claim("g", EqualityOperator::NotEqual, vec![]);
        let wire = unit.wire("g", &claim, vec![]);
        replay_composite_parity_with_input(
            wire,
            claim,
            falsified(unit.q(2, &[]), unit.q(1, &[]), shadow),
            ReplayLimits::default(),
        )
    };
    assert!(matches!(
        g(outcome(true, 3)).result(),
        CompositeParityResult::Agrees { .. }
    ));
    assert!(matches!(
        g(outcome(false, 3)).result(),
        CompositeParityResult::Diverged { .. }
    ));
}

/// FR-358-AC-2 (TC-907 step 2): rows F-2 to F-6 settle in order, each with an
/// agreeing shadow.
#[trace("TC-907", "FR-358-AC-2")]
#[test]
fn tc_907_the_falsified_rows_settle_in_order() {
    let unit = unit();
    let claim = || unit.claim("f", EqualityOperator::Equal, unit.covering());
    let agreeing = outcome(false, 4);
    let run = |claim: CompositeParityClaim, evidence: FalsifiedParity| {
        let wire = unit.wire("f", &claim, vec![]);
        replay_composite_parity_with_input(wire, claim, evidence, ReplayLimits::default())
    };
    let two = || (unit.q(1, &[2]), unit.q(1, &[3]));
    let native_stop = |cause: &str| {
        [
            NativeParityObservation::Incomplete(NativeCause::new(cause.to_owned())),
            NativeParityObservation::ExecutionFault(NativeCause::new(cause.to_owned())),
        ]
    };
    let tight = || ValueLimits {
        value_occurrences: 0,
        ..fsl_replay_base::limits::default_value_limits()
    };

    // F-2: a native stop settles `GeneratedFault` with no admission and no
    // exact evaluation, whatever the operands, the limits and the
    // refinement ceiling: an artifact fault is never hidden.
    for native in native_stop("the run stopped") {
        for (limits, refinement) in [
            (fsl_replay_base::limits::default_value_limits(), Refinement::Exhausted),
            (tight(), Refinement::CeilingReached),
        ] {
            let (left, right) = two();
            let mut evidence = falsified(left, right, agreeing);
            evidence.native = native.clone();
            evidence.refinement = refinement;
            let mut claim = claim();
            claim.limits = limits;
            let report = run(claim, evidence);
            let CompositeParityResult::GeneratedFault { native: kept } = report.result() else {
                panic!("expected GeneratedFault, got {:?}", report.result());
            };
            assert_eq!(*kept, native);
            assert_failed(&report.into_terminal_value());
        }
        // An operand that fails admission.
        let mut evidence = falsified(unit.q(12, &[2]), unit.q(1, &[3]), agreeing);
        evidence.native = native.clone();
        let report = run(claim(), evidence);
        assert!(matches!(
            report.result(),
            CompositeParityResult::GeneratedFault { .. }
        ));
        assert_failed(&report.into_terminal_value());
        // Accounting limits too small to admit the operands.
        let (left, right) = two();
        let mut evidence = falsified(left, right, agreeing);
        evidence.native = native.clone();
        let claim = claim();
        let mut wire = unit.wire("f", &claim, vec![]);
        wire.value_limits = tight();
        let report =
            replay_composite_parity_with_input(wire, claim, evidence, ReplayLimits::default());
        assert!(matches!(
            report.result(),
            CompositeParityResult::GeneratedFault { .. }
        ));
        assert_failed(&report.into_terminal_value());
    }

    // F-3: a right operand at `N` other than the package's literal, and a
    // left operand at `E` with `x: 12`, with F-3 before F-4 to F-7.
    let g_claim = unit.claim("g", EqualityOperator::NotEqual, vec![]);
    let wire = unit.wire("g", &g_claim, vec![]);
    let report = replay_composite_parity_with_input(
        wire,
        g_claim,
        falsified(unit.q(2, &[]), unit.q(2, &[]), outcome(true, 3)),
        ReplayLimits::default(),
    );
    assert_refused_input(&report, 1);
    let mut evidence = falsified(unit.q(12, &[2]), unit.q(1, &[3]), agreeing);
    evidence.refinement = Refinement::CeilingReached;
    assert_refused_input(&run(claim(), evidence), 0);

    // F-4: the request's accounting limits stop the admission: the stage is
    // `Admission`, never `ExactEvaluation`, before F-5 and F-6.
    for refinement in [Refinement::Exhausted, Refinement::CeilingReached] {
        let (left, right) = two();
        let mut evidence = falsified(left, right, agreeing);
        evidence.refinement = refinement;
        let claim = claim();
        let mut wire = unit.wire("f", &claim, vec![]);
        wire.value_limits = tight();
        let report =
            replay_composite_parity_with_input(wire, claim, evidence, ReplayLimits::default());
        let CompositeParityResult::Incomplete {
            stage: IncompleteStage::Admission(_),
        } = report.result()
        else {
            panic!("expected the admission stage, got {:?}", report.result());
        };
        assert_resource_exhausted(&report.into_terminal_value());
    }

    // F-5: limits too small for the exact evaluation, before F-6.
    for refinement in [Refinement::Exhausted, Refinement::CeilingReached] {
        let (left, right) = two();
        let mut evidence = falsified(left, right, agreeing);
        evidence.refinement = refinement;
        let mut claim = claim();
        claim.limits = tight();
        let report = run(claim, evidence);
        let CompositeParityResult::Incomplete {
            stage: IncompleteStage::ExactEvaluation(incomplete),
        } = report.result()
        else {
            panic!(
                "expected the exact-evaluation stage, got {:?}",
                report.result()
            );
        };
        assert_eq!(incomplete.setting, Some("value.value_occurrences"));
        assert_resource_exhausted(&report.into_terminal_value());
    }

    // F-6: a refinement ceiling with admitted operands, a `Completed`
    // native and enough limits.
    let (left, right) = two();
    let mut evidence = falsified(left, right, agreeing);
    evidence.refinement = Refinement::CeilingReached;
    let report = run(claim(), evidence);
    assert!(matches!(
        report.result(),
        CompositeParityResult::Incomplete {
            stage: IncompleteStage::RefinementCeiling
        }
    ));
    assert_resource_exhausted(&report.into_terminal_value());
}

/// FR-358-AC-2 (TC-907 F-3), FR-277-AC-7: an operand declared `Int[0, 9]`
/// is admitted by S6a admission as well as conversion. At 12 it settles
/// `RefusedInput` naming its position, and over the request's magnitude
/// bound B it settles the B limit stop, never a comparison.
#[trace("TC-907", "FR-358-AC-2", "FR-277-AC-7")]
#[test]
fn tc_907_a_numeric_root_operand_is_admitted_by_its_domain_and_by_b() {
    let unit = unit();
    let claim = || unit.claim("n", EqualityOperator::Equal, vec![]);
    let run = |wire: ReplayRequestWire, left: i64, right: i64| {
        replay_composite_parity_with_input(
            wire,
            claim(),
            falsified(int(left), int(right), outcome(false, 1)),
            ReplayLimits::default(),
        )
    };
    let wire = || unit.wire("n", &claim(), vec![]);

    assert_refused_input(&run(wire(), 12, 3), 0);
    assert_refused_input(&run(wire(), 3, 12), 1);
    assert!(
        matches!(
            run(wire(), 3, 4).result(),
            CompositeParityResult::Diverged { .. } | CompositeParityResult::Agrees { .. }
        ),
        "operands inside the domain are compared"
    );

    // 9 needs 4 magnitude bits: B = 3 stops admission on it.
    let mut starved = wire();
    starved.supplied_limits = Some(SuppliedLimits::default().with_numeric_magnitude_bits(3));
    let report = run(starved, 9, 1);
    let CompositeParityResult::Incomplete {
        stage: IncompleteStage::Admission(stop),
    } = report.result()
    else {
        panic!("expected the admission stage, got {:?}", report.result());
    };
    let limit = stop.limit().expect("a limit stop");
    assert_eq!(limit.limit_kind, SuppliedLimitKind::NumericMagnitudeBits);
    assert_eq!(limit.limit, 3);
}

/// FR-358-AC-3 (TC-907 step 3): both entries refuse before any evaluation or
/// settlement row, carrying the obligation identity.
#[trace("TC-907", "FR-358-AC-3")]
#[test]
fn tc_907_the_common_steps_refuse_for_both_entries() {
    let unit = unit();
    type Refusal = fn(&ReplayRefusal) -> bool;
    let mut cases: Vec<(&str, ReplayRequestWire, CompositeParityClaim, Refusal)> = Vec::new();
    let claim = || unit.claim("f", EqualityOperator::Equal, unit.covering());

    let mut undeclared = unit.wire("f", &claim(), vec![]);
    undeclared.replay_target =
        fsl_replay_base::target::RequestTargetWire::function(name(&["nope"]), fsl_replay_base::target::test_key());
    cases.push(("an undeclared function", undeclared, claim(), |refusal| {
        matches!(refusal, ReplayRefusal::UnknownFunction { .. })
    }));

    let mut absent = claim();
    absent.node = fsl_replay_base::test_support::fixture_node(7);
    cases.push((
        "a node the package does not hold",
        unit.wire("f", &claim(), vec![]),
        absent,
        |refusal| {
            matches!(refusal, ReplayRefusal::ScalarIdentity(cause)
                if matches!(**cause, fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Node { .. }))
        },
    ));

    let mut elsewhere = claim();
    elsewhere.node = unit.node("h");
    cases.push((
        "a node outside the function's body",
        unit.wire("f", &claim(), vec![]),
        elsewhere,
        |refusal| {
            matches!(refusal, ReplayRefusal::ScalarIdentity(cause)
                if matches!(**cause, fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Function { .. }))
        },
    ));

    let mut negated = claim();
    negated.operator = EqualityOperator::NotEqual;
    cases.push((
        "the wrong operator",
        unit.wire("f", &claim(), vec![]),
        negated,
        |refusal| {
            matches!(refusal, ReplayRefusal::ScalarIdentity(cause)
                if matches!(**cause, fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Equality { .. }))
        },
    ));

    for (what, wire, claim, expected) in cases {
        let obligation = wire.obligation_identity.clone();
        let operands = [unit.q(1, &[2]), unit.q(1, &[3])];
        let report = replay_composite_parity_with_input(
            wire.fixture_copy(),
            CompositeParityClaim {
                node: claim.node.clone(),
                occurrence: claim.occurrence.clone(),
                operator: claim.operator,
                obligation_kind: claim.obligation_kind.clone(),
                harness_bounds: claim
                    .harness_bounds
                    .iter()
                    .map(FixtureCheckedCopy::fixture_copy)
                    .collect(),
                limits: claim.limits,
                emitted_source: claim.emitted_source,
            },
            FalsifiedParity {
                operands,
                shadow: outcome(false, 4),
                native: NativeParityObservation::Completed(outcome(false, 4)),
                refinement: Refinement::Exhausted,
            },
            ReplayLimits::default(),
        );
        let CompositeParityResult::Refused(refusal) = report.result() else {
            panic!("{what}: expected a refusal, got {:?}", report.result());
        };
        assert!(expected(refusal), "{what}: {refusal:?}");
        assert_eq!(report.obligation(), obligation, "{what}");
        assert_eq!(report.claim().obligation, obligation, "{what}");
        let verified = settle_verified_shadow_with_input(
            wire,
            claim,
            self::verified(0, Refinement::Exhausted),
            ReplayLimits::default(),
        );
        let VerifiedShadowResult::Refused(refusal) = verified.result() else {
            panic!("{what}: expected a refusal, got {:?}", verified.result());
        };
        assert!(expected(refusal), "{what}: {refusal:?}");
        assert_eq!(verified.obligation(), obligation, "{what}");
    }
}

/// FR-358-AC-4 (TC-907 step 4): a verified item whose harness covers every
/// derived position and whose refinement was exhaustive is `Proved`.
#[trace("TC-907", "FR-358-AC-4")]
#[test]
fn tc_907_a_covering_harness_proves() {
    let unit = unit();
    let proved = |report: &VerifiedShadowReport| {
        assert!(
            matches!(
                report.result(),
                VerifiedShadowResult::Proved { success_checks: 4 }
            ),
            "{:?}",
            report.result()
        );
        assert!(matches!(report.result(), VerifiedShadowResult::Proved { success_checks: 4 }));
    };
    let exhausted = verified(4, Refinement::Exhausted);

    proved(&settle(&unit, "f", unit.covering(), vec![], exhausted));

    // Wider than declared still covers.
    let mut wider = unit.covering();
    wider[0] = bound(unit.parameter("f", 0), &[0], range(-1, 10));
    proved(&settle(&unit, "f", wider, vec![], exhausted));

    // At `N` the literal operand derives no position: `B`'s left half covers.
    let claim = unit.claim(
        "g",
        EqualityOperator::NotEqual,
        [
            bound(unit.parameter("g", 0), &[0], range(0, 9)),
            bound(unit.parameter("g", 0), &[1], FiniteBound::cardinality(3)),
            bound(unit.parameter("g", 0), &[1, 0], range(0, 9)),
        ]
        .into_iter()
        .collect(),
    );
    let wire = unit.wire("g", &claim, vec![]);
    proved(&settle_verified_shadow_with_input(
        wire,
        claim,
        exhausted,
        ReplayLimits::default(),
    ));

    // At `c`, the variants drawn are every variant the enum admits.
    let variants = |members: &[&str]| {
        FiniteBound::variants(members.iter().map(|member| (*member).to_owned())).unwrap()
    };
    let bounds = (0..2)
        .map(|index| {
            bound(
                unit.parameter("c", index),
                &[],
                variants(&["Blue", "Green", "Red"]),
            )
        })
        .collect();
    proved(&settle(&unit, "c", bounds, vec![], exhausted));
}

/// A pre-run claim can name its semantic obligation before a proof artifact
/// exists. Receipt issuance later requires the exact staged-source digest.
#[trace("TC-907", "IR-1701")]
#[test]
fn verified_shadow_claim_keeps_source_digest_absent_until_receipt_issuance() {
    let unit = unit();
    let mut claim = unit.claim("f", EqualityOperator::Equal, unit.covering());
    claim.emitted_source = None;
    let wire = unit.wire("f", &claim, vec![]);
    let report = settle_verified_shadow_with_input(
        wire,
        claim,
        verified(4, Refinement::Exhausted),
        ReplayLimits::default(),
    );
    assert_eq!(report.claim().emitted_source, None);
    assert!(matches!(
        report.result(),
        VerifiedShadowResult::Proved { success_checks: 4 }
    ));
}

/// FR-358-AC-5 (TC-907 step 5): evidence short of covering the claim's
/// domain is `Tested`, never `Proved`.
#[trace("TC-907", "FR-358-AC-5")]
#[test]
fn tc_907_anything_short_of_covering_is_tested() {
    let unit = unit();
    let exhausted = verified(4, Refinement::Exhausted);
    let tested = |report: VerifiedShadowReport, what: &str| {
        assert!(
            matches!(report.result(), VerifiedShadowResult::Tested),
            "{what}: {:?}",
            report.result()
        );
        assert!(matches!(report.result(), VerifiedShadowResult::Tested), "{what}");
    };
    text_leaf_is_tested(&unit, exhausted, &tested);
    let variants = |members: &[&str]| {
        FiniteBound::variants(members.iter().map(|member| (*member).to_owned())).unwrap()
    };

    tested(
        settle(
            &unit,
            "f",
            unit.covering(),
            vec![],
            verified(4, Refinement::NotExhausted),
        ),
        "a refinement that did not exhaust",
    );

    // One of `f`'s harness bounds replaced, or removed.
    let first = unit.parameter("f", 0);
    type Edit = Box<dyn Fn(&mut Vec<ProofBound>)>;
    let edits: [(&str, Edit); 3] = [
        ("cardinality 2 on one s", {
            let first = first.clone();
            Box::new(move |bounds| {
                bounds[1] = bound(first.clone(), &[1], FiniteBound::cardinality(2))
            })
        }),
        (
            "[0, 8] on one x",
            Box::new(move |bounds| bounds[0] = bound(first.clone(), &[0], range(0, 8))),
        ),
        (
            "no bound on one x",
            Box::new(|bounds| {
                bounds.remove(0);
            }),
        ),
    ];
    for (what, edit) in edits {
        let mut bounds = unit.covering();
        edit(&mut bounds);
        tested(settle(&unit, "f", bounds, vec![], exhausted), what);
    }
    tested(
        settle(&unit, "f", vec![], vec![], exhausted),
        "an empty harness list",
    );

    // A partial variant set does not cover.
    let bounds = vec![
        bound(unit.parameter("c", 0), &[], variants(&["Green", "Red"])),
        bound(
            unit.parameter("c", 1),
            &[],
            variants(&["Blue", "Green", "Red"]),
        ),
    ];
    tested(
        settle(&unit, "c", bounds, vec![], exhausted),
        "a partial variant set",
    );

    // A recursive position with no declared domain is never covered. (The
    // `K<T>` cases of AC-4 and AC-5 wait on a source form for an unbounded
    // collection type: the grammar takes only `K<T>[min, max]`.)
    let mut bounds = Vec::new();
    for index in 0..2 {
        let parameter = unit.parameter("h", index);
        bounds.push(bound(
            parameter.clone(),
            &[],
            FiniteBound::depth(3).unwrap(),
        ));
        bounds.push(bound(parameter, &[0], range(0, 9)));
    }
    tested(
        settle(&unit, "h", bounds, vec![], exhausted),
        "an undeclared depth",
    );
}

/// Length bounds do not cover a Text leaf's whole declared domain.
fn text_leaf_is_tested(
    unit: &Unit,
    exhausted: VerifiedShadow,
    tested: &impl Fn(VerifiedShadowReport, &str),
) {
    let fixture = FixtureContext::new();
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let record = unit
        .compiled
        .checked
        .package()
        .checked()
        .scope()
        .types()
        .composites()
        .find(|declaration| declaration.name() == "R")
        .unwrap();
    let filament_semantic_value::declaration::CompositeShape::Record(fields) = record.shape()
    else {
        panic!("R must be a record");
    };
    assert_eq!(fields[0].name(), "x");
    assert_eq!(
        fields[0].value_type(),
        &filament_exact::ValueType::Int(
            filament_exact::IntegerInterval::construct(
                fixture_integer_value(0_i128),
                fixture_integer_value(9_i128),
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("fixture interval is admissible"),
        )
    );
    assert_eq!(fields[1].name(), "label");
    assert_eq!(
        fields[1].value_type(),
        &filament_exact::ValueType::Text(
            filament_exact::TextType::new(0, 4, filament_exact::TextProfile::Nfc).unwrap()
        )
    );
    for index in 0..2 {
        let parameter = unit.parameter("t", index);
        let integer = super::super::composite_domain::derive(
            &[(parameter.clone(), fields[0].value_type())],
            unit.compiled.checked.package(),
            10,
            &ctx,
        )
        .unwrap();
        let drawn = [bound(parameter.clone(), &[], range(0, 9))];
        assert!(integer.covered(&integer.harness(&drawn).unwrap()));
        let text = super::super::composite_domain::derive(
            &[(parameter.clone(), fields[1].value_type())],
            unit.compiled.checked.package(),
            10,
            &ctx,
        )
        .unwrap();
        assert!(!text.covered(&text.harness(&[]).unwrap()));
        let length = [bound(parameter, &[], FiniteBound::cardinality(4))];
        assert!(
            matches!(text.harness(&length), Err(ReplayRefusal::ParityBound(ref cause))
            if matches!(cause.as_ref(), ParityBoundRefusal::HarnessKind { expected: None, .. }))
        );
    }
    let bounds: Vec<_> = (0..2)
        .map(|index| bound(unit.parameter("t", index), &[0], range(0, 9)))
        .collect();
    let copied_bounds = bounds
        .iter()
        .map(|bound| {
            bound
                .checked_copy(fixture.bounds(), fixture.storage())
                .expect("fixture copy is admissible")
        })
        .collect();
    let claim = unit.claim("t", EqualityOperator::Equal, copied_bounds);
    let mut wire = request(
        unit.source.as_bytes(),
        &unit.composed,
        name(&["t"]),
        ReplaySource::Input(vec![]),
    );
    let site = locate(
        &unit.compiled,
        &name(&["t"]),
        &claim.node,
        &claim.occurrence,
        claim.operator,
        &mut ctx,
    )
    .expect("the Text equality is in the checked function");
    let parameters: Vec<_> = site
        .operands
        .iter()
        .map(|operand| {
            let crate::execute::composite_site::Operand::Parameter { node, value_type } = operand
            else {
                panic!("the Text equality compares two parameters");
            };
            (node.clone(), value_type)
        })
        .collect();
    let positions =
        super::super::composite_domain::derive(
            &parameters,
            unit.compiled.checked.package(),
            10,
            &ctx,
        )
        .unwrap();
    assert!(!positions.covered(&positions.harness(&bounds).unwrap()));
    for (parameter, _) in &parameters {
        let mut with_length: Vec<_> = bounds
            .iter()
            .map(|bound| {
                bound
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("fixture copy is admissible")
            })
            .collect();
        with_length.push(bound(parameter.clone(), &[1], FiniteBound::cardinality(4)));
        let key = DomainKey::Node {
            node: parameter.clone(),
            path: vec![1],
        };
        assert!(matches!(positions.harness(&with_length),
            Err(ReplayRefusal::ParityBound(ref cause)) if matches!(cause.as_ref(),
                ParityBoundRefusal::HarnessKind { key: found, expected: None, .. } if found == &key)));
    }
    wire.obligation_identity =
        parity_obligation(&parity_preimage(&unit.compiled, &site, &claim, &ctx).unwrap()).unwrap();
    let report = settle_verified_shadow_with_input(wire, claim, exhausted, ReplayLimits::default());
    assert_eq!(report.claim().harness_bounds, bounds);
    assert_eq!(
        report.claim().evidence,
        crate::scalar::CompositeEvidence::Verified(exhausted)
    );
    tested(report, "a Text leaf with both integer positions covered");
}

/// FR-358-AC-6 (TC-907 step 6): rows V-1 to V-3.
#[trace("TC-907", "FR-358-AC-6")]
#[test]
fn tc_907_refinement_and_a_vacuous_run_settle_before_coverage() {
    let unit = unit();
    for (checks, bounds) in [(4, unit.covering()), (0, vec![])] {
        let report = settle(
            &unit,
            "f",
            bounds,
            vec![],
            verified(checks, Refinement::Disagreed),
        );
        assert!(matches!(report.result(), VerifiedShadowResult::Disagreed));
        assert!(matches!(report.result(), VerifiedShadowResult::Disagreed));
    }
    for checks in [4, 0] {
        let report = settle(
            &unit,
            "f",
            unit.covering(),
            vec![],
            verified(checks, Refinement::CeilingReached),
        );
        assert!(matches!(
            report.result(),
            VerifiedShadowResult::Incomplete {
                stage: IncompleteStage::RefinementCeiling
            }
        ));
        assert!(matches!(
            report.result(),
            VerifiedShadowResult::Incomplete {
                stage: IncompleteStage::RefinementCeiling
            }
        ));
    }
    let report = settle(
        &unit,
        "f",
        unit.covering(),
        vec![],
        verified(0, Refinement::Exhausted),
    );
    assert!(matches!(report.result(), VerifiedShadowResult::Vacuous));
    assert!(matches!(report.result(), VerifiedShadowResult::Vacuous));
}

/// FR-358-AC-7 (TC-907 step 7): a defective bound refuses, naming its key,
/// ahead of any settlement row, V-3 included.
#[trace("TC-907", "FR-358-AC-7")]
#[test]
fn tc_907_a_defective_bound_refuses_before_any_row() {
    let unit = unit();
    let first = unit.parameter("f", 0);
    let variants = |members: &[&str]| {
        FiniteBound::variants(members.iter().map(|member| (*member).to_owned())).unwrap()
    };
    let refused = |report: VerifiedShadowReport| -> ParityBoundRefusal {
        let VerifiedShadowResult::Refused(refusal) = report.result() else {
            panic!("expected a refusal, got {:?}", report.result());
        };
        let ReplayRefusal::ParityBound(cause) = &**refusal else {
            panic!("expected a parity bound refusal, got {refusal:?}");
        };
        assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
        (**cause).clone()
    };
    let key = |node: NodeKey, path: &[u32]| DomainKey::Node {
        node,
        path: path.to_vec(),
    };
    for checks in [4, 0] {
        let exhausted = verified(checks, Refinement::Exhausted);
        let with = |extra: ProofBound| {
            let mut bounds = unit.covering();
            bounds.push(extra);
            bounds
        };
        assert_eq!(
            refused(settle(
                &unit,
                "f",
                with(bound(first.clone(), &[7], range(0, 9))),
                vec![],
                exhausted
            )),
            ParityBoundRefusal::HarnessUnknownKey {
                key: key(first.clone(), &[7])
            }
        );
        assert_eq!(
            refused(settle(
                &unit,
                "f",
                with(bound(first.clone(), &[0], range(0, 9))),
                vec![],
                exhausted
            )),
            ParityBoundRefusal::HarnessDuplicate {
                key: key(first.clone(), &[0])
            }
        );
        let mut wrong_kind = unit.covering();
        wrong_kind[1] = bound(first.clone(), &[1], range(0, 9));
        assert_eq!(
            refused(settle(&unit, "f", wrong_kind, vec![], exhausted)),
            ParityBoundRefusal::HarnessKind {
                key: key(first.clone(), &[1]),
                expected: Some(FiniteBoundKind::Cardinality),
                supplied: FiniteBoundKind::IntegerRange,
            }
        );
        assert_eq!(
            refused(settle(
                &unit,
                "f",
                unit.covering(),
                vec![declared(first.clone(), &[0], range(0, 9))],
                exhausted
            )),
            ParityBoundRefusal::DeclaredOverAuthored {
                key: key(first.clone(), &[0])
            }
        );

        // At `c`.
        let color = unit.parameter("c", 0);
        let purple = vec![bound(color.clone(), &[], variants(&["Purple"]))];
        assert_eq!(
            refused(settle(&unit, "c", purple, vec![], exhausted)),
            ParityBoundRefusal::HarnessUnknownVariant {
                key: key(color.clone(), &[]),
                variant: "Purple".to_owned(),
            }
        );
        assert_eq!(
            refused(settle(
                &unit,
                "c",
                vec![],
                vec![declared(color.clone(), &[], FiniteBound::cardinality(2))],
                exhausted
            )),
            ParityBoundRefusal::DeclaredOverAuthored {
                key: key(color, &[])
            }
        );
    }
}

/// FR-358-AC-8 (TC-907 step 8): a refinement disagreement settles
/// `Disagreed` whatever else the item would give, after the common steps.
#[trace("TC-907", "FR-358-AC-8")]
#[test]
fn tc_907_a_refinement_disagreement_overrides_every_row() {
    let unit = unit();
    let fixture = FixtureContext::new();
    let claim = || unit.claim("f", EqualityOperator::Equal, unit.covering());
    let disagreed = |claim: CompositeParityClaim, mut evidence: FalsifiedParity| {
        evidence.refinement = Refinement::Disagreed;
        let wire = unit.wire("f", &claim, vec![]);
        replay_composite_parity_with_input(wire, claim, evidence, ReplayLimits::default())
    };
    let (left, right) = (unit.q(1, &[2]), unit.q(1, &[3]));
    let tight = ValueLimits {
        value_occurrences: 0,
        ..fsl_replay_base::limits::default_value_limits()
    };

    let mut cases: Vec<(CompositeParityClaim, FalsifiedParity)> = vec![
        (
            claim(),
            falsified(
                left.checked_copy(fixture.bounds(), fixture.storage())
                    .expect("fixture copy is admissible"),
                right
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("fixture copy is admissible"),
                outcome(true, 4),
            ),
        ),
        (
            claim(),
            falsified(
                left.checked_copy(fixture.bounds(), fixture.storage())
                    .expect("fixture copy is admissible"),
                right
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("fixture copy is admissible"),
                outcome(false, 4),
            ),
        ),
        (
            claim(),
            falsified(
                unit.q(12, &[2]),
                right
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("fixture copy is admissible"),
                outcome(false, 4),
            ),
        ),
    ];
    let mut faulted = falsified(
        left.checked_copy(fixture.bounds(), fixture.storage())
            .expect("fixture copy is admissible"),
        right
            .checked_copy(fixture.bounds(), fixture.storage())
            .expect("fixture copy is admissible"),
        outcome(false, 4),
    );
    faulted.native = NativeParityObservation::ExecutionFault(NativeCause::new("died".to_owned()));
    cases.push((claim(), faulted));
    let mut limited = claim();
    limited.limits = tight;
    cases.push((limited, falsified(left, right, outcome(false, 4))));
    for (claim, evidence) in cases {
        let report = disagreed(claim, evidence);
        assert!(matches!(report.result(), CompositeParityResult::Disagreed));
        assert!(matches!(report.result(), CompositeParityResult::Disagreed));
    }
}

/// FR-358-AC-4 and AC-5, the `k` cases: the grammar cannot author an unbounded
/// `K<T>`, so the derivation runs over a type built directly. An unbounded
/// collection is a `Cardinality` position no harness bound covers until a
/// request `DeclaredDomain` substitutes its maximum, and the element's range
/// is covered as authored.
#[trace("TC-907", "FR-358-AC-4", "FR-358-AC-5")]
#[test]
fn tc_907_an_unbounded_collection_is_covered_only_by_a_declared_cardinality() {
    use crate::execute::composite_domain::derive;
    use filament_exact::{CollectionKind, CollectionType, IntegerInterval, ValueType};

    let unit = unit();
    let fixture = FixtureContext::new();
    let ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    for kind in [
        CollectionKind::Sequence,
        CollectionKind::Set,
        CollectionKind::Bag,
        CollectionKind::OrderedSet,
    ] {
        let unbounded = ValueType::collection(
            CollectionType::new(
                kind,
                ValueType::Int(
                    IntegerInterval::construct(
                        fixture_integer_value(0_i128),
                        fixture_integer_value(9_i128),
                        fixture.bounds(),
                        fixture.storage(),
                    )
                    .unwrap(),
                ),
                None,
            ),
            &fsl_replay_base::test_support::fixture_bounds(),
            &fsl_replay_base::test_support::fixture_storage(),
        )
        .unwrap();
        let parameter = fsl_replay_base::test_support::fixture_node(5);
        let package = unit.compiled.checked.package();
        let positions = || derive(&[(parameter.clone(), &unbounded)], package, 1_000, &ctx).unwrap();
        let harness = vec![
            bound(parameter.clone(), &[], FiniteBound::cardinality(5)),
            bound(parameter.clone(), &[0], range(0, 9)),
        ];

        // No declared domain: any finite harness bound is tighter than unbounded.
        let undeclared = positions();
        let drawn = undeclared.harness(&harness).unwrap();
        assert!(!undeclared.covered(&drawn));

        // A declared cardinality 5 is the claim's own domain, and the harness
        // reaches it; a harness of 4 does not.
        let mut declared_positions = positions();
        let requested = [declared(
            parameter.clone(),
            &[],
            FiniteBound::cardinality(5),
        )];
        declared_positions.declare(&requested).unwrap();
        let drawn = declared_positions.harness(&harness).unwrap();
        assert!(declared_positions.covered(&drawn));
        let short = vec![
            bound(parameter.clone(), &[], FiniteBound::cardinality(4)),
            bound(parameter.clone(), &[0], range(0, 9)),
        ];
        let drawn = declared_positions.harness(&short).unwrap();
        assert!(!declared_positions.covered(&drawn));

        // The declared domain must be of the position's kind.
        let mut wrong = positions();
        assert!(wrong
            .declare(&[declared(parameter, &[], range(0, 9))])
            .is_err());
    }
}

/// The request, recompilation and site of `claim` at `function`.
fn prepared<'f>(
    unit: &Unit,
    function: &str,
    claim: &CompositeParityClaim,
    fixture: &'f FixtureContext,
) -> (
    ReplayRequest,
    Recompiled,
    crate::execute::composite_site::Site,
    fsl_eval::context::EvalContext<'f>,
) {
    let wire = unit.wire(function, claim, vec![]);
    let request = fsl_replay_certificate_check::request::decoder::decode(wire, ReplayLimits::default()).unwrap();
    let limits = request_limits(
        request.stage_limits(),
        request.value_limits(),
        ReplayLimits::default(),
    )
    .unwrap();
    let packages = crate::replay_packages::package_input_for_request(&request);
    let exec = fixture.exec();
    let compiled = recompile::<fsl_package::UseEmissionBudget>(&request, &packages, &limits, &exec).unwrap();
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let site = locate(
        &compiled,
        crate::execute::function_target(&request, fsl_replay_base::target::ReplayEntry::Replay).unwrap(),
        &claim.node,
        &claim.occurrence,
        claim.operator,
        &mut ctx,
    )
    .unwrap();
    (request, compiled, site, ctx)
}

/// FR-358 step 6 (FR-358-AC-3): a tampered obligation identity refuses with the
/// typed mismatch on both entries, carrying the identity the request held.
#[trace("TC-907", "FR-358-AC-3")]
#[test]
fn tc_907_a_tampered_obligation_identity_refuses() {
    let unit = unit();
    let fixture = FixtureContext::new();
    let claim = unit.claim("f", EqualityOperator::Equal, unit.covering());
    let mut wire = unit.wire("f", &claim, vec![]);
    wire.obligation_identity = fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(0), None, 0);
    let tampered = wire.obligation_identity.clone();
    let is_mismatch = |refusal: &ReplayRefusal| {
        matches!(refusal, ReplayRefusal::ScalarIdentity(cause)
            if matches!(&**cause, fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Obligation { claimed, .. } if *claimed == tampered))
    };
    let claim_for_report = CompositeParityClaim {
        node: claim.node.clone(),
        occurrence: claim.occurrence.clone(),
        operator: claim.operator,
        obligation_kind: claim.obligation_kind.clone(),
        harness_bounds: claim
            .harness_bounds
            .iter()
            .map(|bound| {
                bound
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("fixture copy is admissible")
            })
            .collect(),
        limits: claim.limits,
        emitted_source: claim.emitted_source,
    };
    let report = replay_composite_parity_with_input(
        wire.fixture_copy(),
        claim_for_report,
        falsified(unit.q(1, &[2]), unit.q(1, &[3]), outcome(false, 4)),
        ReplayLimits::default(),
    );
    let CompositeParityResult::Refused(refusal) = report.result() else {
        panic!("expected a refusal, got {:?}", report.result());
    };
    assert!(is_mismatch(refusal), "{refusal:?}");
    assert_eq!(report.obligation(), tampered);
    let verified = settle_verified_shadow_with_input(
        wire,
        claim,
        verified(4, Refinement::Exhausted),
        ReplayLimits::default(),
    );
    let VerifiedShadowResult::Refused(refusal) = verified.result() else {
        panic!("expected a refusal, got {:?}", verified.result());
    };
    assert!(is_mismatch(refusal), "{refusal:?}");
}

/// FR-358 step 6: a preimage the encoder refuses (an occurrence ordinal
/// beyond 2^53) refuses with the typed encoding cause, whatever identity was
/// claimed, the all-zero one included. The zero claim over a preimage that
/// encodes is a mismatch, so the zero identity matches nothing.
#[trace("TC-907", "FR-358-AC-3")]
#[test]
fn tc_907_a_preimage_the_encoder_refuses_never_yields_an_identity() {
    let unit = unit();
    let claim = unit.claim("f", EqualityOperator::Equal, unit.covering());
    let fixture = FixtureContext::new();
    let (request, compiled, mut site, ctx) = prepared(&unit, "f", &claim, &fixture);
    let mut zero_wire = unit.wire("f", &claim, vec![]);
    zero_wire.obligation_identity = fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(0), None, 0);
    let zero = fsl_replay_certificate_check::request::decoder::decode(zero_wire, ReplayLimits::default()).unwrap();
    assert!(matches!(
        identity_tie(&zero, &compiled, &site, &claim, &ctx),
        Err(ReplayRefusal::ScalarIdentity(cause))
            if matches!(*cause, fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Obligation { .. })
    ));
    site.occurrence = OccurrenceKey::new(
        claim.node.clone(),
        super::test_origin("expression", 1_u64 << 60),
    );
    assert!(matches!(
        identity_tie(&zero, &compiled, &site, &claim, &ctx),
        Err(ReplayRefusal::ScalarIdentity(cause))
            if matches!(*cause, fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Encoding(
                fsl_replay_spine::spine::call_site::value_identity::IdentityEncodeError::IntegerBeyondEncoder { magnitude }
            ) if magnitude == i128::from(1_u64 << 60))
    ));
    let _ = request;
}

/// FR-358 step 6: a parameter operand that is not the node's child at its
/// position refuses `OperandChild` before any identity is computed.
#[trace("TC-907", "FR-358-AC-3")]
#[test]
fn tc_907_an_operand_that_is_not_the_nodes_child_refuses() {
    let unit = unit();
    let claim = unit.claim("f", EqualityOperator::Equal, unit.covering());
    let fixture = FixtureContext::new();
    let (_, compiled, mut site, ctx) = prepared(&unit, "f", &claim, &fixture);
    let other = unit.parameter("h", 0);
    let crate::execute::composite_site::Operand::Parameter { node, .. } = &mut site.operands[0]
    else {
        panic!("f's left operand is a parameter");
    };
    *node = other;
    assert!(matches!(
        parity_preimage(&compiled, &site, &claim, &ctx),
        Err(ReplayRefusal::ScalarIdentity(cause))
            if matches!(*cause, fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::OperandChild { position: 0, .. })
    ));
}

/// FR-358 step 2 (the occurrence key): `(a = b) and (a = b)` is one node with
/// two occurrences, and each settles under its own identity. An identity
/// minted for the other occurrence, an occurrence the node does not have in
/// the function and an occurrence of another function refuse.
#[trace("TC-907", "FR-358-AC-3")]
#[test]
fn tc_907_each_occurrence_of_a_shared_node_settles_under_its_own_identity() {
    let unit = unit();
    let bounds = || {
        let mut bounds = Vec::new();
        for index in 0..2 {
            let parameter = unit.parameter("d", index);
            bounds.push(bound(parameter.clone(), &[0], range(0, 9)));
            bounds.push(bound(parameter.clone(), &[1], FiniteBound::cardinality(3)));
            bounds.push(bound(parameter, &[1, 0], range(0, 9)));
        }
        bounds
    };
    let at = |index: usize| unit.claim_at("d", index, EqualityOperator::Equal, bounds());
    let evidence = || falsified(unit.q(1, &[2]), unit.q(1, &[3]), outcome(false, 4));
    let first = at(0);
    let second = at(1);
    assert_ne!(first.occurrence, second.occurrence);
    assert_eq!(first.node, second.node);
    let first_wire = unit.wire("d", &first, vec![]);
    let second_wire = unit.wire("d", &second, vec![]);
    assert_ne!(
        first_wire.obligation_identity,
        second_wire.obligation_identity
    );
    for (wire, index) in [
        (first_wire.fixture_copy(), 0),
        (second_wire.fixture_copy(), 1),
    ] {
        let claim = at(index);
        let report = replay_composite_parity_with_input(
            wire.fixture_copy(),
            claim,
            evidence(),
            ReplayLimits::default(),
        );
        assert!(
            matches!(report.result(), CompositeParityResult::Agrees { .. }),
            "{:?}",
            report.result()
        );
        let verified = settle_verified_shadow_with_input(
            wire,
            at(index),
            verified(4, Refinement::Exhausted),
            ReplayLimits::default(),
        );
        assert!(
            matches!(verified.result(), VerifiedShadowResult::Proved { .. }),
            "{:?}",
            verified.result()
        );
    }
    // Occurrence 1's claim under occurrence 0's identity.
    let report =
        replay_composite_parity_with_input(first_wire, at(1), evidence(), ReplayLimits::default());
    let CompositeParityResult::Refused(refusal) = report.result() else {
        panic!("expected a refusal, got {:?}", report.result());
    };
    assert!(matches!(&**refusal, ReplayRefusal::ScalarIdentity(cause)
        if matches!(**cause, fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Obligation { .. })));
    // An occurrence the node has in no body, and one it has in another
    // function.
    let mut absent = at(1);
    absent.occurrence = super::test_origin("expression", 99);
    let mut elsewhere = at(1);
    elsewhere.occurrence = unit.occurrence_n("f", 0);
    for claim in [absent, elsewhere] {
        let report = replay_composite_parity_with_input(
            second_wire.fixture_copy(),
            claim,
            evidence(),
            ReplayLimits::default(),
        );
        let CompositeParityResult::Refused(refusal) = report.result() else {
            panic!("expected a refusal, got {:?}", report.result());
        };
        assert!(
            matches!(&**refusal, ReplayRefusal::ScalarIdentity(cause)
            if matches!(**cause, fsl_replay_certificate_check::execute::refusal::causes::ScalarIdentityMismatch::Occurrence { .. })),
            "{refusal:?}"
        );
    }
}

/// FR-358 (the full claim): every outcome of both entries carries the full
/// claim, the identity members and the observation, so
/// `report.claim() == CompositeIdentity::new(obligation, &claim, evidence)`
/// holds on every row and refusal, and a changed observation member breaks
/// it.
#[trace("TC-907", "FR-358-AC-3")]
#[test]
fn tc_907_every_outcome_carries_the_full_claim() {
    use crate::scalar::{CompositeEvidence, CompositeIdentity};

    let unit = unit();
    let fixture = FixtureContext::new();
    let claim = || unit.claim("f", EqualityOperator::Equal, unit.covering());
    let agreeing = outcome(false, 4);
    let base = || falsified(unit.q(1, &[2]), unit.q(1, &[3]), agreeing);
    let tight = || ValueLimits {
        value_occurrences: 0,
        ..fsl_replay_base::limits::default_value_limits()
    };
    type Scenario<'a> =
        Box<dyn Fn(&mut ReplayRequestWire, &mut CompositeParityClaim, &mut FalsifiedParity) + 'a>;
    let scenarios: Vec<(&str, Scenario<'_>)> = vec![
        (
            "F-1",
            Box::new(|_, _, e| e.refinement = Refinement::Disagreed),
        ),
        (
            "F-2",
            Box::new(|_, _, e| {
                e.native = NativeParityObservation::ExecutionFault(NativeCause::new("x".into()))
            }),
        ),
        ("F-3", Box::new(|_, _, e| e.operands[0] = unit.q(12, &[2]))),
        (
            "F-4",
            Box::new(move |w, _, _| w.value_limits = tight()),
        ),
        ("F-5", Box::new(move |_, c, _| c.limits = tight())),
        (
            "F-6",
            Box::new(|_, _, e| e.refinement = Refinement::CeilingReached),
        ),
        ("F-7 agrees", Box::new(|_, _, _| {})),
        (
            "F-7 diverged",
            Box::new(|_, _, e| e.shadow = outcome(true, 4)),
        ),
        (
            "refused",
            Box::new(|w, _, _| {
                w.obligation_identity =
                    fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(0), None, 0)
            }),
        ),
    ];
    for (row, edit) in &scenarios {
        let mut claim = claim();
        let mut evidence = base();
        let mut wire = unit.wire("f", &claim, vec![]);
        edit(&mut wire, &mut claim, &mut evidence);
        let claim_for_report = CompositeParityClaim {
            node: claim.node.clone(),
            occurrence: claim.occurrence.clone(),
            operator: claim.operator,
            obligation_kind: claim.obligation_kind.clone(),
            harness_bounds: claim
                .harness_bounds
                .iter()
                .map(|bound| {
                    bound
                        .checked_copy(fixture.bounds(), fixture.storage())
                        .expect("fixture copy is admissible")
                })
                .collect(),
            limits: claim.limits,
            emitted_source: claim.emitted_source,
        };
        let obligation = wire.obligation_identity.clone();
        let report = replay_composite_parity_with_input(
            wire,
            claim_for_report,
            evidence
                .checked_copy(fixture.bounds(), fixture.storage())
                .expect("fixture copy is admissible"),
            ReplayLimits::default(),
        );
        let full = |evidence: &FalsifiedParity| {
            CompositeIdentity::new(
                obligation.clone(),
                &claim,
                CompositeEvidence::Falsified(Box::new(
                    evidence
                        .checked_copy(fixture.bounds(), fixture.storage())
                        .expect("fixture copy is admissible"),
                )),
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("fixture identity is admissible")
        };
        assert_eq!(*report.claim(), full(&evidence), "{row}");
        let mut changed: Vec<_> = (0..4)
            .map(|_| {
                evidence
                    .checked_copy(fixture.bounds(), fixture.storage())
                    .expect("fixture copy is admissible")
            })
            .collect();
        changed[0].shadow.pair_count = Some(
            changed[0]
                .shadow
                .pair_count
                .unwrap_or_default()
                .saturating_add(1),
        );
        changed[1].native = NativeParityObservation::Refused(Code::InvalidRuntimeInput);
        changed[2].refinement = Refinement::NotExhausted;
        changed[3].operands[1] = unit.q(1, &[4]);
        for other in &changed {
            assert_ne!(*report.claim(), full(other), "{row}");
        }
    }

    let rows: Vec<(&str, Refinement, u32, bool)> = vec![
        ("V-1", Refinement::Disagreed, 4, false),
        ("V-2", Refinement::CeilingReached, 4, false),
        ("V-3", Refinement::Exhausted, 0, false),
        ("V-4", Refinement::Exhausted, 4, false),
        ("V-5", Refinement::NotExhausted, 4, false),
        ("refused", Refinement::Exhausted, 4, true),
    ];
    for (row, refinement, success_checks, refuse) in rows {
        let claim = claim();
        let claim_for_report = CompositeParityClaim {
            node: claim.node.clone(),
            occurrence: claim.occurrence.clone(),
            operator: claim.operator,
            obligation_kind: claim.obligation_kind.clone(),
            harness_bounds: claim
                .harness_bounds
                .iter()
                .map(|bound| {
                    bound
                        .checked_copy(fixture.bounds(), fixture.storage())
                        .expect("fixture copy is admissible")
                })
                .collect(),
            limits: claim.limits,
            emitted_source: claim.emitted_source,
        };
        let mut wire = unit.wire("f", &claim, vec![]);
        if refuse {
            wire.obligation_identity =
                fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(0), None, 0);
        }
        let obligation = wire.obligation_identity.clone();
        let evidence = verified(success_checks, refinement);
        let report = settle_verified_shadow_with_input(
            wire,
            claim_for_report,
            evidence,
            ReplayLimits::default(),
        );
        let full = |evidence: VerifiedShadow| {
            CompositeIdentity::new(
                obligation.clone(),
                &claim,
                CompositeEvidence::Verified(evidence),
                fixture.bounds(),
                fixture.storage(),
            )
            .expect("fixture identity is admissible")
        };
        assert_eq!(*report.claim(), full(evidence), "{row}");
        assert_ne!(
            *report.claim(),
            full(verified(success_checks + 1, refinement))
        );
        let other = if refinement == Refinement::Exhausted {
            Refinement::NotExhausted
        } else {
            Refinement::Exhausted
        };
        assert_ne!(*report.claim(), full(verified(success_checks, other)));
    }
}

/// `replay.input_bytes` is the caller's on both composite entries: an S1
/// limit above the default refuses `LimitAboveReader` under the default and
/// settles once the caller raises the bound.
#[trace("TC-907", "FR-358-AC-3")]
#[test]
fn tc_907_a_raised_replay_input_bound_admits_what_the_default_refuses() {
    let unit = unit();
    let claim = unit.claim("f", EqualityOperator::Equal, unit.covering());
    let mut wire = unit.wire("f", &claim, vec![]);
    let above = fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES * 2;
    wire.stage_limits.insert("s1.input_bytes".to_owned(), above);
    let raised = ReplayLimits::default().with_input_bytes(above);
    let evidence = || falsified(unit.q(1, &[2]), unit.q(1, &[3]), outcome(false, 4));
    let refused = |refusal: &ReplayRefusal| matches!(refusal, ReplayRefusal::LimitAboveReader(_));

    let report = replay_composite_parity_with_input(
        wire.fixture_copy(),
        unit.claim("f", EqualityOperator::Equal, unit.covering()),
        evidence(),
        ReplayLimits::default(),
    );
    assert!(matches!(report.result(),
        CompositeParityResult::Refused(refusal) if refused(refusal)));
    let report =
        replay_composite_parity_with_input(
            wire.fixture_copy(),
            unit.claim("f", EqualityOperator::Equal, unit.covering()),
            evidence(),
            raised,
        );
    assert!(matches!(
        report.result(),
        CompositeParityResult::Agrees { .. }
    ));

    let proved = verified(4, Refinement::Exhausted);
    let report = settle_verified_shadow_with_input(
        wire.fixture_copy(),
        unit.claim("f", EqualityOperator::Equal, unit.covering()),
        proved,
        ReplayLimits::default(),
    );
    assert!(matches!(report.result(),
        VerifiedShadowResult::Refused(refusal) if refused(refusal)));
    let report = settle_verified_shadow_with_input(wire, claim, proved, raised);
    assert!(matches!(
        report.result(),
        VerifiedShadowResult::Proved { .. }
    ));
}

/// FR-358 step 6, an integer literal operand: unwrapped (an `Integer` peer)
/// it is an inline literal with the singleton `range`; wrapped in a
/// `numeric.narrow` application (a bounded peer) the operand is that
/// application, a graph child with the empty `bounds`.
#[trace("TC-907", "FR-358-AC-3")]
#[test]
fn tc_907_an_integer_literal_operand_is_inline_unless_the_checker_narrows_it() {
    use crate::execute::parity_identity::Domain;
    let unit = unit();
    let fixture = FixtureContext::new();

    let claim = unit.claim("k", EqualityOperator::Equal, vec![]);
    let (_, compiled, site, ctx) = prepared(&unit, "k", &claim, &fixture);
    let preimage = parity_preimage(&compiled, &site, &claim, &ctx).unwrap();
    assert_eq!(
        preimage.arguments[1].identity,
        OperandIdentity::InlineLiteral
    );
    let Domain::Range(range) = &preimage.arguments[1].domain else {
        panic!("an inline literal has a range domain");
    };
    assert_eq!(
        *range,
        filament_exact::IntegerInterval::construct(
            fixture_integer_value(3_i128),
            fixture_integer_value(3_i128),
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("fixture interval is admissible")
    );

    let claim = unit.claim("m", EqualityOperator::Equal, vec![]);
    let (_, compiled, site, ctx) = prepared(&unit, "m", &claim, &fixture);
    let preimage = parity_preimage(&compiled, &site, &claim, &ctx).unwrap();
    let OperandIdentity::GraphChild(ref narrow) = preimage.arguments[1].identity else {
        panic!("a narrowed literal is a graph child");
    };
    assert_ne!(narrow.clone(), unit.parameter("m", 0));
    assert!(matches!(&preimage.arguments[1].domain, Domain::Bounds(_)));
}

/// FR-358-AC-9 (TC-907): `replay_composite_parity` refuses a request whose
/// replay target is not `function` as `replay` does, naming itself.
#[trace("TC-907", "FR-358-AC-9")]
#[test]
fn tc_907_the_composite_entry_refuses_a_non_function_target() {
    let unit = unit();
    for (target, pointer) in super::non_function_targets() {
        let claim = unit.claim("f", EqualityOperator::Equal, unit.covering());
        let mut wire = unit.wire("f", &claim, vec![]);
        wire.replay_target = target
            .try_into()
            .expect("the fixture replay target is external");
        wire.invocation = None;
        wire.observation = None;
        wire.source_invocation = None;
        let (left, right) = (unit.q(1, &[2]), unit.q(1, &[3]));
        let report = replay_composite_parity_with_input(
            wire,
            claim,
            falsified(left, right, outcome(false, 4)),
            ReplayLimits::default(),
        );
        let CompositeParityResult::Refused(refusal) = report.result() else {
            panic!("expected a refusal: {:?}", report.result());
        };
        super::assert_wrong_target(refusal, fsl_replay_base::target::ReplayEntry::ReplayCompositeParity, pointer);
    }
}

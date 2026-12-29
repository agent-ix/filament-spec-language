// SPDX-License-Identifier: AGPL-3.0-or-later
//! EN-5 stationary survival from a checked, closed source layer.

use super::*;
use crate::exact_probabilistic::{
    build_stationary_recurrence, BudgetedProductError, ProbEdge, ProbKey, ProbStateId,
    StationaryBuild,
};
use filament_exact::{
    evaluate_rational_arithmetic, order_numbers, Bounds, Integer, OrderedOperands,
    OrderingOperator, RationalArithmetic,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_replay::stationary_probability_certificate::{self as certificate, StationarySubject};

pub(super) fn unsupported(claim: fsl_replay::ClaimRef<'_>) -> EngineReport {
    unsupported_graph_failure(
        &ExactProbabilityGraphError::UnsupportedClaimForm,
        Some(claim),
    )
    .unwrap_or_else(|| not_yet(NOT_YET))
}

fn horizon(claim: fsl_replay::ClaimRef<'_>) -> Option<u64> {
    match &claim.form() {
        ProbForm::Probability {
            event: Event::Formula { horizon, .. },
            ..
        } => Some(*horizon),
        _ => None,
    }
}

// The two ordered actions must have equal shares and identical full
// distributions. Never admit an action on the basis of its name alone.
fn transfer(
    edges: &[ProbEdge],
    fault: ProbStateId,
    exec: &ItemExec<'_>,
) -> Result<Option<Rational>, Fail> {
    let [a, b, c, d] = edges else {
        return Ok(None);
    };
    // Canonical transition order need not keep all draws for one action
    // adjacent. Pair a second draw of the same identity, keeping the source
    // array untouched for evidence and any subsequent diagnostic.
    let (b, c, d) = if a.action == b.action {
        (b, c, d)
    } else if a.action == c.action {
        (c, b, d)
    } else {
        (d, b, c)
    };
    let (Some(first), Some(second)) = (&a.action, &c.action) else {
        return Ok(None);
    };
    if first == second || a.action != b.action || c.action != d.action {
        return Ok(None);
    }
    let mut healthy = None;
    let mut failed = None;
    let (c, d) = if a.to == c.to { (c, d) } else { (d, c) };
    for (left, right) in [(a, c), (b, d)] {
        let (Some(left_draw), Some(right_draw)) = (&left.draw, &right.draw) else {
            return Ok(None);
        };
        if left.to != right.to
            || !fsl_eval::simulation::model::same_values(left_draw, right_draw)
            || left.probability != right.probability
            || left.probability.numerator().is_negative()
            || left.probability.denominator().magnitude_bits() > 64
        {
            return Ok(None);
        }
        let dest = if left.to == fault {
            &mut failed
        } else {
            &mut healthy
        };
        if dest.replace(&left.probability).is_some() {
            return Ok(None);
        }
    }
    let (Some(survive), Some(fail)) = (healthy, failed) else {
        return Ok(None);
    };
    let add = |left, right| {
        exec.finish(evaluate_rational_arithmetic(
            RationalArithmetic::Add(left, right),
            None,
            exec.bounds(),
        ))
    };
    if add(survive, fail)? != rational(1, 2, exec.bounds()).map_err(|stop| exec.fail(stop))? {
        return Ok(None);
    }
    let base = add(survive, survive)?;
    // The studied normalization and cross-cancellation template is specific
    // to this source-derived pair. Other rational powers remain unqualified.
    Ok((base == survival(exec.bounds()).map_err(|stop| exec.fail(stop))?).then_some(base))
}

fn rational(
    numerator: i64,
    denominator: i64,
    bounds: &Bounds,
) -> Result<Rational, filament_exact::Stop> {
    Rational::from_parts(
        &Integer::from(numerator),
        &Integer::from(denominator),
        bounds,
    )
}

fn survival(bounds: &Bounds) -> Result<Rational, filament_exact::Stop> {
    rational(9_999_999, 10_000_000, bounds)
}

fn power(base: &Rational, n: u64, exec: &ItemExec<'_>) -> Result<Rational, Fail> {
    exec.poll().map_err(Fail::Stopped)?;
    exec.kernel(base.pow(&Integer::from(n), exec.bounds()))
}

#[implements("FR-741-AC-12", "FR-741-AC-18")]
pub(super) fn build<'a>(
    cx: &ProductCx<'a>,
    request: ProductRequest<'a>,
    candidate: Option<&mut candidate::CandidateBudget<'_, '_>>,
    exec: &'a ItemExec<'a>,
    accounting: &mut accounting::Capture,
) -> Step<StationaryBuild> {
    let Some(candidate) = candidate else {
        return stop(unsupported(cx.claim));
    };
    let request = accounting::product(accounting, request);
    match build_stationary_recurrence(
        request,
        candidate.identity,
        exec,
        cx.cancel,
        candidate::NativeProbabilityOperations,
    ) {
        Ok(other) => Ok(other),
        Err(BudgetedProductError::Product(error)) => stop(build_refusal(error, cx.subject(), exec)),
        Err(BudgetedProductError::Key(error)) => stop(document_failure_at_claim(
            candidate::key_refusal(&exec.ctx(), *error),
            cx.subject(),
            cx.claim,
            exec,
        )),
    }
}

#[implements("FR-741-AC-12", "FR-741-AC-18")]
pub(super) fn run<'a>(
    cx: &ProductCx<'a>,
    request: ProductRequest<'a>,
    selection: en5::ExactSelection,
    mut candidate: Option<&mut candidate::CandidateBudget<'_, '_>>,
    exec: &'a ItemExec<'a>,
    accounting: &mut accounting::Capture,
    construction: Option<super::super::AnalyzePhaseInterval<'_>>,
    through_answer: Option<super::super::AnalyzePhaseInterval<'_>>,
) -> EngineReport {
    let Some(n) = horizon(cx.claim) else {
        return unsupported(cx.claim);
    };
    let failure = |error| document_failure_at_claim(error, cx.subject(), cx.claim, exec);
    let Some(identity) = candidate.as_ref().map(|candidate| candidate.identity) else {
        return unsupported(cx.claim);
    };
    let copy_request = || {
        let proof_bounds = request
            .subject
            .proof_bounds
            .iter()
            .map(|bound| bound.checked_copy(exec.bounds(), exec.storage()))
            .collect::<Result<Vec<_>, _>>()?;
        Ok::<_, filament_exact::Stop>(ProductRequest {
            subject: fsl_eval::model_subject::ModelSubject {
                simulation: request.subject.simulation.clone(),
                proof_bounds,
            },
            claim: request.claim,
            limits: request.limits,
        })
    };
    let supplied = selection
        .check
        .as_ref()
        .map(|bytes| (bytes.as_bytes(), copy_request()));
    let expanded = (selection.evidence == en5::ExactEvidence::Expanded).then(copy_request);
    let layer = match build(cx, request, candidate.as_deref_mut(), exec, accounting) {
        Ok(layer) => layer,
        Err(report) => return *report,
    };
    let (edges, fault, initially_false, root, monitor) = match layer {
        StationaryBuild::Layer {
            edges,
            fault,
            initially_false,
            root,
            monitor,
        } => (edges, fault, initially_false, root, monitor),
        StationaryBuild::StateLimit => return max_states_limit(&cx.limits, cx.subject(), exec),
        StationaryBuild::Undefined(path, monitor) => {
            return undefined::run(
                cx.simulation.clone(),
                cx.claim,
                path,
                monitor,
                &cx.limits,
                cx.cancel,
                cx.subject(),
                cx.tamper_witness,
                exec,
                accounting,
            );
        }
        StationaryBuild::Unsupported => return unsupported(cx.claim),
    };
    let base = match fault {
        Some(id) if n > 0 => match transfer(&edges, id, exec) {
            Ok(Some(base)) => base,
            Ok(None) => return unsupported(cx.claim),
            Err(error) => return failure(candidate::arithmetic_error(error)),
        },
        None if n == 0 || initially_false => match exec.kernel(rational(1, 1, exec.bounds())) {
            Ok(one) => one,
            Err(error) => return failure(candidate::arithmetic_error(error)),
        },
        _ => return unsupported(cx.claim),
    };
    drop(construction);
    let solving = super::super::AnalyzePhase::ExactRationalSolve.begin(cx.phases);
    let max_bits = accounting::rational_bits(accounting, cx.limits.max_rational_bits);
    let minimum_bits = base
        .denominator()
        .magnitude_bits()
        .saturating_sub(1)
        .saturating_mul(n)
        .saturating_add(1);
    if !initially_false && minimum_bits > max_bits {
        return rational_bits_limit(&cx.limits, cx.subject(), exec);
    }
    let solved = if initially_false {
        exec.kernel(rational(0, 1, exec.bounds()))
    } else {
        power(&base, n, exec)
    };
    let value = match solved {
        Ok(value) => value,
        Err(error) => return failure(candidate::arithmetic_error(error)),
    };
    if value.max_part_bits() > max_bits {
        return rational_bits_limit(&cx.limits, cx.subject(), exec);
    }
    let ProbForm::Probability { bound, .. } = &cx.claim.form() else {
        return unsupported(cx.claim);
    };
    let (operator, limit) = match bound {
        Bound::AtLeast(bound) => (OrderingOperator::GreaterOrEqual, bound),
        Bound::AtMost(bound) => (OrderingOperator::LessOrEqual, bound),
    };
    let satisfies = exec.finish(order_numbers(
        operator,
        OrderedOperands::Rationals(&value, limit),
        exec.bounds(),
    ));
    let holds = match satisfies {
        Ok(holds) => holds,
        Err(error) => return failure(candidate::arithmetic_error(error)),
    };
    drop(solving);
    drop(through_answer);
    let writing = (selection.evidence == en5::ExactEvidence::Stationary).then_some((
        root,
        monitor,
        &value,
        &base,
        initially_false,
    ));
    let evidence = if writing.is_some() || expanded.is_some() || supplied.is_some() {
        Some(evidence(
            cx,
            identity,
            n,
            (&value, holds),
            writing,
            expanded,
            supplied,
            accounting,
        ))
    } else {
        None
    };
    computed_probability(value, holds, evidence, cx)
}

type Writing<'a> = (
    Box<ProbKey>,
    Option<PropertyMonitor>,
    &'a Rational,
    &'a Rational,
    bool,
);

type EvidenceRequest<'a> = Result<ProductRequest<'a>, filament_exact::Stop>;

fn evidence<'a>(
    cx: &ProductCx<'a>,
    limits: IdentityLimits,
    horizon: u64,
    computed: (&Rational, bool),
    writing: Option<Writing<'_>>,
    expanded: Option<EvidenceRequest<'a>>,
    supplied: Option<(&[u8], EvidenceRequest<'a>)>,
    accounting: &mut accounting::Capture,
) -> fsl_replay::StationaryEvidence {
    let mut result = fsl_replay::StationaryEvidence {
        written: None,
        write_failure: None,
        checked: None,
        initial_binding: None,
    };
    let Ok(item) = crate::engine_kernel::claim_identity::claim_identity(cx.claim) else {
        result.write_failure =
            (writing.is_some() || expanded.is_some()).then_some("claim-identity");
        result.checked = supplied
            .is_some()
            .then_some(rejected("malformed", "identity"));
        return result;
    };
    if let Some((root, monitor, value, base, initially_false)) = writing {
        let _phase = super::super::AnalyzePhase::ExactEvidence.begin(cx.phases);
        let terminal_base = (horizon == 0 || initially_false).then(|| survival(cx.exec.bounds()));
        let survival = match terminal_base.as_ref() {
            None => Some(base),
            Some(Ok(value)) => Some(value),
            Some(Err(_)) => None,
        };
        if let (Some((root, _)), Some(survival)) =
            (certificate_root(cx, &root, monitor, cx.exec), survival)
        {
            let subject = StationarySubject {
                identity: &item,
                root: &root,
                horizon,
                initially_holds: !initially_false,
                survival,
            };
            match certificate::write(
                &subject,
                value,
                cx.limits
                    .document
                    .bytes
                    .min(cx.limits.document.storage_bytes),
                cx.exec.bounds(),
                cx.exec.storage(),
            ) {
                Ok(document) => result.written = Some(document),
                Err(_) => result.write_failure = Some("evidence-writing-stopped"),
            }
        } else {
            result.write_failure = Some("product-key");
        }
    }
    if let Some(request) = expanded {
        let _phase = super::super::AnalyzePhase::ExactEvidence.begin(cx.phases);
        match request
            .ok()
            .and_then(|request| write_expanded(cx, request, &item, computed.0, accounting))
        {
            Some(document) => result.written = Some(document),
            None => result.write_failure = Some("evidence-writing-stopped"),
        }
    }
    if let Some((bytes, request)) = supplied {
        let _phase = super::super::AnalyzePhase::IndependentChecking.begin(cx.phases);
        result.checked = Some(match request {
            Ok(request) => check_supplied(
                cx,
                request,
                limits,
                &item,
                horizon,
                bytes,
                computed,
                &mut result.initial_binding,
            ),
            Err(_) => fsl_replay::StationaryEvidenceCheck::Incomplete,
        });
    }
    result
}

/// Use the existing bounded product certificate producer without invoking an
/// independent checker or constructing a compact recurrence document.
#[implements("FSpec-FR-412-AC-50")]
fn write_expanded<'a>(
    cx: &ProductCx<'a>,
    request: ProductRequest<'a>,
    identity: &fsl_package_base::ObligationIdentity,
    computed: &Rational,
    accounting: &mut accounting::Capture,
) -> Option<serde_json::Value> {
    let shape = Shape::of(cx).ok()?;
    let limits = shape.document_limits;
    let mut candidate = candidate::CandidateBudget::new(shape.candidate_limits?, cx.exec);
    let (ProbBuild::Built(product), monitor) =
        build_product(cx, request, Some(&mut candidate), cx.exec, accounting).ok()?
    else {
        return None;
    };
    let built = Built {
        product,
        lower_product: None,
        monitor,
    };
    let (prepared, monitor) = prepare(cx, &shape, None, built).ok()?;
    let solution = solve(cx, &shape, &prepared, cx.exec, accounting, None).ok()?;
    let Some(ExtRational::Finite(root)) = solution.values.get(prepared.first_start.index()) else {
        return None;
    };
    if solution.interval.is_some() || &**root != computed {
        return None;
    }
    let model = ModelSystem::new(cx.simulation.clone(), &mut cx.exec.ctx_mut()).ok()?;
    let bindings = claim_subject::claim_bindings(&model, cx.claim, cx.exec).ok()?;
    let binding = match bindings.as_slice() {
        [] => None,
        [binding] => Some(&binding.reference),
        _ => return None,
    };
    let monitor = qualified_monitor(cx, shape.bounded_formula?, monitor?, binding).ok()?;
    let rows = bounded_certificate_of(
        &prepared.product,
        binding,
        &solution.values,
        &monitor,
        fsl_replay::ProbabilityDocumentIoLimits {
            bytes: limits.bytes,
            storage_bytes: limits.storage_bytes,
        },
        cx.cancel,
        Some(&mut candidate),
        cx.exec,
    )
    .ok()?;
    let document = proof_document::bounded_proof_document(
        &model,
        cx.claim,
        identity,
        &prepared.product,
        &monitor,
        binding,
        &rows,
        limits,
        cx.exec,
    )
    .ok()?;
    let bytes = write_probability_proof_document(&document, limits, cx.cancel).ok()?;
    serde_json::from_slice(&bytes).ok()
}

fn rejected(rule: &'static str, member: &'static str) -> fsl_replay::StationaryEvidenceCheck {
    fsl_replay::StationaryEvidenceCheck::Rejected {
        rule,
        at: fsl_replay::StationaryEvidenceLocus::Member { member },
    }
}

fn certificate_root(
    cx: &ProductCx<'_>,
    root: &ProbKey,
    monitor: Option<PropertyMonitor>,
    exec: &ItemExec<'_>,
) -> Option<(ProbabilityProductKey, Option<ObjectReference>)> {
    let ProbForm::Probability {
        event: Event::Formula { formula, .. },
        ..
    } = cx.claim.form()
    else {
        return None;
    };
    let model = ModelSystem::new(cx.simulation.clone(), &mut exec.ctx_mut()).ok()?;
    let bindings = claim_subject::claim_bindings(&model, cx.claim, exec).ok()?;
    let binding = match (root.binding.as_ref(), bindings.as_slice()) {
        (None, []) => None,
        (Some(key), [binding]) if key == &binding.instance => Some(&binding.reference),
        _ => return None,
    };
    let monitor = qualified_monitor(cx, formula, monitor?, binding).ok()?;
    let key = bounded_product_key(
        root,
        binding,
        &monitor,
        fsl_replay::ProbabilityDocumentIoLimits {
            bytes: cx.limits.document.bytes,
            storage_bytes: cx.limits.document.storage_bytes,
        },
        cx.cancel,
    )
    .ok()?;
    Some((key, binding.cloned()))
}

fn check_supplied(
    cx: &ProductCx<'_>,
    request: ProductRequest<'_>,
    limits: IdentityLimits,
    identity: &fsl_package_base::ObligationIdentity,
    horizon: u64,
    bytes: &[u8],
    computed: (&Rational, bool),
    initial_binding: &mut Option<ObjectReference>,
) -> fsl_replay::StationaryEvidenceCheck {
    use certificate::StationaryCertificateError::{Bytes, Inequality, Malformed, Stopped};
    use fsl_replay::StationaryEvidenceCheck::{Accepted, Incomplete, Rejected};

    let mut values = *cx.exec.bounds().limits();
    values.integer_bits = values.integer_bits.min(cx.limits.max_rational_bits);
    let bounds = fsl_replay_spine::route::route_bounds(values, cx.cancel);
    let storage_bytes = cx.limits.document.storage_bytes;
    let context = fsl_replay_spine::route::route_ctx(
        &bounds,
        filament_eval::StorageLimits {
            builder_bytes: storage_bytes,
            pending_bytes: storage_bytes,
        },
    );
    let exec = ItemExec::new(context, cx.limits.max_state_edge_visits);
    let layer = build_stationary_recurrence(
        request,
        limits,
        &exec,
        cx.cancel,
        candidate::NativeProbabilityOperations,
    );
    let (root, monitor, edges, fault, initially_false) = match layer {
        Ok(StationaryBuild::Layer {
            root,
            monitor,
            edges,
            fault,
            initially_false,
        }) => (root, monitor, edges, fault, initially_false),
        Ok(StationaryBuild::Unsupported) => return rejected("malformed", "objective"),
        _ => return Incomplete,
    };
    let Some((root, binding)) = certificate_root(cx, &root, monitor, &exec) else {
        return Incomplete;
    };
    if u64::try_from(bytes.len())
        .ok()
        .is_some_and(|length| length <= cx.limits.document.bytes.min(storage_bytes))
        && is_expanded_evidence(bytes)
    {
        let checked = check_expanded(cx, &exec, identity, &root, bytes, computed);
        if checked == Accepted {
            *initial_binding = binding;
        }
        return checked;
    }
    let survival = match fault {
        Some(fault) => {
            // The source layer has admitted both distributions and the full
            // healthy and failed successors. Derive survival from its
            // admitted edges, independently of the producer's transfer.
            let Ok(zero) = rational(0, 1, &bounds) else {
                return Incomplete;
            };
            let total = edges
                .iter()
                .filter(|edge| edge.to != fault)
                .try_fold(zero, |sum, edge| {
                    match evaluate_rational_arithmetic(
                        RationalArithmetic::Add(&sum, &edge.probability),
                        None,
                        &bounds,
                    ) {
                        filament_exact::Outcome::Completed(value) => Ok(value),
                        filament_exact::Outcome::Stopped(stop) => Err(stop),
                    }
                });
            match total {
                Ok(survival) => survival,
                Err(_) => return Incomplete,
            }
        }
        None if initially_false || horizon == 0 => match survival(&bounds) {
            Ok(survival) => survival,
            Err(_) => return Incomplete,
        },
        None => return rejected("malformed", "objective"),
    };
    let source = StationarySubject {
        identity,
        root: &root,
        horizon,
        initially_holds: !initially_false,
        survival: &survival,
    };
    match certificate::check(
        bytes,
        &source,
        cx.limits.document.bytes,
        &bounds,
        exec.storage(),
    ) {
        Ok(root) if root == *computed.0 => {
            let ProbForm::Probability { bound, .. } = &cx.claim.form() else {
                return Incomplete;
            };
            let (operator, limit) = match bound {
                Bound::AtLeast(bound) => (OrderingOperator::GreaterOrEqual, bound),
                Bound::AtMost(bound) => (OrderingOperator::LessOrEqual, bound),
            };
            match order_numbers(operator, OrderedOperands::Rationals(&root, limit), &bounds) {
                filament_exact::Outcome::Completed(verdict) if verdict == computed.1 => {}
                _ => return Incomplete,
            }
            *initial_binding = binding;
            Accepted
        }
        Ok(_) => Incomplete,
        Err(Malformed(member)) => rejected("malformed", member),
        Err(Inequality) => Rejected {
            rule: "inequality-fails",
            at: fsl_replay::StationaryEvidenceLocus::Product {
                product_key: certificate::root_text(&root),
            },
        },
        Err(Bytes | Stopped(_)) => Incomplete,
    }
}

fn is_expanded_evidence(bytes: &[u8]) -> bool {
    #[derive(serde::Deserialize)]
    struct Profile<'a> {
        profile: &'a str,
    }
    #[derive(serde::Deserialize)]
    struct Header<'a> {
        #[serde(borrow)]
        objective: Profile<'a>,
    }
    serde_json::from_slice::<Header<'_>>(bytes).is_ok_and(|header| {
        header.objective.profile == "filament.probability-objective/reachability/v1"
    })
}

/// Verify the ordinary expanded exact rows through their existing independent
/// checker. The checker tests the threshold after verifying the whole graph.
#[implements("FSpec-FR-412-AC-50")]
fn check_expanded(
    cx: &ProductCx<'_>,
    exec: &ItemExec<'_>,
    identity: &fsl_package_base::ObligationIdentity,
    initial: &ProbabilityProductKey,
    bytes: &[u8],
    computed: (&Rational, bool),
) -> fsl_replay::StationaryEvidenceCheck {
    use fsl_replay::{
        ProbabilityCertificateLocus as Locus, ProbabilityCertificateRule as Rule,
        StationaryEvidenceCheck::{Accepted, Incomplete, Rejected},
    };

    let Some(Ok(checker)) = check_subject(&cx.simulation, exec) else {
        return Incomplete;
    };
    let limits = ProbabilityDocumentLimits::for_exact(&cx.limits);
    // This exact-profile read selects the expanded carrier and gives the
    // precise root row when the checker finds a verified threshold miss.
    let document = match fsl_replay::read_probability_proof_document(bytes, limits, cx.cancel) {
        Ok(document) => document,
        Err(error) => return expanded_document_refusal(error),
    };
    if document.document().cyclic_dtmc
        || document.document().reward.is_some()
        || document.document().timed.is_some()
        || document.document().event.is_some()
    {
        return rejected("malformed", "objective");
    }
    let checked = checker.check_document_as(
        cx.claims,
        identity,
        bytes,
        fsl_replay::CertificateRole::Claim,
        limits,
        cx.cancel,
    );
    match checked {
        Ok(ExactProbabilityCertificateCheck::Accepted(value))
            if computed.1 && value.value() == computed.0 =>
        {
            Accepted
        }
        Ok(ExactProbabilityCertificateCheck::Rejected(rejection)) => {
            if rejection.rule == Rule::ThresholdMissed
                && !computed.1
                && matches!(&rejection.at, Locus::ProductState(key) if key == initial)
                && document
                    .document()
                    .values
                    .iter()
                    .any(|row| &row.state == initial && &row.value == computed.0)
            {
                return Accepted;
            }
            let rule = match rejection.rule {
                Rule::Malformed => "malformed",
                Rule::InequalityFails => "inequality-fails",
                Rule::ThresholdMissed => "threshold-missed",
                Rule::RankMissing => "rank-missing",
                Rule::RankBroken => "rank-broken",
            };
            let at = match rejection.at {
                Locus::Member(member) => fsl_replay::StationaryEvidenceLocus::Member { member },
                Locus::ProductState(key) => fsl_replay::StationaryEvidenceLocus::Product {
                    product_key: certificate::root_text(&key),
                },
                Locus::ProductPart { .. } => return rejected("malformed", "objective"),
            };
            Rejected { rule, at }
        }
        Err(error) => expanded_document_refusal(error),
        _ => Incomplete,
    }
}

fn expanded_document_refusal(
    error: ProbabilityDocumentError,
) -> fsl_replay::StationaryEvidenceCheck {
    match error {
        ProbabilityDocumentError::MalformedMember(member)
        | ProbabilityDocumentError::MissingMember(member) => rejected("malformed", member),
        ProbabilityDocumentError::IdentityMismatch => rejected("malformed", "identity"),
        ProbabilityDocumentError::ObjectiveMismatch
        | ProbabilityDocumentError::OptimizationMismatch => rejected("malformed", "objective"),
        ProbabilityDocumentError::Malformed
        | ProbabilityDocumentError::Noncanonical
        | ProbabilityDocumentError::MissingMemberAt { .. }
        | ProbabilityDocumentError::UnknownMember { .. }
        | ProbabilityDocumentError::Unsupported => rejected("malformed", "objective"),
        _ => fsl_replay::StationaryEvidenceCheck::Incomplete,
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::exact_probabilistic::{ExactProbLimits, ItemBounds};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-741-AC-19")]
    fn stationary_power_matches_exact_components_across_the_ladder() {
        let bounds = ItemBounds::new(&ExactProbLimits::default(), &Cancel::new());
        let item = bounds.exec();
        let base = survival(item.bounds()).expect("base");
        for n in [0_u64, 1, 10, 100, 300, 1000] {
            let expected = base
                .pow(&Integer::from(n), item.bounds())
                .expect("reference power");
            assert_eq!(power(&base, n, &item).expect("stationary power"), expected);
        }
    }

    #[test]
    #[trace("FR-203-AC-41")]
    fn stationary_power_respects_the_item_cancellation() {
        let cancel = Cancel::new();
        let bounds = ItemBounds::new(&ExactProbLimits::default(), &cancel);
        let item = bounds.exec();
        let base = survival(item.bounds()).expect("base");
        cancel.cancel(filament_exact::CancelCause::Requested);
        assert!(matches!(power(&base, 1000, &item), Err(Fail::Stopped(_))));
    }
}

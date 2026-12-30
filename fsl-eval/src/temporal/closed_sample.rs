// SPDX-License-Identifier: AGPL-3.0-or-later
//! TL execution for a checked closed origin over one admitted sample.

use filament_checked::model::temporal::{
    Activation, CheckedInterval, CheckedTemporalClause, FormulaNode, TemporalProfile, UnaryTemporal,
};
use filament_semantic_value::bound::TemporalUpper;
use tl_mltl::discrete::{
    evaluate_at, AdvanceInput, AtomCell, DiscreteEvaluationError, DiscreteEvaluationLimits,
    DiscreteEvaluationPossibilities, DiscreteEvaluationStop, DiscreteEvaluationStopLimit,
    DistanceMode, ExecutionBindingIdentity, ExecutionError, ExecutionHost, ExecutionLimits,
    ExecutionRegistryIdentity, ExecutionState, ExecutionStream, HostStop, PlanPreparationError,
    PreparationError, PreparationLimits, PreparedPlan, StorageReservation,
};
use tl_syntax::formula::discrete::{
    AtomSlotIdentity, DiscreteAtomSlot, DiscreteExtent, DiscreteGraphInput, DiscreteGraphLimits,
    DiscreteInterval, DiscreteNode, DiscreteNodeKind, PreparedFormulaIdentity,
    PreparedSubformulaIdentity, DISCRETE_GRAPH_V1,
};
use tl_syntax::{Interval, NodeId, NodeKind, PropositionId, SemanticProfile};

use crate::context::EvalContext;

use super::engine::{self, PositionReader, PositionStop, Stop, Tri};
use super::{TemporalLetters, TemporalOutcome, TemporalPosition, TemporalRefusal, TemporalTrace};

#[cfg(feature = "test-support")]
std::thread_local! {
    static TL_PROBE: std::cell::RefCell<Option<(bool, ClosedSampleProbe)>> =
        const { std::cell::RefCell::new(None) };
}

/// Observations made at the existing TL evaluation boundary during a test.
#[cfg(feature = "test-support")]
#[derive(Debug, Default)]
pub struct ClosedSampleProbe {
    /// Attempts to enter the bounded evaluator for an admitted Boolean atom.
    pub attempts: usize,
    /// The original typed fault the ordinary caller receives, if any.
    pub fault: Option<filament_semantic_value::catalog::InternalFault>,
}

/// Count TL evaluation attempts and optionally disconnect them during a test.
#[cfg(feature = "test-support")]
pub fn with_closed_sample_tl_probe<R>(
    disconnect: bool,
    call: impl FnOnce() -> R,
) -> (R, ClosedSampleProbe) {
    struct Restore(Option<(bool, ClosedSampleProbe)>);
    impl Drop for Restore {
        fn drop(&mut self) {
            TL_PROBE.replace(self.0.take());
        }
    }
    let _restore = Restore(TL_PROBE.replace(Some((disconnect, ClosedSampleProbe::default()))));
    let result = call();
    (result, TL_PROBE.take().expect("the probe is installed").1)
}

/// Lower a checked bounded unary temporal operator for production and comparison.
pub fn lower_bounded_unary(
    operator: UnaryTemporal,
    interval: Interval,
    operand: NodeId,
) -> NodeKind {
    match operator {
        UnaryTemporal::Eventually => NodeKind::Future { interval, operand },
        UnaryTemporal::Always => NodeKind::Globally { interval, operand },
        UnaryTemporal::Once => NodeKind::Once { interval, operand },
        UnaryTemporal::Historically => NodeKind::Historically { interval, operand },
    }
}

/// Evaluate the closed one-sample producer. `None` means the request is
/// outside this producer's class, before any observation is read.
pub fn evaluate_closed_sample_origin(
    clause: &CheckedTemporalClause,
    trace: TemporalTrace,
    letters: &mut impl TemporalLetters,
    ctx: &mut EvalContext<'_>,
) -> Option<Result<TemporalOutcome, TemporalRefusal>> {
    if !matches!(trace, TemporalTrace::Finite { len: 1 })
        || clause.profile() != TemporalProfile::EventPositionFalseExtension
        || clause.activation() != Activation::Origin
        || !clause.captures().is_empty()
        || !clause.fairness().is_empty()
        || !clause.aggregates().is_empty()
        || !matches!(clause.over().1, filament_exact::ValueType::Composite(_))
    {
        return None;
    }
    let formula = clause.formula();
    if formula.nodes().len() != 2 {
        return None;
    }
    let Some(FormulaNode::Unary {
        operator: UnaryTemporal::Eventually,
        interval: Some(CheckedInterval::Steps(interval)),
        operand,
    }) = formula.nodes().get(formula.root().index())
    else {
        return None;
    };
    if interval.lower() != 0
        || !matches!(interval.upper(), TemporalUpper::Finite(0))
        || !matches!(
            formula.nodes().get(operand.index()),
            Some(FormulaNode::Holds)
        )
    {
        return None;
    }
    let at = TemporalPosition::new(0);
    let read = PositionReader {
        formula,
        atoms: &[operand.index()],
        guarded: false,
        captured: filament_checked::model::temporal::CaptureSite::Never,
        deferred: &[],
    };
    let result = (|| {
        let letter = read.read(letters, at, at, ctx)?;
        match letter.stop {
            Some(PositionStop::Undefined(cause)) => return Ok(TemporalOutcome::Undefined(cause)),
            Some(PositionStop::Refused(at)) => return Err(Stop::ConditionRefused(at)),
            Some(PositionStop::PopulationRefused(at, refusal)) => {
                return Err(Stop::PopulationRefused(at, refusal));
            }
            None => {}
        }
        if let Some(insufficient) = letter.insufficient {
            return Ok(TemporalOutcome::InsufficientData(insufficient));
        }
        let atom = match letter.atoms.as_slice() {
            [(_, Tri::True)] => true,
            [(_, Tri::False)] => false,
            _ => {
                return Err(Stop::Fault(super::plan::fault(
                    "closed-sample-has-one-reading",
                )))
            }
        };
        if evaluate_sample(atom, ctx)? {
            Ok(TemporalOutcome::Holds)
        } else {
            Ok(TemporalOutcome::Violated { at })
        }
    })();
    #[cfg(feature = "test-support")]
    if let Err(Stop::Fault(fault)) = &result {
        TL_PROBE.with_borrow_mut(|probe| {
            if let Some((_, observed)) = probe {
                observed.fault = Some(fault.clone());
            }
        });
    }
    Some(engine::settle(result))
}

/// Project a bounded TL syntax node into the prepared discrete graph.
pub fn discrete_kind(kind: NodeKind) -> DiscreteNodeKind {
    use DiscreteNodeKind as D;
    match kind {
        NodeKind::False => D::False,
        NodeKind::True => D::True,
        NodeKind::Proposition { proposition } => D::Atom {
            slot: u64::from(proposition.0),
        },
        NodeKind::Not { operand } => D::Not {
            operand: u64::from(operand.0),
        },
        NodeKind::And { left, right } => D::And {
            left: u64::from(left.0),
            right: u64::from(right.0),
        },
        NodeKind::Or { left, right } => D::Or {
            left: u64::from(left.0),
            right: u64::from(right.0),
        },
        NodeKind::Implies { left, right } => D::Implies {
            left: u64::from(left.0),
            right: u64::from(right.0),
        },
        NodeKind::Equivalent { left, right } => D::Equivalent {
            left: u64::from(left.0),
            right: u64::from(right.0),
        },
        NodeKind::Future { interval, operand } => D::Future {
            interval: discrete_interval(interval),
            operand: u64::from(operand.0),
        },
        NodeKind::Globally { interval, operand } => D::Globally {
            interval: discrete_interval(interval),
            operand: u64::from(operand.0),
        },
        NodeKind::Until {
            interval,
            left,
            right,
        } => D::Until {
            interval: discrete_interval(interval),
            left: u64::from(left.0),
            right: u64::from(right.0),
        },
        NodeKind::Release {
            interval,
            left,
            right,
        } => D::Release {
            interval: discrete_interval(interval),
            left: u64::from(left.0),
            right: u64::from(right.0),
        },
        NodeKind::Once { interval, operand } => D::Once {
            interval: discrete_interval(interval),
            operand: u64::from(operand.0),
        },
        NodeKind::Historically { interval, operand } => D::Historically {
            interval: discrete_interval(interval),
            operand: u64::from(operand.0),
        },
        NodeKind::StrongPrevious { operand } => D::StrongPrevious {
            operand: u64::from(operand.0),
        },
        NodeKind::Since {
            interval,
            left,
            right,
        } => D::Since {
            interval: discrete_interval(interval),
            left: u64::from(left.0),
            right: u64::from(right.0),
        },
        NodeKind::Triggered {
            interval,
            left,
            right,
        } => D::Triggered {
            interval: discrete_interval(interval),
            left: u64::from(left.0),
            right: u64::from(right.0),
        },
    }
}

/// Project a closed TL interval to the prepared discrete graph.
pub fn discrete_interval(interval: Interval) -> DiscreteInterval {
    DiscreteInterval {
        start: u64::from(interval.start()),
        end: Some(u64::from(interval.end())),
    }
}

struct SampleHost<'a, 'ctx> {
    ctx: &'a mut EvalContext<'ctx>,
    atom: bool,
    stopped: Option<Stop>,
}

// A single copied row index and anchor plus the two-node graph walks:
// one leaf per visited/slot set and traversal vectors of at most two entries.
// TL includes evaluation rows, memo and evidence in its own leases.
const EVALUATION_SETUP_BYTES: u64 = 1024;

fn allocation(requested: usize) -> Stop {
    Stop::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested })
}

fn storage(ctx: &EvalContext<'_>, bytes: u64) -> Result<filament_exact::StorageLease, Stop> {
    use super::visit::Kernel;
    ctx.builder()
        .reserve(bytes)
        .map_err(|stop| match super::visit::kernel(ctx, stop) {
            Kernel::Record(stop) => stop.into(),
            Kernel::Allocation(requested) => allocation(requested),
            Kernel::Refused => super::plan::fault("closed-sample-tl-storage").into(),
        })
}

impl SampleHost<'_, '_> {
    fn failure(&mut self, at: &'static str) -> Stop {
        self.stopped
            .take()
            .unwrap_or_else(|| super::plan::fault(at).into())
    }
}

impl ExecutionHost for SampleHost<'_, '_> {
    type Payload = ();

    fn poll_cancel(&mut self) -> Result<(), HostStop<()>> {
        super::visit::poll(self.ctx).map_err(|stop| {
            self.stopped = Some(stop.into());
            HostStop::Cancelled(())
        })
    }

    fn charge_work(&mut self, _units: u64) -> Result<(), HostStop<()>> {
        // TL bounds its own work. It does not inherit the old evaluator's
        // dispatch charges, but it always observes the caller's cancellation.
        self.poll_cancel()
    }

    fn reserve_storage(&mut self, bytes: u64) -> Result<StorageReservation, HostStop<()>> {
        let mut lease = storage(self.ctx, bytes).map_err(|stop| {
            self.stopped = Some(stop);
            HostStop::Storage(())
        })?;
        let mut held = bytes;
        Ok(StorageReservation::new(bytes, move |released| {
            held -= released;
            let _ = lease.resize(held);
        }))
    }

    fn position_available(&mut self, position: u64) -> Result<bool, HostStop<()>> {
        Ok(position == 0)
    }

    fn read_atom(
        &mut self,
        position: u64,
        slot: AtomSlotIdentity,
    ) -> Result<AtomCell, HostStop<()>> {
        if position == 0 && slot.value() == 0 {
            Ok(AtomCell::Known(self.atom))
        } else {
            Err(HostStop::ReadFailure(()))
        }
    }
}

fn evaluate_sample(atom: bool, ctx: &mut EvalContext<'_>) -> Result<bool, Stop> {
    // These are local ceilings for an exact two-node graph and one known
    // sample. Actual storage is reserved against the original caller budget.
    const MAX_WORK: u64 = 64;
    const MAX_BYTES: u64 = 4096;
    let extent = DiscreteExtent::Closed { last: 0 };
    let nodes = [
        DiscreteNode {
            occurrence_index: 0,
            subformula: PreparedSubformulaIdentity::new(0),
            kind: DiscreteNodeKind::Atom { slot: 0 },
        },
        DiscreteNode {
            occurrence_index: 1,
            subformula: PreparedSubformulaIdentity::new(1),
            kind: discrete_kind(lower_bounded_unary(
                UnaryTemporal::Eventually,
                Interval::new(0, 0).expect("equal temporal bounds are ordered"),
                NodeId(0),
            )),
        },
    ];
    let slots = [DiscreteAtomSlot::from_proposition(
        AtomSlotIdentity::new(0),
        PropositionId(0),
    )];
    let mut host = SampleHost {
        ctx,
        atom,
        stopped: None,
    };
    let plan = PreparedPlan::prepare(
        DiscreteGraphInput {
            edition: DISCRETE_GRAPH_V1,
            profile: SemanticProfile::ClosedTraceV1.as_str(),
            extent,
            root: 1,
            prepared_formula: PreparedFormulaIdentity::new(1),
            nodes: &nodes,
            atom_slots: &slots,
        },
        ExecutionRegistryIdentity::new(1),
        PreparationLimits {
            graph: DiscreteGraphLimits {
                max_nodes: 2,
                max_atom_slots: 1,
                max_work: MAX_WORK,
            },
            max_work: MAX_WORK,
            max_plan_bytes: MAX_BYTES,
        },
        &mut host,
    )
    .map_err(|error| match error {
        PlanPreparationError::Invalid(PreparationError::AllocationFailure { requested_bytes }) => {
            allocation(usize::try_from(requested_bytes).unwrap_or(usize::MAX))
        }
        _ => host.failure("closed-sample-tl-plan"),
    })?;
    let property = plan.property();
    let mut state = ExecutionState::new(
        property,
        ExecutionBindingIdentity::new(1),
        ExecutionStream {
            extent,
            origin: 0,
            cutoff: None,
            active: true,
        },
        ExecutionLimits {
            max_carried_positions: 1,
            max_storage_bytes: MAX_BYTES,
        },
        &mut host,
    )
    .map_err(|error| match error {
        ExecutionError::AllocationFailure { requested_bytes } => {
            allocation(usize::try_from(requested_bytes).unwrap_or(usize::MAX))
        }
        _ => host.failure("closed-sample-tl-state"),
    })?;
    state
        .advance(
            property,
            AdvanceInput {
                cursor: 0,
                position: 0,
                progressed: true,
                counted_edge: false,
                active: true,
                closes_loop: false,
                loop_start: None,
            },
            &mut host,
        )
        .map_err(|_| host.failure("closed-sample-tl-advance"))?;
    let _setup = storage(host.ctx, EVALUATION_SETUP_BYTES)?;
    #[cfg(feature = "test-support")]
    if TL_PROBE.with_borrow_mut(|probe| {
        let Some((disconnect, observed)) = probe else {
            return false;
        };
        observed.attempts += 1;
        *disconnect
    }) {
        return Err(super::plan::fault("closed-sample-tl-unavailable").into());
    }
    let batch = evaluate_at(
        property,
        &state,
        0,
        DistanceMode::Position,
        DiscreteEvaluationLimits {
            max_diagnostic_polls: MAX_WORK,
            max_work: MAX_WORK,
            max_completions: 1,
            max_scratch_bytes: MAX_BYTES,
        },
        &mut host,
    )
    .map_err(|error| match error {
        DiscreteEvaluationError::Allocation => allocation(usize::MAX),
        _ => host.failure("closed-sample-tl-evaluation"),
    })?;
    if let Some((_, _, stop)) = batch.stopped_at {
        return Err(match stop {
            DiscreteEvaluationStop::Host(_) => host.failure("closed-sample-tl-evaluation-host"),
            DiscreteEvaluationStop::Limit(DiscreteEvaluationStopLimit::Allocation) => {
                allocation(usize::MAX)
            }
            DiscreteEvaluationStop::Limit(_) => host.failure("closed-sample-tl-evaluation-ceiling"),
        });
    }
    super::visit::poll(host.ctx)?;
    match batch.completed.as_slice() {
        [result] if result.position == 0 => match result.possibilities {
            DiscreteEvaluationPossibilities::True => Ok(true),
            DiscreteEvaluationPossibilities::False => Ok(false),
            DiscreteEvaluationPossibilities::Both => {
                Err(super::plan::fault("closed-sample-cannot-be-pending").into())
            }
            DiscreteEvaluationPossibilities::NoFairCompletion => {
                Err(super::plan::fault("closed-sample-has-no-fairness-premises").into())
            }
        },
        _ => Err(super::plan::fault("closed-sample-must-complete-once").into()),
    }
}

#[cfg(test)]
mod tests {
    use filament_eval::StorageLimits;
    use fsl_foundation::stop_record::StopCause;

    use crate::context::StorageSettings;

    use super::{evaluate_sample, EvalContext, Stop, EVALUATION_SETUP_BYTES};

    #[test]
    fn closed_sample_setup_uses_the_original_builder_storage() {
        let bounds = crate::temporal::testing::bounds();
        let limit = EVALUATION_SETUP_BYTES - 1;
        let mut ctx = EvalContext::route_root(
            &bounds,
            StorageLimits {
                builder_bytes: limit,
                ..StorageLimits::default()
            },
            StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        );
        let Err(Stop::Incomplete(stop)) = evaluate_sample(true, &mut ctx) else {
            panic!("the original storage owner refuses the setup");
        };
        assert_eq!(stop.cause, StopCause::StorageLimit);
        assert_eq!(stop.setting, Some("storage.builder_bytes"));
        assert_eq!(stop.bound, Some(limit));
        assert!(matches!(
            stop.needed.map(|needed| needed.amount),
            Some(filament_exact::Needed::Exact(bytes)) if bytes >= EVALUATION_SETUP_BYTES
        ));
        assert_eq!(ctx.builder().live(), 0);
    }
}

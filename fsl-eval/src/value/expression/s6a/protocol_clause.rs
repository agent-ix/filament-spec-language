// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-107 and FR-115: `ProtocolClause`'s S6a/evaluation half
//! ([`super::ReferenceEvaluation`]), mirroring `family.rs`'s own
//! `ValueFunctionFamily` half (ADR-012 §2: one marker type implements both
//! halves, split across crates by the orphan rule -- see that module's own
//! doc for why the impl lives here).

use fsl_foundation::diagnostic::Code;
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;
use std::collections::BTreeMap;

use crate::context::EvalContext;
use filament_checked::model::observation::Observation;
use filament_checked::model::state_clause::CheckedStateClause;
use filament_checked::CheckedGraph;
use filament_eval::SessionLimits;
use filament_eval::{EvalOutcome, FamilyOutcome, FamilyResult};
use filament_exact::{NodeKey, Outcome, Value};
use filament_semantic_value::admission::AdmissionRecord;
use filament_semantic_value::catalog::{CatalogCode, InternalFault};
use filament_semantic_value::location::ExpressionLocation as Location;
use fsl_semantics::check::ProtocolClauseFamily;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::observation::{
    AdmissionFailure, AdmittedInvocation, FrameVerdict, FrameWitness,
};

use super::super::causes::ProtocolClauseFrameRefusal;
use super::super::population::CheckedBounds;
use super::separation::Trail;

/// What one `ProtocolClause` S6a call evaluates: a state clause over its
/// admitted observations (FR-107), or an operation frame over one admitted
/// invocation (FR-115).
pub(crate) enum ProtocolClauseInput<'a> {
    /// A state clause (FR-107).
    Clause {
        /// The exact declaration selected by name. Node keys are structural,
        /// so distinct declarations may share one key.
        declaration: Option<&'a CheckedStateClause>,
        /// The clause's own observation: `current` for an invariant, `post`
        /// for a postcondition, and also the environment a precondition's
        /// non-`pre(..)` reads observe (FR-104: a precondition's own
        /// observation is `pre`, so for a precondition this is the same
        /// environment as `pre`; admission gives both, and this module
        /// always reads `pre` there, never re-deriving one from the other).
        current: &'a ObjectEnvironment,
        /// The pre observation's object environment, when admission gave
        /// one (every precondition and postcondition; `None` for an
        /// invariant).
        pre: Option<&'a ObjectEnvironment>,
        /// The `self`/`result`/parameter bindings in the clause's slot
        /// order; taken by the one call.
        bindings: Option<Vec<Value>>,
    },
    /// An operation frame (FR-115): the invocation FR-106's checks 1 and 3
    /// to 10 admitted, which check 11 runs over.
    Frame(&'a AdmittedInvocation<'a>),
}

/// `ProtocolClauseFamily`'s real evaluation environment (FR-107, FR-115):
/// the checked graph the key resolves against and what the call evaluates.
pub(crate) struct ProtocolClauseEnv<'a> {
    pub(crate) graph: &'a CheckedGraph,
    types: Option<&'a filament_semantic_value::declaration::TypeEnvironment>,
    clocks: &'a fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
    pub(crate) input: ProtocolClauseInput<'a>,
    /// The last hook call's `Evaluation.location` (FR-090-OQ-3 ruling, as
    /// `family::EvaluationEnv` records it).
    pub(crate) location: Option<Location>,
    pub(crate) losses: Vec<filament_semantic_value::loss::LocatedLoss>,
    /// The last hook call's stop record, recorded alongside its location;
    /// `None` when the call completed.
    pub(crate) stop: Option<Box<filament_eval::StopRecord>>,
    /// FR-115: the evaluated frame witness of the last frame call that
    /// found a change outside the frame. Set exactly when that call's
    /// outcome is `Completed(false)`.
    pub(crate) witness: Option<Box<FrameWitness>>,
    /// FR-265: a state clause's trail, given before the call and holding
    /// what the call recorded after it; `None` for a frame.
    pub(crate) trail: Option<Trail>,
    reference_origins: Vec<super::super::evaluate::ReferenceOrigins>,
    checked_population_bounds: Option<CheckedBounds<'a>>,
    named_sum_observation: Option<super::super::evaluate::NamedSumObservation<'a>>,
    row_field: Option<&'a super::super::RowFieldRead<'a>>,
    reference_bindings: Option<&'a crate::simulation::model::ReferenceBindings>,
    session_limits: SessionLimits,
}

impl<'a> ProtocolClauseEnv<'a> {
    /// A state clause's environment (FR-107).
    pub(crate) fn new(
        package: &'a fsl_package_base::CheckedPackage,
        declaration: Option<&'a CheckedStateClause>,
        current: &'a ObjectEnvironment,
        pre: Option<&'a ObjectEnvironment>,
        bindings: Vec<Value>,
        trail: Trail,
        session_limits: SessionLimits,
    ) -> Self {
        let mut env = Self::with_input(
            package,
            ProtocolClauseInput::Clause {
                declaration,
                current,
                pre,
                bindings: Some(bindings),
            },
        );
        env.trail = Some(trail);
        env.session_limits = session_limits;
        env
    }

    /// An operation frame's environment (FR-115).
    pub(crate) fn frame(
        package: &'a fsl_package_base::CheckedPackage,
        invocation: &'a AdmittedInvocation<'a>,
    ) -> Self {
        Self::with_input(package, ProtocolClauseInput::Frame(invocation))
    }

    fn with_input(
        package: &'a fsl_package_base::CheckedPackage,
        input: ProtocolClauseInput<'a>,
    ) -> Self {
        Self {
            graph: package.checked(),
            types: None,
            clocks: package.clock_declaration_table(),
            input,
            location: None,
            losses: Vec::new(),
            stop: None,
            witness: None,
            trail: None,
            reference_origins: Vec::new(),
            checked_population_bounds: None,
            named_sum_observation: None,
            row_field: None,
            reference_bindings: None,
            session_limits: SessionLimits::default(),
        }
    }

    pub(crate) fn with_row_field(
        mut self,
        row_field: Option<&'a super::super::RowFieldRead<'a>>,
    ) -> Self {
        self.row_field = row_field;
        self
    }

    pub(crate) fn with_reference_bindings(
        mut self,
        bindings: Option<&'a crate::simulation::model::ReferenceBindings>,
    ) -> Self {
        self.reference_bindings = bindings;
        self
    }

    /// Carry the clause invocation's completed preflight to its evaluator.
    #[implements("FR-380-AC-7", "FR-940-AC-86")]
    pub(in super::super) fn with_checked_population_bounds(
        mut self,
        bounds: CheckedBounds<'a>,
    ) -> Self {
        self.checked_population_bounds = Some(bounds);
        self
    }

    /// Explicit receiver and parameter origins already admitted with values.
    pub(crate) fn with_reference_origins(
        mut self,
        origins: Vec<super::super::evaluate::ReferenceOrigins>,
    ) -> Self {
        self.reference_origins = origins;
        self
    }

    pub(in super::super) fn with_named_sum_observation(
        mut self,
        observation: Option<super::super::evaluate::NamedSumObservation<'a>>,
    ) -> Self {
        self.named_sum_observation = observation;
        self
    }

    /// Borrow the admitted model system's data declarations for this invocation.
    #[implements("FR-940-AC-78")]
    pub(crate) fn with_type_environment(
        mut self,
        types: Option<&'a filament_semantic_value::declaration::TypeEnvironment>,
    ) -> Self {
        self.types = types;
        self
    }
}

impl super::ReferenceEvaluation for ProtocolClauseFamily {
    type Observed = Value;
    type Env<'a> = ProtocolClauseEnv<'a>;
    type Key = NodeKey;

    /// FR-107: for a clause input, checks `checked` against the exact state
    /// clause selected by name, then runs that clause's checked body through
    /// the same task-stack machine `Value`'s own hook uses
    /// ([`super::super::evaluate::Machine::with_pre`]), giving it `env`'s pre and
    /// current observations and the clause's own per-read observation map
    /// (`CheckedStateClause::reads`), so a read under `pre(..)` observes
    /// `env.pre` and every other read observes `env.current`.
    ///
    /// FR-115: for a frame input, resolves `checked` against `env.graph`'s
    /// operation frames and runs FR-106's check 11 over the admitted
    /// invocation with that frame's effect, taken from the compiled package
    /// alone. Nothing outside the frame is `Completed(true)`. A change
    /// outside it is `Completed(false)`, a verdict that evaluated, with the
    /// frame witness in `env.witness`: never a refusal, which would settle
    /// the run without its counterexample. An invocation the frame cannot
    /// be evaluated over (a declared delta that disagrees) is the family's
    /// own refusal. Check 11 takes no dispatch (`admit_invocation`'s docs), so
    /// `ctx` is untouched.
    ///
    /// FR-063 seam (mirroring `family.rs`'s own
    /// `ValueFunctionFamily::evaluate` seam exactly, the S6a family kind's
    /// own "one variant per family that implements `ReferenceEvaluation`"
    /// rule, FR-090 lines 44-45): this match's own probe arm below is
    /// `ProtocolClause`'s family growing that same, already-established
    /// per-family seam by one, not a new kind of seam -- registered in
    /// `xtask::seam_probe::checked_in_locations`.
    #[deny(clippy::wildcard_enum_match_arm)]
    #[deny(clippy::match_wildcard_for_single_variants)]
    #[implements("FR-940-AC-78")]
    fn evaluate<'a>(
        checked: &NodeKey,
        env: &mut ProtocolClauseEnv<'a>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<EvalOutcome<Value>, InternalFault> {
        env.location = None;
        env.losses.clear();
        env.witness = None;
        env.stop = None;
        let (declaration, current, pre, bindings) = match &mut env.input {
            ProtocolClauseInput::Clause {
                declaration,
                current,
                pre,
                bindings,
            } => (*declaration, *current, *pre, bindings.take()),
            ProtocolClauseInput::Frame(invocation) => {
                let invocation: &AdmittedInvocation<'_> = invocation;
                let frame = env
                    .graph
                    .operation_frame_by_identity(&checked.clone())
                    .ok_or_else(|| {
                        InternalFault::new("S6a", "checked-identity-not-resolved-by-package")
                    })?;
                let (outcome, witness, bound) = frame_outcome(
                    invocation,
                    frame.operation().declaration().effect(),
                    ctx.bounds(),
                    ctx.builder(),
                )?;
                if let Some(record) = bound {
                    env.stop = Some(Box::new(bound_stop(ctx, record)));
                }
                env.witness = witness;
                return Ok(outcome);
            }
        };
        let clause = declaration
            .filter(|clause| *clause.identity() == *checked)
            .ok_or_else(|| InternalFault::new("S6a", "checked-identity-not-resolved-by-package"))?;
        let Some(bindings) = bindings else {
            return Err(InternalFault::new(
                "S6a",
                "evaluation-environment-arguments-already-consumed",
            ));
        };
        let reads: BTreeMap<Location, Observation> = clause
            .reads()
            .map(|(location, observation)| (location.clone(), observation))
            .collect();
        let trail = env.trail.take().ok_or_else(|| {
            InternalFault::new("S6a", "clause-evaluation-environment-carries-a-trail")
        })?;
        let machine = super::super::evaluate::Machine::with_world(
            super::super::evaluate::World::Checked {
                scope: env.graph.scope(),
                graph: env.graph,
                types: env.types,
            },
            current,
            pre,
            Some(&reads),
            ctx,
            env.graph.dispatch_tables(),
        )
        .with_row_field(env.row_field)
        .with_clock_declarations(env.clocks.clone())
        .with_session_limits(env.session_limits)
        .with_checked_population_bounds(env.checked_population_bounds.take())
        .with_named_sum_observation(env.named_sum_observation)
        .with_reference_origins(std::mem::take(&mut env.reference_origins))
        .with_trail(trail);
        let machine = match env.reference_bindings {
            Some(bindings) => machine.with_reference_bindings(bindings),
            None => machine,
        };
        let (evaluation, trail) =
            machine.run_traced_clause(clause.body().root(), clause.slots(), bindings)?;
        env.trail = Some(trail);
        env.location = evaluation.location;
        env.losses = evaluation.losses;
        env.stop = evaluation.stop;
        match evaluation.outcome {
            FamilyOutcome::Evaluated(outcome) => Ok(EvalOutcome::Kernel(outcome)),
            FamilyOutcome::FamilyEvaluated(result) => Ok(EvalOutcome::Family(result)),
            // FR-063: no arm for the probe variant under `--cfg seam_probe`
            // alone; see `family.rs`'s identical note.
            #[cfg(seam_probe_eval_downstream)]
            FamilyOutcome::__SeamProbe => {
                unreachable!("never constructed outside the probe build")
            }
        }
    }
}

/// The refusal a frame check returns when it reaches one of its own search
/// bounds: no kernel stop exists for one, so the outcome names the bound.
fn bound_refusal(record: &StopRecord) -> EvalOutcome<Value> {
    let mut fields = std::collections::BTreeMap::new();
    if let Some(setting) = record.setting {
        fields.insert("setting", setting.to_owned());
    }
    if let Some(bound) = record.bound {
        fields.insert("bound", bound.to_string());
    }
    if let Some(filament_exact::Needed::Exact(actual)) = record.needed.map(|needed| needed.amount) {
        fields.insert("actual", actual.to_string());
    }
    EvalOutcome::Family(FamilyResult::Refused(Box::new(
        ProtocolClauseFrameRefusal {
            record: AdmissionRecord {
                catalog: CatalogCode::new(Code::StageLimitExceeded.as_str(), "search-limit"),
                fields: fields.into(),
                path: Vec::new(),
                kernel: None,
            },
        },
    )))
}

/// The evaluator's record of `record`'s stop, carrying it as the canonical
/// record of the evaluation.
pub(crate) fn bound_stop(ctx: &EvalContext<'_>, record: StopRecord) -> filament_eval::StopRecord {
    let mut at = ctx.stop_record(None, None);
    at.canonical = Some(record);
    at
}

/// FR-106 check 11 over `invocation` with the frame `effect`, as the S6a
/// outcome: nothing outside the frame is `Completed(true)`, a change outside
/// it `Completed(false)` with its witness, and an invocation the frame cannot
/// be evaluated over the family's own refusal. Both routes' frame forms read
/// their verdict here (FR-940): the source route with the effect of its
/// checked frame, the package route with the effect of the operation its
/// frame node binds. Takes no dispatch.
pub(crate) fn frame_outcome(
    invocation: &AdmittedInvocation<'_>,
    effect: &filament_checked::model::domain_package::OperationEffect,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<
    (
        EvalOutcome<Value>,
        Option<Box<FrameWitness>>,
        Option<StopRecord>,
    ),
    InternalFault,
> {
    let verdict = match invocation.check_frame(effect, bounds, storage) {
        Ok(verdict) => verdict,
        Err(AdmissionFailure::Stopped(stop)) => {
            return Ok((EvalOutcome::Kernel(Outcome::Stopped(stop)), None, None));
        }
        Err(AdmissionFailure::Fault(fault)) => return Err(fault),
        Err(AdmissionFailure::Recorded(record)) => {
            return Ok((bound_refusal(&record), None, Some(record)));
        }
        Err(AdmissionFailure::Refused(_) | AdmissionFailure::Incomplete(_)) => {
            return Err(InternalFault::new("S6a", "admitted-invocation-unreadable"));
        }
    };
    Ok(match verdict {
        FrameVerdict::Holds => (
            EvalOutcome::Kernel(Outcome::Completed(Value::Boolean(true))),
            None,
            None,
        ),
        FrameVerdict::Violation(witness) => (
            EvalOutcome::Kernel(Outcome::Completed(Value::Boolean(false))),
            Some(witness),
            None,
        ),
        FrameVerdict::Refused(record) => (
            EvalOutcome::Family(FamilyResult::Refused(Box::new(
                ProtocolClauseFrameRefusal { record },
            ))),
            None,
            None,
        ),
        FrameVerdict::Stopped(record) => (bound_refusal(&record), None, Some(record)),
    })
}

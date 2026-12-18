// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 "Applications and transition identities": the expansion of one
//! model state. It evaluates the state's invariants, then every application
//! of every object's operations, collecting the successors and the findings.

use filament_checked::key::DeclarationKey;
use filament_exact::{EffectiveId, ObjectReference, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_semantics::model::object_environment::PlacePresences;
use fsl_semantics::model::object_environment::{
    ReferenceOccurrence, ReferenceOriginProjectionError, ReferenceOrigins,
};
use fsl_semantics::model::observation::Observation;
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::implements;
use std::borrow::Cow;
use std::cell::RefCell;
use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use super::footprints::Enforcement;
use super::{
    contracts, frames, Application, ClauseInfo, ModelFinding, ModelSimState, ModelSystem, BROKEN,
    EXHAUSTED,
};
use crate::simulation::expansion::{Expansion, ExpansionLimit, ExpansionStop};

pub(crate) type TypeArcBuilder<'a> = &'a mut dyn FnMut(
    &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
) -> Result<
    std::sync::Arc<filament_exact::ValueType>,
    super::ModelKeyExpansionError,
>;
pub(crate) type StateOriginWritesBuilder<'a> = &'a mut dyn FnMut(
    &mut dyn fsl_foundation::budget::DiagnosticPreparationBudget,
) -> Result<
    std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
    super::ModelKeyExpansionError,
>;

/// Fund original chooser paths/population metadata through the same actual
/// diagnostic owner, whether the chooser belongs to a Walk or stored OVER.
#[implements("FR-226-AC-13")]
pub(super) fn fund_reference_origins(
    system: &ModelSystem<'_>,
    bytes: usize,
    work: u64,
) -> Result<(), ReferenceOriginProjectionError> {
    let accounting = system
        .diagnostic_budget
        .as_ref()
        .ok_or(ReferenceOriginProjectionError::Denied)?;
    let bytes = u64::try_from(bytes).map_err(|_| ReferenceOriginProjectionError::SizeOverflow)?;
    let charged = accounting
        .budget
        .charge(
            filament_exact::Charge::new(filament_exact::ChargePoint::CollectionVisit)
                .work(filament_exact::Integer::from(work)),
        )
        .and_then(|()| accounting.budget.retain(bytes));
    charged.map_err(|failure| {
        let mut stopped = accounting.stopped.lock().expect("diagnostic stop lock");
        if stopped.is_none() {
            *stopped = Some(failure.into());
        }
        ReferenceOriginProjectionError::Denied
    })
}

/// A stop with `cause`.
pub(super) const fn stop(cause: filament_semantic_value::catalog::CatalogCode) -> ExpansionStop {
    ExpansionStop {
        allocation_requested: None,
        cause,
        limit: None,
    }
}

/// `resource_exhausted`/`insufficient-next-charge` naming the budget `limit`
/// that ran out.
pub(super) const fn exhausted(limit: ExpansionLimit) -> ExpansionStop {
    ExpansionStop {
        allocation_requested: None,
        cause: EXHAUSTED,
        limit: Some(limit),
    }
}

/// The candidates one expansion has generated, against its bound
/// (FR-120 "Post-states", ADR-016 G-4).
///
/// This is not an FR-255 allowance and is not `fsl_foundation::budget::Budget`
/// (QSL-3573): it counts the candidates of ONE expansion and starts at zero
/// for each, where the shared `Budget` is cumulative over a whole item; its
/// stop is an [`ExpansionStop`] that the expansion callers settle as an
/// incomplete case (FR-752), not a `LimitExceeded`; and it also carries the
/// request's shared evaluation meter and cancel handle for the lazy visitor.
/// Its bound is the `expansion.max_candidates` the caller's limits give; it
/// adds no limit of its own.
pub(crate) struct CandidateCount {
    used: u64,
    max: Option<u64>,
    cancel: Option<filament_exact::Cancel>,
    /// Original cancellation before lowering a candidate stop to a meter limit.
    pub(crate) cancelled: Option<filament_exact::CancelCause>,
    request_meter: Option<std::sync::Arc<std::sync::Mutex<filament_exact::Meter>>>,
    work_meter: Option<filament_exact::Meter>,
    diagnostic_stop: Option<super::DiagnosticStopSlot>,
}

impl CandidateCount {
    /// A budget of `max` candidates, none used.
    pub(super) const fn new(max: u64) -> Self {
        Self {
            used: 0,
            max: Some(max),
            cancel: None,
            cancelled: None,
            request_meter: None,
            work_meter: None,
            diagnostic_stop: None,
        }
    }

    /// A lazy visitor retains at most one invocation's outcome collection.
    /// Its caller gates invocation work; raw frame/result trials charge
    /// evaluation work and poll cancellation independently of plan work.
    #[implements("FR-226-AC-13")]
    pub(super) fn visiting(
        cancel: Option<&filament_exact::Cancel>,
        system: &ModelSystem<'_>,
    ) -> Self {
        Self {
            used: 0,
            max: system
                .diagnostic_budget
                .as_ref()
                .map(|_| system.limits.max_candidates),
            cancel: system.evaluation_cancel(cancel),
            cancelled: None,
            request_meter: Some(system.shared_meter.clone()),
            work_meter: None,
            diagnostic_stop: system
                .diagnostic_budget
                .as_ref()
                .map(|accounting| accounting.stopped.clone()),
        }
    }

    #[implements("FR-226-AC-13")]
    fn account_trials(&mut self, count: u64) -> Result<(), ExpansionStop> {
        if let Some(meter) = &self.request_meter {
            let result = meter.lock().expect("evaluation meter lock").charge(
                filament_exact::Charge::new(filament_exact::ChargePoint::CollectionVisit)
                    .work(filament_exact::Integer::from(count)),
            );
            result.map_err(|incomplete| self.accounting_stop(incomplete))?;
        }
        if let Some(meter) = &mut self.work_meter {
            let result = meter.charge(
                filament_exact::Charge::new(filament_exact::ChargePoint::ModelCandidate)
                    .work(filament_exact::Integer::from(count)),
            );
            result.map_err(|incomplete| self.accounting_stop(incomplete))?;
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn remember_diagnostic_stop(&self, cause: fsl_foundation::budget::BudgetStop) {
        if let Some(stopped) = &self.diagnostic_stop {
            let mut first = stopped.lock().expect("diagnostic stop lock");
            if first.is_none() {
                *first = Some(cause.into());
            }
        }
    }

    #[implements("FR-226-AC-13", "FR-941-AC-16")]
    fn accounting_stop(&mut self, incomplete: filament_exact::Incomplete) -> ExpansionStop {
        use filament_exact::Cancel;
        use fsl_foundation::budget::BudgetStop;

        let limit = ExpansionLimit::EvaluationMeter(incomplete.limit_kind);
        self.cancelled = self.cancel.as_ref().and_then(Cancel::tripped);
        let cause = match self.cancelled {
            Some(source) => BudgetStop::Cancelled(source),
            None => BudgetStop::Accounting(incomplete),
        };
        self.remember_diagnostic_stop(cause);
        exhausted(limit)
    }

    /// Count one candidate or (candidate, result) pair.
    ///
    /// # Errors
    ///
    /// `resource_exhausted`/`insufficient-next-charge` when the count would
    /// exceed the bound.
    pub(crate) fn charge(&mut self) -> Result<(), ExpansionStop> {
        self.charge_count(1)
    }

    /// Build one argument vector or one tested result under its admission.
    #[implements("FR-120-AC-36")]
    pub(super) fn materialize<T>(
        &mut self,
        build: impl FnOnce() -> Result<T, ExpansionStop>,
    ) -> Result<T, ExpansionStop> {
        self.charge()?;
        build()
    }

    /// The candidates counted so far.
    pub(super) const fn used(&self) -> u64 {
        self.used
    }

    /// Count `count` candidates at once.
    ///
    /// # Errors
    ///
    /// As [`Self::charge`].
    pub(super) fn charge_many(&mut self, count: usize) -> Result<(), ExpansionStop> {
        self.charge_count(u64::try_from(count).unwrap_or(u64::MAX))
    }

    #[implements("FR-226-AC-13")]
    fn charge_count(&mut self, count: u64) -> Result<(), ExpansionStop> {
        self.poll_cancel()?;
        if let Some(max) = self.max.filter(|max| count > max.saturating_sub(self.used)) {
            if self.diagnostic_stop.is_some() {
                self.remember_diagnostic_stop(fsl_foundation::budget::BudgetStop::Limit(
                    fsl_foundation::diagnostic::LimitExceeded::new(
                        fsl_foundation::setting::Setting::ExpansionMaxCandidates,
                        max,
                        u128::from(self.used) + u128::from(count),
                    ),
                ));
            }
            return Err(exhausted(ExpansionLimit::MaxCandidates));
        }
        self.account_trials(count)?;
        self.used = self.used.saturating_add(count);
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn scoped(max: u64, system: &ModelSystem<'_>) -> Self {
        let mut budget = Self::new(max);
        if let Some(diagnostic) = &system.diagnostic_budget {
            budget.work_meter = Some(filament_exact::Meter::clone(&diagnostic.budget.meter()));
            budget.cancel = Some(diagnostic.budget.cancellation_token());
            budget.diagnostic_stop = Some(diagnostic.stopped.clone());
            return budget;
        }
        budget.work_meter = system
            .probability_work
            .as_ref()
            .map(|_| system.fresh_meter());
        budget.cancel = system.probability_cancel.clone();
        budget
    }

    #[implements("FR-226-AC-13", "FR-941-AC-16")]
    fn poll_cancel(&mut self) -> Result<(), ExpansionStop> {
        use filament_exact::{Cancel, LimitKind};
        use fsl_foundation::budget::BudgetStop;
        if !self.cancel.as_ref().is_some_and(Cancel::poll) {
            return Ok(());
        }
        self.cancelled = self.cancel.as_ref().and_then(Cancel::cause);
        if let Some(source) = self.cancelled {
            self.remember_diagnostic_stop(BudgetStop::Cancelled(source));
        }
        Err(exhausted(ExpansionLimit::EvaluationMeter(
            LimitKind::WorkUnits,
        )))
    }
}

/// One object of the expanded state.
pub struct Row {
    /// The declared population supplying this object row.
    pub population: DeclarationKey,
    /// The object's declared key.
    pub key: String,
    /// Its admitted native model reference.
    pub reference: ObjectReference,
    /// The object's most-specific type declaration.
    pub type_key: DeclarationKey,
}

impl Row {
    /// The object's most-specific type.
    pub(super) fn type_id(&self) -> &EffectiveId {
        self.reference.object_type()
    }
}

/// Ordered, unselected clause metadata shared by receivers of one type.
type SelectedCache<'s> = RefCell<BTreeMap<EffectiveId, BTreeMap<DeclarationKey, Rc<Selected<'s>>>>>;

/// The actual typed call accepted by the original recommendations-only
/// precondition branch, before any result or post-state is generated.
pub(crate) struct DiagnosticRecommendation;

/// Consume an original accepted call while its native frame remains borrowed.
/// The caller funds any actual retained data before promoting those originals.
pub(crate) type DiagnosticRecommendationVisitor<'visitor> =
    dyn Fn(DiagnosticRecommendation) -> Result<(), ExpansionStop> + 'visitor;

/// Borrowed native data after the selected postconditions hold, before a
/// successor or result text is allocated. The actual row retains population
/// authority without a receiver-value or membership inference.
pub(crate) struct DiagnosticOutcome<'o> {
    pub(crate) receiver: &'o ObjectReference,
    pub(crate) arguments: &'o [(String, Value)],
    pub(crate) state: &'o ModelState,
    pub(crate) result: Option<&'o Value>,
    pub(crate) result_origins: Option<&'o ReferenceOrigins>,
    pub(crate) transition: &'o ModelTransition,
}

/// Visit an invocation once its preconditions hold. Footprint enumeration
/// can stop at dispatch for this vector and continue to the next vector.
pub(crate) type DispatchVisitor<'s> = dyn Fn(
        &ObjectReference,
        &[(String, Value)],
        &ModelTransition,
    ) -> Result<std::ops::ControlFlow<()>, ExpansionStop>
    + 's;

/// Consume one borrowed native outcome. The caller admits any retained data
/// through its actual diagnostic owner before promoting the original values.
pub(crate) type DiagnosticOutcomeVisitor<'s> =
    dyn for<'o> Fn(DiagnosticOutcome<'o>) -> Result<(), ExpansionStop> + 's;

/// The actual diagnostic owner's construction and adoption of the original
/// native chooser's already-funded raw occurrence storage.
pub(crate) type DiagnosticOriginConstructor<'s> =
    dyn Fn(Vec<ReferenceOccurrence>) -> Result<ReferenceOrigins, ExpansionStop> + 's;

/// The native receiver view constructed from the actual row's admitted P.
/// It uses the same origin/value owner outside a unique value-build loan.
pub(crate) type DiagnosticReceiverOrigin<'owner> =
    dyn Fn(&filament_exact::NodeKey) -> Result<ReferenceOrigins, ExpansionStop> + 'owner;

/// Move a stopped clause's actual cause AND evaluation point before unwinding
/// the native walk. The scalar accounting slot alone cannot carry that point.
pub(crate) type DiagnosticClauseStop<'s> = dyn Fn(
        Result<
            fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>,
            filament_eval::CallFailure,
        >,
    ) -> ExpansionStop
    + 's;

/// Hold the actual current native clause result in the SAME first-stop owner
/// while its ready destination slot is admitted. Success returns that exact
/// owned result so the original conjunction can still suppress it by false.
pub(crate) type DiagnosticClauseStorage<'s> = dyn Fn(
        fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>,
        &mut dyn FnMut() -> Result<(), filament_eval::CallFailure>,
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>,
        filament_eval::CallFailure,
    > + 's;

/// Construction authority for the actual borrowed inputs of the native
/// chooser. These hooks retain original shared backing before a real clone;
/// they grant no independent counters or caller-claimed paid status.
pub(crate) trait DiagnosticValueAdmission:
    fsl_semantics::model::footprint::FootprintBudget
    + fsl_foundation::budget::DiagnosticPreparationBudget
{
    /// Register original shared state backing before the first native clone.
    /// Owned top metadata and actual outgoing handles belong to the copier.
    fn retain_state_inputs(
        &mut self,
        original: &fsl_semantics::model::state::ModelState,
    ) -> Result<(), super::ModelKeyExpansionError>;
    /// Immediate successful ORIGINAL first-generator return, after all mutable
    /// construction. Only newly constructed parent pins/inspection are new.
    fn adopt_constructed_state(
        &mut self,
        original: &fsl_semantics::model::state::ModelState,
        constructed: &fsl_semantics::model::state::ModelState,
    ) -> Result<(), super::ModelKeyExpansionError>;
    /// The original optional-field descriptor factory pays its real copy and
    /// new std Arc under this same budget, then pins that exact output once.
    ///
    fn construct_type_arc(
        &mut self,
        build: TypeArcBuilder<'_>,
    ) -> Result<std::sync::Arc<filament_exact::ValueType>, super::ModelKeyExpansionError>;

    /// Register the actual shared custody roots before the original state
    /// clone. The same request origin/value ledgers retain payload once;
    /// actual copier work/handles remain with the original clone budget.
    /// No root is inferred from state keys.
    fn retain_state_origin_inputs(
        &mut self,
        indices: &fsl_semantics::model::object_environment::ReferenceOriginIndices,
        writes: Option<
            &std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
        >,
    ) -> Result<(), super::ModelKeyExpansionError>;

    /// Validate the SAME original O metadata before copying its outgoing
    /// origin handles. This does not adopt an unknown borrowed product.
    fn validate_origin_environment(
        &mut self,
        environment: &fsl_semantics::model::object_environment::ObjectEnvironment,
    ) -> Result<(), filament_exact::ReservationDenied>;

    /// Immediately consume the original controlled delta factory and pin
    /// its actual new output after validating every borrowed input root.
    fn construct_origin_delta(
        &mut self,
        original: &fsl_semantics::model::object_environment::ReferenceOriginIndices,
        rows: Vec<(
            filament_exact::NodeKey,
            String,
            filament_semantic_value::declaration::FieldRef,
            ReferenceOrigins,
        )>,
    ) -> Result<
        fsl_semantics::model::object_environment::ReferenceOriginIndices,
        filament_exact::ReservationDenied,
    >;

    /// Only the original typed state's funded mask writer supplies this
    /// synchronous build. Its actual returned root is pinned immediately;
    /// known inputs and constructor-paid owned fields are never rebilled.
    ///
    fn construct_state_origin_writes(
        &mut self,
        original: Option<
            &std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
        >,
        build: StateOriginWritesBuilder<'_>,
    ) -> Result<
        std::sync::Arc<fsl_semantics::model::object_environment::ReferenceOriginWrites>,
        super::ModelKeyExpansionError,
    >;

    /// Preserve an original native environment-query failure before unwind.
    fn preserve_environment_failure(
        &mut self,
        original: filament_semantic_value::declaration::EnvironmentFailure,
    ) -> super::ModelKeyExpansionError;

    /// Move the original observation/index/identity preparation error into
    /// the same actual owner before returning the generic key unwind.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn preserve_observation_failure(
        &mut self,
        original: fsl_semantics::model::observation::ObservationPreparationError,
    ) -> super::ModelKeyExpansionError;

    /// Move an original owned Clock codec failure into the SAME first-stop
    /// slot before generic key unwind; no Clone/Eq public carrier is changed.
    fn preserve_clock_identity_failure(
        &mut self,
        original: fsl_semantics::model::clock_reference::identity::IdentityError<
            core::convert::Infallible,
        >,
    ) -> super::ModelKeyExpansionError;

    /// Preserve the actual native impossible-capacity/copy error distinctly
    /// from physical allocation and caller denial.
    fn preserve_identity_copy_failure(
        &mut self,
        original: filament_exact::IdentityCopyError<core::convert::Infallible>,
    ) -> super::ModelKeyExpansionError;
    /// Move the original native parse invariant record into the SAME first
    /// stop, without a generic broken-construction replacement.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn preserve_noncanonical_integer(
        &mut self,
        original: filament_exact::NonCanonicalInteger,
    ) -> super::ModelKeyExpansionError;

    /// Preserve the original native decimal writer bound/overflow record.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn preserve_integer_decimal_failure(
        &mut self,
        original: filament_exact::IntegerDecimalError,
    ) -> super::ModelKeyExpansionError;

    /// Preserve the original universe normalization error before generic unwind.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn preserve_universe_identity_failure(
        &mut self,
        original: fsl_semantics::model::normalize::UniverseIdentityError,
    ) -> super::ModelKeyExpansionError;

    /// Preserve the native empty-object-identity refusal without losing it in None.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn preserve_empty_object_identity(
        &mut self,
        original: filament_exact::EmptyObjectIdentity,
    ) -> super::ModelKeyExpansionError;

    /// The original Clock port preserves the SAME generic native copy owner.
    fn preserve_clock_copy_failure(
        &mut self,
        original: filament_exact::IdentityCopyError<core::convert::Infallible>,
    ) -> super::ModelKeyExpansionError {
        self.preserve_identity_copy_failure(original)
    }

    fn nodes_equal(
        &mut self,
        left: &filament_exact::NodeKey,
        right: &filament_exact::NodeKey,
    ) -> Result<bool, super::ModelKeyExpansionError>;
    fn borrowed_value(&mut self, value: &Value) -> Result<(), super::ModelKeyExpansionError>;
    fn borrowed_type(
        &mut self,
        value_type: &filament_exact::ValueType,
    ) -> Result<(), super::ModelKeyExpansionError>;
    fn borrowed_node(
        &mut self,
        node: &filament_exact::NodeKey,
    ) -> Result<(), super::ModelKeyExpansionError>;
}

/// Actual products retained by the selected package's original paid cache.
pub(crate) type DiagnosticPackageClauses<'prepared> = (
    &'prepared fsl_package_read::BareWorld,
    &'prepared fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
    &'prepared [crate::value::ProjectedClause],
);

pub(crate) type DiagnosticValueBuild<'build> = dyn FnMut(
        &mut filament_exact::Meter,
        filament_eval::SessionLimits,
        &mut dyn DiagnosticValueAdmission,
    ) -> Result<Option<Value>, super::ModelKeyExpansionError>
    + 'build;

pub(crate) type DiagnosticValueConstructor<'owner> = dyn for<'build> Fn(&mut DiagnosticValueBuild<'build>) -> Result<Option<Value>, ExpansionStop>
    + 'owner;

pub(super) trait OriginalOriginFunding {
    fn fund_origin(&self, bytes: usize, work: u64) -> Result<(), ReferenceOriginProjectionError>;
}

impl OriginalOriginFunding for Walk<'_, '_> {
    #[implements("FR-226-AC-13")]
    fn fund_origin(&self, bytes: usize, work: u64) -> Result<(), ReferenceOriginProjectionError> {
        fund_reference_origins(self.system, bytes, work)
    }
}

impl OriginalOriginFunding for ModelSystem<'_> {
    #[implements("FR-226-AC-13")]
    fn fund_origin(&self, bytes: usize, work: u64) -> Result<(), ReferenceOriginProjectionError> {
        fund_reference_origins(self, bytes, work)
    }
}

impl<T: OriginalOriginFunding + ?Sized> OriginalOriginFunding for &T {
    #[implements("FR-226-AC-13")]
    fn fund_origin(&self, bytes: usize, work: u64) -> Result<(), ReferenceOriginProjectionError> {
        (**self).fund_origin(bytes, work)
    }
}

pub(super) struct NativeOriginBudget<'w, T: OriginalOriginFunding + ?Sized>(pub(super) &'w T);

impl<T: OriginalOriginFunding + ?Sized> filament_exact::Reservation for NativeOriginBudget<'_, T> {
    #[implements("FR-226-AC-13")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .fund_origin(bytes, 0)
            .map_err(|_| filament_exact::ReservationDenied)
    }
}

impl<T: OriginalOriginFunding + ?Sized> filament_exact::IntegerDecimalBudget
    for NativeOriginBudget<'_, T>
{
    #[implements("FR-226-AC-13")]
    fn work(&mut self, units: u64) -> Result<(), filament_exact::ReservationDenied> {
        self.0
            .fund_origin(0, units)
            .map_err(|_| filament_exact::ReservationDenied)
    }
}

/// What an expansion reads: the system, the expanded state, its observation
/// and its objects in ascending (population, key) order.
pub(super) struct Walk<'s, 'a> {
    pub(super) result_policy: ResultPolicy,
    pub(super) dispatch_visitor: Option<&'s DispatchVisitor<'s>>,
    pub(super) diagnostic_outcome_visitor: Option<&'s DiagnosticOutcomeVisitor<'s>>,
    pub(super) diagnostic_recommendation_visitor: Option<&'s DiagnosticRecommendationVisitor<'s>>,
    pub(super) diagnostic_origin_constructor: Option<&'s DiagnosticOriginConstructor<'s>>,
    pub(super) diagnostic_value_constructor: Option<&'s DiagnosticValueConstructor<'s>>,
    pub(super) diagnostic_receiver_origin: Option<&'s DiagnosticReceiverOrigin<'s>>,
    pub(super) diagnostic_clause_stop: Option<&'s DiagnosticClauseStop<'s>>,
    pub(super) diagnostic_clause_storage: Option<&'s DiagnosticClauseStorage<'s>>,
    pub(super) diagnostic_points: Option<&'s crate::value::PreparedDiagnosticPoints<'s>>,
    pub(super) diagnostic_selection:
        std::cell::RefCell<Option<crate::value::PreparedDiagnosticSelection<'s, 's>>>,
    pub(super) diagnostic_package_clauses: Option<DiagnosticPackageClauses<'s>>,
    pub(super) diagnostic_stop: Option<&'s super::DiagnosticStopSlot>,
    pub(super) diagnostic_identity:
        Option<filament_semantic_value::identity_limits::IdentityLimits>,
    pub(super) key_policy: Option<&'s dyn super::key_budget::KeyPolicy>,
    pub(super) cancel: Option<filament_exact::Cancel>,
    pub(super) system: &'s ModelSystem<'a>,
    pub(super) state: &'s ModelSimState,
    pub(super) observation: Cow<'s, Observation>,
    pub(super) rows: Vec<Row>,
    pub(super) selected_cache: SelectedCache<'s>,
    /// The footprints each step's clauses are held to, when the expansion
    /// enforces them.
    pub(super) enforcement: Option<&'s Enforcement<'s>>,
    /// Selector maxima from this timed subject's authenticated clock bound.
    pub(super) clock_selectors: Option<&'s super::domain::ClockSelectorMaxima>,
    /// The presence of each guarded clock place at a candidate post-state,
    /// which a postcondition's `present(self.v)` reads (FR-230 "Presence is
    /// derived", FSpec FR-322 `CW-05`); `None` outside a timed expansion.
    pub(super) post_presence: Option<PostPresence<'s>>,
    pub(super) candidate_visitor: Option<&'s dyn CandidateVisitor>,
    /// Timed guard clauses deferred to the timed relation for a native plan
    /// walk; their data and clock predicates are evaluated together there.
    pub(super) omitted_preconditions: Option<BTreeSet<filament_exact::NodeKey>>,
    pub(super) visitor_stopped: std::cell::Cell<bool>,
    /// First original native failure before the cursor returns its internal stop.
    pub(super) plan_candidate_failure: RefCell<Option<super::NativeCandidateError>>,
    pub(super) retained_occurrences: std::cell::RefCell<filament_exact::Integer>,
}

pub(super) trait CandidateVisitor {
    fn event(&self, event: super::NativeCandidateEvent<'_>) -> super::NativeCandidateControl;
}

/// Per-parent physical reservation for output records and their staging
/// vectors. Logical counters are owned by the route and never share this
/// budget.
pub(super) struct SuccessorScratch {
    limit: usize,
    payload_bytes: usize,
    successor_capacity: usize,
    finding_capacity: usize,
    contract_capacity: usize,
    temporary_bytes: usize,
}

impl SuccessorScratch {
    pub(super) const fn new(limit: usize) -> Self {
        Self {
            limit,
            payload_bytes: 0,
            successor_capacity: 0,
            finding_capacity: 0,
            contract_capacity: 0,
            temporary_bytes: 0,
        }
    }

    pub(super) fn push_successor(
        &mut self,
        output: &mut Vec<Applied>,
        applied: Applied,
    ) -> Result<(), ExpansionStop> {
        let payload =
            applied_scratch_bytes(&applied).ok_or_else(|| physical_scratch_stop(usize::MAX))?;
        self.reserve_record(output, payload)?;
        self.payload_bytes = self.payload_bytes.saturating_add(payload);
        self.successor_capacity = output.capacity();
        output.push(applied);
        Ok(())
    }

    pub(super) fn push_finding(
        &mut self,
        output: &mut Vec<ModelFinding>,
        finding: ModelFinding,
    ) -> Result<(), ExpansionStop> {
        let payload =
            finding_scratch_bytes(&finding).ok_or_else(|| physical_scratch_stop(usize::MAX))?;
        self.reserve_record(output, payload)?;
        self.payload_bytes = self.payload_bytes.saturating_add(payload);
        self.finding_capacity = output.capacity();
        output.push(finding);
        Ok(())
    }

    pub(super) fn push_contract(
        &mut self,
        output: &mut Vec<ContractFinding>,
        entry: ContractFinding,
    ) -> Result<(), ExpansionStop> {
        let entry_bytes =
            contract_scratch_bytes(&entry).ok_or_else(|| physical_scratch_stop(usize::MAX))?;
        self.reserve_record(output, entry_bytes)?;
        self.payload_bytes = self.payload_bytes.saturating_add(entry_bytes);
        self.contract_capacity = output.capacity();
        output.push(entry);
        Ok(())
    }

    fn bytes(&self) -> usize {
        self.payload_bytes
            .saturating_add(self.temporary_bytes)
            .saturating_add(
                self.successor_capacity
                    .saturating_mul(std::mem::size_of::<Applied>()),
            )
            .saturating_add(
                self.finding_capacity
                    .saturating_mul(std::mem::size_of::<ModelFinding>()),
            )
            .saturating_add(
                self.contract_capacity
                    .saturating_mul(std::mem::size_of::<ContractFinding>()),
            )
    }

    /// The invariant producer needs its canonical reference order while it
    /// admits findings. Count the index vector in the same envelope for
    /// the whole visit, and use an ordinal tie-break to avoid sort scratch.
    pub(super) fn with_reference_order<T>(
        &mut self,
        rows: &[Row],
        visit: impl FnOnce(&mut Self, &[usize]) -> Result<T, ExpansionStop>,
    ) -> Result<T, ExpansionStop> {
        let mut order = Vec::new();
        let mut required = self.bytes();
        reserve_finish(&mut order, rows.len(), &mut required, self.limit)?;
        let bytes = order.capacity().saturating_mul(std::mem::size_of::<usize>());
        self.temporary_bytes = self.temporary_bytes.saturating_add(bytes);
        order.extend(0..rows.len());
        order.sort_unstable_by(|left, right| {
            rows[*left].reference.cmp(&rows[*right].reference).then_with(|| left.cmp(right))
        });
        let result = visit(self, &order);
        drop(order);
        self.temporary_bytes -= bytes;
        result
    }

    fn reserve_record<T>(&self, output: &mut Vec<T>, payload: usize) -> Result<(), ExpansionStop> {
        let mut required = self.bytes().saturating_add(payload);
        if required > self.limit || required == usize::MAX {
            return Err(physical_scratch_stop(required));
        }
        if output.len() == output.capacity() {
            let next_len = output.len().saturating_add(1);
            let available_slots = (self.limit - required) / std::mem::size_of::<T>().max(1);
            let capacity = next_len
                .saturating_add(next_len.min(16))
                .min(available_slots)
                .max(next_len);
            reserve_finish(output, capacity, &mut required, self.limit)?;
        }
        Ok(())
    }

    /// The old vectors are still alive while the compact output and the
    /// stable contract-order indices are allocated. Reserve those overlapping
    /// capacities before either allocation.
    fn finish(
        self,
        applied: Vec<Applied>,
        mut findings: Vec<ModelFinding>,
        contract: Vec<ContractFinding>,
    ) -> Result<ModelExpansion, ExpansionStop> {
        let mut required = self.bytes();
        let output_count = applied.len();
        let finding_count = findings.len().saturating_add(contract.len());
        let mut successors = Vec::new();
        reserve_finish(&mut successors, output_count, &mut required, self.limit)?;
        reserve_finish(&mut findings, finding_count, &mut required, self.limit)?;
        // The ordinal supplies the stable tie break without an allocating
        // stable sort. Move each record once; output still owns only one
        // copy of its retained payload.
        let mut ordered = Vec::new();
        reserve_finish(&mut ordered, contract.len(), &mut required, self.limit)?;
        ordered.extend(contract.into_iter().enumerate());
        ordered.sort_unstable_by(|(left_index, left), (right_index, right)| {
            contract_finding_order(None, left, right)
                .expect("ordinary finding ordering has no diagnostic admission")
                .then_with(|| left_index.cmp(right_index))
        });
        findings.extend(ordered.into_iter().map(|(_, entry)| entry.finding));
        successors.extend(
            applied
                .into_iter()
                .map(|entry| (entry.transition, entry.state)),
        );
        Ok(Expansion {
            successors,
            findings,
        })
    }
}

/// Count the full new capacity during growth, when the existing allocation
/// and its replacement can coexist. A denial publishes no new vector entry.
fn reserve_finish<T>(
    vector: &mut Vec<T>,
    count: usize,
    required: &mut usize,
    limit: usize,
) -> Result<(), ExpansionStop> {
    if count <= vector.capacity() {
        return Ok(());
    }
    let previous = *required;
    *required = previous.saturating_add(count.saturating_mul(std::mem::size_of::<T>()));
    if *required > limit || *required == usize::MAX {
        return Err(physical_scratch_stop(*required));
    }
    vector
        .try_reserve_exact(count - vector.len())
        .map_err(|_| physical_scratch_stop(*required))?;
    *required = previous.saturating_add(vector.capacity().saturating_mul(std::mem::size_of::<T>()));
    if *required > limit || *required == usize::MAX {
        return Err(physical_scratch_stop(*required));
    }
    Ok(())
}

fn physical_scratch_stop(requested: usize) -> ExpansionStop {
    ExpansionStop::allocation(requested)
}

fn applied_scratch_bytes(applied: &Applied) -> Option<usize> {
    let mut bytes = std::mem::size_of::<Applied>()
        .checked_add(super::retained::transition(&applied.transition))?
        .checked_add(applied.state.retained_bytes()?)?
        .checked_add(super::retained::reference(&applied.receiver))?
        .checked_add(std::mem::size_of::<Vec<Value>>())?
        .checked_add(
            applied
                .arguments
                .capacity()
                .checked_mul(std::mem::size_of::<Value>())?,
        )?;
    for value in &applied.arguments {
        bytes = bytes.checked_add(value.retained_bytes())?;
    }
    if let Some(result) = &applied.result {
        bytes = bytes.checked_add(result.retained_bytes())?;
    }
    Some(bytes)
}

pub(super) fn ordered_successor_scratch_bytes(
    transition: &ModelTransition,
    state: &ModelSimState,
) -> Option<usize> {
    std::mem::size_of::<(ModelTransition, ModelSimState)>()
        .checked_add(super::retained::transition(transition))?
        .checked_add(state.retained_bytes()?)
}

pub(super) fn model_finding_scratch_bytes(finding: &ModelFinding) -> Option<usize> {
    finding_scratch_bytes(finding)
}

fn contract_scratch_bytes(entry: &ContractFinding) -> Option<usize> {
    let mut bytes = std::mem::size_of::<ContractFinding>()
        .checked_add(entry.transition.capacity())?
        .checked_add(entry.candidate.as_ref().map_or(0, Vec::capacity))?
        .checked_add(entry.clause.capacity())?
        .checked_add(finding_scratch_bytes(&entry.finding)?)?;
    if let Some(case) = &entry.case {
        bytes = bytes
            .checked_add(std::mem::size_of::<Box<FindingCase>>())?
            .checked_add(std::mem::size_of_val(case.as_ref()))?
            .checked_add(super::retained::reference(&case.receiver))?
            .checked_add(
                case.arguments
                    .capacity()
                    .checked_mul(std::mem::size_of::<Value>())?,
            )?;
        for value in &case.arguments {
            bytes = bytes.checked_add(value.retained_bytes())?;
        }
        if let Some((state, result)) = &case.post {
            bytes = bytes
                .checked_add(super::retained::model(state))?
                .checked_add(result.as_ref().map_or(0, Value::retained_bytes))?;
        }
    }
    Some(bytes)
}

fn finding_scratch_bytes(finding: &ModelFinding) -> Option<usize> {
    let mut bytes = std::mem::size_of::<ModelFinding>();
    match finding {
        // Protocol-only records own private canonical wire trees. A bounded
        // model producer cannot admit those without their owner's footprint.
        ModelFinding::WeakAccessShape(_) | ModelFinding::WeakAccessDeferred { .. } => return None,
        ModelFinding::WeakAccessShared { location } => {
            bytes = bytes.checked_add(location_scratch_bytes(location)?)?;
        }
        ModelFinding::InvariantViolated {
            clause,
            self_object,
            anchor,
        } => {
            bytes = bytes
                .checked_add(clause.capacity())?
                .checked_add(super::retained::reference(self_object))?
                .checked_add(anchor.name.capacity())?;
        }
        ModelFinding::InvariantUndetermined {
            clause,
            self_object,
            anchor,
            evaluation,
        } => {
            bytes = bytes
                .checked_add(clause.capacity())?
                .checked_add(super::retained::reference(self_object))?
                .checked_add(anchor.name.capacity())?
                .checked_add(clause_outcome_scratch_bytes(evaluation)?)?;
        }
        ModelFinding::ProtocolExpressionUndetermined { node, evaluation } => {
            bytes = bytes
                .checked_add(node.capacity())?
                .checked_add(clause_outcome_scratch_bytes(evaluation)?)?;
        }
        ModelFinding::ContractUndetermined {
            transition,
            candidate,
            clause,
            evaluation,
        } => {
            bytes = bytes
                .checked_add(super::retained::transition(transition))?
                .checked_add(clause.capacity())?
                .checked_add(shared_clause_outcome_scratch_bytes(evaluation)?)?;
            if let Some(key) = candidate {
                bytes = bytes
                    .checked_add(key.as_bytes().len())?
                    .checked_add(crate::simulation::StateKey::storage_layout().size())?
                    .checked_add(6 * std::mem::size_of::<usize>())?;
            }
        }
    }
    Some(bytes)
}

fn shared_clause_outcome_scratch_bytes(outcome: &super::SharedClauseOutcome) -> Option<usize> {
    match &outcome.owner {
        super::ClauseOutcomeOwner::Reading(reading) => clause_outcome_scratch_bytes(reading),
        super::ClauseOutcomeOwner::Conjunction { entries, .. } => {
            let mut bytes = super::retained::arc_allocation(entries.as_ref()).checked_add(
                entries.capacity().checked_mul(std::mem::size_of::<(
                    String,
                    std::sync::Arc<super::ClauseOutcome>,
                )>())?,
            )?;
            for (clause, reading) in entries.iter() {
                bytes = bytes
                    .checked_add(clause.capacity())?
                    .checked_add(clause_outcome_scratch_bytes(reading)?)?;
            }
            Some(bytes)
        }
    }
}

fn clause_outcome_scratch_bytes(outcome: &super::ClauseOutcome) -> Option<usize> {
    use super::ClauseOutcome;
    let base = super::retained::arc_allocation(outcome);
    match outcome {
        ClauseOutcome::KernelUndefined(_)
        | ClauseOutcome::FamilyUndefined(_)
        | ClauseOutcome::FamilyRefused(_)
        | ClauseOutcome::NotBoolean
        | ClauseOutcome::Stopped(_)
        | ClauseOutcome::Allocation { location: None, .. } => Some(base),
        ClauseOutcome::Incomplete(incomplete) => {
            base.checked_add(Value::Integer(incomplete.next_charge.clone()).retained_bytes())
        }
        ClauseOutcome::Allocation {
            location: Some(location),
            ..
        } => {
            use filament_semantic_value::location::ExpressionOwner;
            let name = match &location.origin {
                ExpressionOwner::Body { function, .. }
                | ExpressionOwner::Measure { function, .. } => function.capacity(),
                ExpressionOwner::TypeDeclaration { name } => name.capacity(),
                ExpressionOwner::StateClause { clause, .. } => clause.capacity(),
                ExpressionOwner::ModelOperationClause { operation, .. } => operation.capacity(),
                ExpressionOwner::Expression | ExpressionOwner::ProtocolAttempt { .. } => 0,
            };
            // The private Arc link holds its parent, index, depth and hash.
            base.checked_add(name)?.checked_add(
                location
                    .depth()
                    .checked_mul(8 * std::mem::size_of::<u64>())?,
            )
        }
        // A family cause may retain an opaque native object. A refusal's
        // boxed type may also own arbitrary exact numeric storage. Admit
        // these only when their owners expose a conservative footprint.
        ClauseOutcome::FamilyIncomplete(_) | ClauseOutcome::KernelRefused(_) => None,
    }
}

fn location_scratch_bytes(location: &super::Location) -> Option<usize> {
    use super::Location;
    Some(match location {
        Location::Field { object, field }
        | Location::Membership {
            object,
            population: field,
        } => super::retained::reference(object).checked_add(super::retained::declaration(field))?,
        Location::AnyField { field } | Location::AnyMembership { population: field } => {
            super::retained::declaration(field)
        }
        Location::Protocol(_) => return None,
    })
}
impl<F> CandidateVisitor for std::cell::RefCell<F>
where
    F: for<'event> FnMut(super::NativeCandidateEvent<'event>) -> super::NativeCandidateControl,
{
    fn event(&self, event: super::NativeCandidateEvent<'_>) -> super::NativeCandidateControl {
        (self.borrow_mut())(event)
    }
}

// A control-flow sentinel private to this module: visit_plan_candidates
// recognizes visitor_stopped and never exposes it as a native failure.
const VISITOR_STOP: filament_semantic_value::catalog::CatalogCode =
    filament_semantic_value::catalog::CatalogCode::new("cancelled", "caller-cancelled");

/// Whether an expansion retains the first satisfying result or every result.
#[derive(Clone, Copy, Default)]
pub(super) enum ResultPolicy {
    #[default]
    FirstResult,
    AllResults,
}

/// The presence of each guarded clock place a timed model's post-state
/// holds, which the timed subject derives from it (FR-230 "Presence is
/// derived").
pub(super) type PostPresence<'s> = &'s dyn Fn(&ModelState) -> Result<PlacePresences, ExpansionStop>;

impl<'s, 'a> Walk<'s, 'a> {
    /// Move the point row associated with the actual first undecided native
    /// result. Later clause invocations may refill/select other rows without
    /// changing this original result's table-bound selection.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn hold_diagnostic_selection(
        &self,
        selection: crate::value::PreparedDiagnosticSelection<'s, 's>,
    ) {
        let mut first = self.diagnostic_selection.borrow_mut();
        if first.is_none() {
            *first = Some(selection);
        }
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn discard_diagnostic_selection(&self) {
        self.diagnostic_selection.borrow_mut().take();
        if let Some(points) = self.diagnostic_points {
            points.clear_invocation();
        }
    }

    /// Only the final ORIGINAL conjunction result invokes its actual stop
    /// callback. Restore its captured table row by move, without new lookup,
    /// point reconstruction, clone, refill, storage or cancellation poll.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn stop_diagnostic_clause(
        &self,
        original: fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>,
    ) -> ExpansionStop {
        if let Err(original) = self.restore_diagnostic_selection() {
            return original;
        }
        match self.diagnostic_clause_stop {
            Some(stopped) => stopped(Ok(original)),
            None => stop(BROKEN),
        }
    }

    pub(super) fn restore_diagnostic_selection(&self) -> Result<(), ExpansionStop> {
        if let Some(selection) = self.diagnostic_selection.borrow_mut().take() {
            let Some(accounting) = self.system.diagnostic_budget.as_ref() else {
                return Err(stop(BROKEN));
            };
            if let Err(failed) = selection.restore(&accounting.budget) {
                let _ = self.diagnostic_point_failure(failed);
                return Err(stop(BROKEN));
            }
        }
        Ok(())
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn diagnostic_point_failure(
        &self,
        original: fsl_foundation::diagnostic::DiagnosticFrameError,
    ) -> super::ModelKeyExpansionError {
        use fsl_foundation::budget::DiagnosticStop;
        use fsl_foundation::diagnostic::DiagnosticFrameError;
        self.record_scalar_stop(match original {
            DiagnosticFrameError::Budget(original) => DiagnosticStop::Budget(original),
            DiagnosticFrameError::Allocation { requested } => {
                DiagnosticStop::Allocation { requested }
            }
            DiagnosticFrameError::SizeOverflow => DiagnosticStop::SizeOverflow,
            DiagnosticFrameError::Fault(original) => DiagnosticStop::Fault(original),
        });
        super::ModelKeyExpansionError::Expansion(stop(BROKEN))
    }

    /// Run the original checked operation body over the already funded native
    /// frame and original borrowed O, with this request's actual invocation
    /// meter/session. No evaluator view or observation map is rebuilt.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn operation_clause_diagnostic<O: std::borrow::Borrow<Observation>>(
        &self,
        package: &fsl_package_base::CheckedPackage,
        clause: &filament_checked::model::operation_clause::CheckedOperationClause,
        observations: &fsl_semantics::model::observation::OperationContractObservations<O>,
    ) -> Result<
        fsl_foundation::diagnostic::DiagnosticEvaluation<
            fsl_semantics::model::object_environment::ReferenceOrigins,
        >,
        ExpansionStop,
    > {
        let points = self.diagnostic_points.ok_or_else(|| stop(BROKEN))?;
        points.clear_invocation();
        let frame = super::diagnostic_frames::operation_frame(
            self,
            observations,
            clause.has_result(),
            clause.slots(),
        )?;
        let construct = self
            .diagnostic_value_constructor
            .ok_or_else(|| stop(BROKEN))?;
        let owner = &self
            .system
            .diagnostic_budget
            .as_ref()
            .ok_or_else(|| stop(BROKEN))?
            .budget;
        let identity = self.diagnostic_identity.ok_or_else(|| stop(BROKEN))?;
        let mut frame = Some(frame);
        let mut evaluated = None;
        construct(&mut |meter, session, admission| {
            let frame = frame
                .take()
                .ok_or_else(|| super::ModelKeyExpansionError::Expansion(stop(BROKEN)))?;
            match crate::value::evaluate_operation_contract_frame_with_points_diagnostic(
                package,
                clause,
                observations,
                frame,
                (meter, session, identity),
                owner,
                (points, admission),
            ) {
                Ok(original) => {
                    evaluated = Some(original);
                    Ok(None)
                }
                Err(original) => Err(self.diagnostic_point_failure(original)),
            }
        })?;
        evaluated.ok_or_else(|| stop(BROKEN))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn state_clause_diagnostic<O: std::borrow::Borrow<Observation>>(
        &self,
        package: &fsl_package_base::CheckedPackage,
        clause: &filament_checked::model::state_clause::CheckedStateClause,
        observations: &fsl_semantics::model::observation::AdmittedObservations<O>,
    ) -> Result<
        Result<
            fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>,
            filament_semantic_value::catalog::InternalFault,
        >,
        ExpansionStop,
    > {
        let points = self.diagnostic_points.ok_or_else(|| stop(BROKEN))?;
        points.clear_invocation();
        let skip = 1 + usize::from(clause.binds_result());
        let parameters = clause
            .parameters()
            .get(skip..)
            .ok_or_else(|| stop(BROKEN))?
            .iter()
            .map(|(name, _)| name.as_str());
        let frame = super::diagnostic_frames::state_frame(
            self,
            observations,
            clause.binds_result(),
            clause.slots(),
            parameters,
        )?;
        let construct = self
            .diagnostic_value_constructor
            .ok_or_else(|| stop(BROKEN))?;
        let owner = &self
            .system
            .diagnostic_budget
            .as_ref()
            .ok_or_else(|| stop(BROKEN))?
            .budget;
        let identity = self.diagnostic_identity.ok_or_else(|| stop(BROKEN))?;
        let mut frame = Some(frame);
        let mut evaluated = None;
        construct(&mut |meter, session, admission| {
            let frame = frame
                .take()
                .ok_or_else(|| super::ModelKeyExpansionError::Expansion(stop(BROKEN)))?;
            match crate::value::evaluate_state_clause_frame_with_points_diagnostic(
                package,
                clause,
                observations,
                frame,
                (meter, session, identity),
                owner,
                (points, admission),
            ) {
                Ok(original) => {
                    evaluated = Some(Ok(original));
                    Ok(None)
                }
                Err(fsl_foundation::diagnostic::DiagnosticFrameError::Fault(original)) => {
                    evaluated = Some(Err(original));
                    Ok(None)
                }
                Err(original) => Err(self.diagnostic_point_failure(original)),
            }
        })?;
        evaluated.ok_or_else(|| stop(BROKEN))
    }

    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    pub(super) fn package_state_clause_diagnostic<O: std::borrow::Borrow<Observation>>(
        &self,
        projected: &crate::value::ProjectedClause,
        observations: &fsl_semantics::model::observation::AdmittedObservations<O>,
    ) -> Result<
        Result<
            fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>,
            filament_semantic_value::catalog::InternalFault,
        >,
        ExpansionStop,
    > {
        let points = self.diagnostic_points.ok_or_else(|| stop(BROKEN))?;
        points.clear_invocation();
        use filament_checked::model::observation::Observation as Instant;
        let (world, declarations, _) = self
            .diagnostic_package_clauses
            .ok_or_else(|| stop(BROKEN))?;
        let clause = &projected.clause;
        for (position, (_, slot)) in clause.parameters().iter().enumerate() {
            self.prepare_native_values(&mut |values| {
                let work = values.work(1);
                values.required(work)
            })?;
            if *slot != position {
                return Ok(Err(filament_semantic_value::catalog::InternalFault::new(
                    "FR-940",
                    "state-clause-parameters-take-their-slots-in-order",
                )));
            }
        }
        let binds_result = clause.observation() == Instant::Post
            && clause.parameters().len() > 1
            && observations.result.is_some();
        let skip = 1 + usize::from(binds_result);
        let parameters = clause
            .parameters()
            .get(skip..)
            .ok_or_else(|| stop(BROKEN))?
            .iter()
            .map(|(name, _)| name.as_str());
        let frame = super::diagnostic_frames::state_frame(
            self,
            observations,
            binds_result,
            clause.projection().frame_slots(),
            parameters,
        )?;
        let construct = self
            .diagnostic_value_constructor
            .ok_or_else(|| stop(BROKEN))?;
        let owner = &self
            .system
            .diagnostic_budget
            .as_ref()
            .ok_or_else(|| stop(BROKEN))?
            .budget;
        let identity = self.diagnostic_identity.ok_or_else(|| stop(BROKEN))?;
        let mut frame = Some(frame);
        let mut evaluation = None;
        construct(&mut |meter, session, admission| {
            let frame = frame
                .take()
                .ok_or_else(|| super::ModelKeyExpansionError::Expansion(stop(BROKEN)))?;
            match crate::value::evaluate_prepared_package_state_clause_frame_with_points_diagnostic(
                world,
                declarations,
                projected,
                observations,
                frame,
                (meter, session, identity),
                (owner, points, admission),
            ) {
                Ok(original) => {
                    evaluation = Some(Ok(original));
                    Ok(None)
                }
                Err(fsl_foundation::diagnostic::DiagnosticFrameError::Fault(original)) => {
                    evaluation = Some(Err(original));
                    Ok(None)
                }
                Err(original) => Err(self.diagnostic_point_failure(original)),
            }
        })?;
        evaluation.ok_or_else(|| stop(BROKEN))
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn origin_funding(
        &self,
        bytes: usize,
        work: u64,
    ) -> Result<(), ReferenceOriginProjectionError> {
        fund_reference_origins(self.system, bytes, work)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn origin_failure(error: ReferenceOriginProjectionError) -> ExpansionStop {
        match error {
            ReferenceOriginProjectionError::Denied
            | ReferenceOriginProjectionError::Allocation { .. }
            | ReferenceOriginProjectionError::SizeOverflow => stop(EXHAUSTED),
            ReferenceOriginProjectionError::Unavailable { .. }
            | ReferenceOriginProjectionError::InvalidPrefix { .. } => stop(BROKEN),
        }
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn population_choices<'p>(
        &self,
        populations: impl ExactSizeIterator<Item = &'p DeclarationKey>,
    ) -> Result<Vec<filament_exact::NodeKey>, ExpansionStop> {
        let bytes = populations
            .len()
            .checked_mul(std::mem::size_of::<filament_exact::NodeKey>())
            .ok_or_else(|| stop(EXHAUSTED))?;
        self.origin_funding(bytes, 1)
            .map_err(Self::origin_failure)?;
        let mut choices = Vec::new();
        choices
            .try_reserve_exact(populations.len())
            .map_err(|_| stop(EXHAUSTED))?;
        for population in populations {
            choices.push(self.population_choice(population)?);
        }
        Ok(choices)
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn population_choice(
        &self,
        population: &DeclarationKey,
    ) -> Result<filament_exact::NodeKey, ExpansionStop> {
        population_choice(self.system, population)
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn diagnostic_reference_choices(
        &self,
    ) -> Result<(Vec<ObjectReference>, Vec<filament_exact::NodeKey>), ExpansionStop> {
        let bytes = self
            .rows
            .len()
            .checked_mul(std::mem::size_of::<ObjectReference>())
            .ok_or_else(|| stop(EXHAUSTED))?;
        self.origin_funding(
            bytes,
            u64::try_from(self.rows.len()).map_err(|_| stop(EXHAUSTED))?,
        )
        .map_err(Self::origin_failure)?;
        let populations = self.population_choices(self.rows.iter().map(|row| &row.population))?;
        let mut references = Vec::new();
        references
            .try_reserve_exact(self.rows.len())
            .map_err(|_| stop(EXHAUSTED))?;
        for row in &self.rows {
            references.push(self.reference_choice(&row.reference)?);
        }
        Ok((references, populations))
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn reference_choice(
        &self,
        reference: &ObjectReference,
    ) -> Result<ObjectReference, ExpansionStop> {
        let object_type = reference
            .object_type()
            .try_clone_with(&mut |bytes| self.origin_funding(bytes, 1))
            .map_err(|error| match error {
                filament_exact::IdentityCopyError::Policy(error) => Self::origin_failure(error),
                filament_exact::IdentityCopyError::Allocation { .. }
                | filament_exact::IdentityCopyError::Capacity { .. } => stop(EXHAUSTED),
            })?;
        let object = reference.object().as_str();
        self.origin_funding(
            object.len(),
            u64::try_from(object.len()).map_err(|_| stop(EXHAUSTED))?,
        )
        .map_err(Self::origin_failure)?;
        let mut copied = String::new();
        copied
            .try_reserve_exact(object.len())
            .map_err(|_| stop(EXHAUSTED))?;
        copied.push_str(object);
        let object = filament_exact::ObjectId::new(copied).map_err(|_| stop(BROKEN))?;
        Ok(ObjectReference::new(
            reference.universe().clone(),
            object_type,
            object,
        ))
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn attributed_value_domain(
        &self,
        value_type: &filament_exact::ValueType,
        objects: &[ObjectReference],
        populations: &[filament_exact::NodeKey],
    ) -> Result<Option<super::domain::Domain>, ExpansionStop> {
        let Some(clocks) =
            self.system
                .clock_reference_choices_for(value_type, self.clock_selectors, self)?
        else {
            return Ok(None);
        };
        let fund = |bytes, work| self.origin_funding(bytes, work);
        let references = super::domain::ReferenceDomains::attributed(
            objects,
            populations,
            &clocks.values,
            &clocks.populations,
            &fund,
        )
        .with_tester_quantities(self.system.tester_quantities());
        let bits = match self
            .system
            .max_value_bits
            .load(std::sync::atomic::Ordering::Relaxed)
        {
            0 => None,
            bits => Some(bits),
        };
        super::domain::Domain::of_attributed(
            value_type,
            &references,
            self.system.types,
            &self.system.record_orders,
            bits,
            self.diagnostic_value_constructor
                .ok_or_else(|| stop(BROKEN))?,
            &|cause| self.record_scalar_stop(cause),
        )
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn record_scalar_stop(&self, cause: fsl_foundation::budget::DiagnosticStop) {
        record_scalar_stop(self.system, self.diagnostic_stop, cause)
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn prepare_native_values<T>(
        &self,
        prepare: &mut impl FnMut(
            &mut super::domain::values::Values<'_>,
        ) -> Result<T, super::ModelKeyExpansionError>,
    ) -> Result<T, ExpansionStop> {
        prepare_native_values(
            self.system,
            self.diagnostic_value_constructor
                .ok_or_else(|| stop(BROKEN))?,
            prepare,
        )
    }

    pub(super) fn diagnostic_support_domain(
        &self,
        support: &super::probabilistic::RandomSupport,
    ) -> Result<super::domain::Domain, ExpansionStop> {
        let construct = self
            .diagnostic_value_constructor
            .ok_or_else(|| stop(BROKEN))?;
        super::domain::Domain::listed_with_origins(support, construct, &|cause| {
            self.record_scalar_stop(cause)
        })
    }

    pub(super) fn diagnostic_domain_len(
        &self,
        domain: &super::domain::Domain,
    ) -> Result<u128, ExpansionStop> {
        let construct = self
            .diagnostic_value_constructor
            .ok_or_else(|| stop(BROKEN))?;
        let fund = |bytes, work| self.origin_funding(bytes, work);
        domain.len_with_origins(&fund, construct, &|cause| self.record_scalar_stop(cause))
    }

    pub(super) fn diagnostic_odometer(
        &self,
        domains: &[super::domain::Domain],
    ) -> Result<super::domain::Odometer, ExpansionStop> {
        self.diagnostic_odometer_by(domains.len(), |index| {
            self.diagnostic_domain_len(&domains[index])
        })
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn diagnostic_odometer_by(
        &self,
        count: usize,
        mut radix: impl FnMut(usize) -> Result<u128, ExpansionStop>,
    ) -> Result<super::domain::Odometer, ExpansionStop> {
        let construct = self
            .diagnostic_value_constructor
            .ok_or_else(|| stop(BROKEN))?;
        let record = |cause| self.record_scalar_stop(cause);
        let mut radices = None;
        construct(&mut |meter, _session, budget| {
            let mut admission = super::domain::values::Values {
                meter,
                budget,
                record: &record,
                stopped: None,
            };
            radices = admission.capacity(count);
            if let Some(error) = admission.stopped {
                return Err(error);
            }
            Ok(None)
        })?;
        let mut radices = radices.ok_or_else(|| stop(BROKEN))?;
        for index in 0..count {
            let mut ready = Some(radix(index)?);
            self.prepare_native_values(&mut |admission| {
                let ready = ready
                    .take()
                    .ok_or_else(|| super::ModelKeyExpansionError::Expansion(stop(BROKEN)))?;
                let initialized = admission.push(&mut radices, ready);
                admission.required(initialized)
            })?;
        }
        self.diagnostic_odometer_from_radices(radices)
    }

    pub(super) fn diagnostic_odometer_from_radices(
        &self,
        radices: Vec<u128>,
    ) -> Result<super::domain::Odometer, ExpansionStop> {
        let construct = self
            .diagnostic_value_constructor
            .ok_or_else(|| stop(BROKEN))?;
        let record = |cause| self.record_scalar_stop(cause);
        let mut input = Some(radices);
        let mut odometer = None;
        construct(&mut |meter, _session, budget| {
            let mut admission = super::domain::values::Values {
                meter,
                budget,
                record: &record,
                stopped: None,
            };
            let radices = input
                .take()
                .ok_or_else(|| super::ModelKeyExpansionError::Expansion(stop(BROKEN)))?;
            odometer = super::domain::Odometer::new_funded(radices, &mut admission);
            if let Some(error) = admission.stopped {
                return Err(error);
            }
            Ok(None)
        })?;
        odometer.ok_or_else(|| stop(BROKEN))
    }

    pub(super) fn diagnostic_next_digits(
        &self,
        odometer: &mut super::domain::Odometer,
    ) -> Result<Option<Vec<u128>>, ExpansionStop> {
        let construct = self
            .diagnostic_value_constructor
            .ok_or_else(|| stop(BROKEN))?;
        let record = |cause| self.record_scalar_stop(cause);
        let mut digits = None;
        construct(&mut |meter, _session, budget| {
            let mut admission = super::domain::values::Values {
                meter,
                budget,
                record: &record,
                stopped: None,
            };
            digits = odometer.next_funded(&mut admission);
            if let Some(error) = admission.stopped {
                return Err(error);
            }
            Ok(None)
        })?;
        digits.ok_or_else(|| stop(BROKEN))
    }

    #[implements("FR-226-AC-13")]
    pub(super) fn diagnostic_result_order(
        &self,
        domain: &super::domain::Domain,
        count: usize,
    ) -> Result<Vec<u128>, ExpansionStop> {
        use super::domain::values::Values;
        let construct = self
            .diagnostic_value_constructor
            .ok_or_else(|| stop(BROKEN))?;
        let identity = self.diagnostic_identity.ok_or_else(|| stop(BROKEN))?;
        let record = |cause| self.record_scalar_stop(cause);
        let mut keyed: Vec<(Vec<u8>, u128)> = Vec::new();
        construct(&mut |meter, _session, budget| {
            let mut admission = Values {
                meter,
                budget,
                record: &record,
                stopped: None,
            };
            let prepared = admission.capacity(count);
            if let Some(error) = admission.stopped {
                return Err(error);
            }
            keyed =
                prepared.ok_or_else(|| super::ModelKeyExpansionError::Expansion(stop(BROKEN)))?;
            Ok(None)
        })?;
        for index in 0..count {
            let index = index as u128;
            let (value, _) = self
                .chosen_origins(domain, index)?
                .ok_or_else(|| stop(BROKEN))?;
            let mut encoded = None;
            construct(&mut |meter, _session, budget| {
                let cancel = meter
                    .cancel()
                    .cloned()
                    .ok_or_else(|| super::ModelKeyExpansionError::Expansion(stop(BROKEN)))?;
                let mut admission = Values {
                    meter,
                    budget,
                    record: &record,
                    stopped: None,
                };
                let result = super::encode::bounded::value_bytes(
                    &value,
                    self.system.typing(),
                    identity,
                    &mut super::SingleOwnerRunBudget::new(&mut admission),
                    &cancel,
                );
                if let Some(error) = admission.stopped {
                    return Err(error);
                }
                encoded = Some(result?);
                Ok(None)
            })?;
            let mut ready = Some((encoded.ok_or_else(|| stop(BROKEN))?, index));
            self.prepare_native_values(&mut |admission| {
                let ready = ready
                    .take()
                    .ok_or_else(|| super::ModelKeyExpansionError::Expansion(stop(BROKEN)))?;
                let initialized = admission.push(&mut keyed, ready);
                admission.required(initialized)
            })?;
        }
        let mut ordered = None;
        construct(&mut |meter, _session, budget| {
            let mut admission = Values {
                meter,
                budget,
                record: &record,
                stopped: None,
            };
            let sorted = (|| {
                for at in 1..keyed.len() {
                    let mut next = at;
                    while next != 0 {
                        let mut order = std::cmp::Ordering::Equal;
                        let (mut left, mut right) =
                            (keyed[next - 1].0.iter(), keyed[next].0.iter());
                        loop {
                            admission.work(1)?;
                            match (left.next(), right.next()) {
                                (Some(left), Some(right)) => {
                                    order = left.cmp(right);
                                    if !order.is_eq() {
                                        break;
                                    }
                                }
                                (None, None) => break,
                                (None, Some(_)) => {
                                    order = std::cmp::Ordering::Less;
                                    break;
                                }
                                (Some(_), None) => {
                                    order = std::cmp::Ordering::Greater;
                                    break;
                                }
                            }
                        }
                        if order.is_eq() {
                            admission.work(1)?;
                            order = keyed[next - 1].1.cmp(&keyed[next].1);
                        }
                        if !order.is_gt() {
                            break;
                        }
                        admission.work(1)?;
                        keyed.swap(next - 1, next);
                        next -= 1;
                    }
                }
                let mut order = admission.capacity(count)?;
                for (_, index) in &keyed {
                    admission.work(1)?;
                    admission.push(&mut order, *index)?;
                }
                Some(order)
            })();
            if let Some(error) = admission.stopped {
                return Err(error);
            }
            ordered = sorted;
            Ok(None)
        })?;
        ordered.ok_or_else(|| stop(BROKEN))
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn chosen_origins(
        &self,
        domain: &super::domain::Domain,
        index: u128,
    ) -> Result<Option<(Value, ReferenceOrigins)>, ExpansionStop> {
        let construct_value = self
            .diagnostic_value_constructor
            .ok_or_else(|| stop(BROKEN))?;
        let witness = self.diagnostic_stop.ok_or_else(|| stop(BROKEN))?;
        let record = |cause| {
            if let Err(cause) = self.system.remember_diagnostic_stop(cause) {
                // The immutable entry witness is the same original slot;
                // retain a returned cause even if this private invariant fails.
                let mut first = witness.lock().expect("diagnostic stop lock");
                if first.is_none() {
                    *first = Some(cause);
                }
            }
        };
        let fund = |bytes, work| self.origin_funding(bytes, work);
        let Some((value, references)) = domain.nth_with_origins(
            index,
            &fund,
            construct_value,
            &record,
            &Self::origin_failure,
        )?
        else {
            return Ok(None);
        };
        let construct = self
            .diagnostic_origin_constructor
            .ok_or_else(|| stop(BROKEN))?;
        Ok(Some((value, construct(references)?)))
    }

    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(super) fn attributed_field_domain(
        &self,
        type_key: &DeclarationKey,
        field: &fsl_semantics::model::state::StateField,
        objects: &[ObjectReference],
        populations: &[filament_exact::NodeKey],
    ) -> Result<Option<super::domain::Domain>, ExpansionStop> {
        if self
            .system
            .clock_counts
            .iter()
            .any(|(key, count, min, max)| {
                key == type_key && count.key == field.key && max.is_some_and(|max| max < *min)
            })
        {
            return Ok(Some(super::domain::Domain::Listed(Vec::new())));
        }
        if matches!(&field.value_type, filament_exact::ValueType::Integer) {
            return self.field_domain(type_key, field, objects);
        }
        self.attributed_value_domain(&field.value_type, objects, populations)
    }

    pub(super) fn value_domain(
        &self,
        value_type: &filament_exact::ValueType,
        objects: &[ObjectReference],
    ) -> Result<Option<super::domain::Domain>, ExpansionStop> {
        self.system
            .value_domain_with_clock_selectors(value_type, objects, self.clock_selectors)
    }

    pub(super) fn field_domain(
        &self,
        type_key: &DeclarationKey,
        field: &fsl_semantics::model::state::StateField,
        objects: &[ObjectReference],
    ) -> Result<Option<super::domain::Domain>, ExpansionStop> {
        self.system.field_domain_with_clock_selectors(
            type_key,
            field,
            objects,
            self.clock_selectors,
        )
    }

    pub(super) fn visit(
        &self,
        event: super::NativeCandidateEvent<'_>,
    ) -> Result<super::NativeCandidateControl, ExpansionStop> {
        let Some(visitor) = self.candidate_visitor else {
            return Ok(super::NativeCandidateControl::Continue);
        };
        let beginning = matches!(event, super::NativeCandidateEvent::Begin(_));
        let control = visitor.event(event);
        match control {
            super::NativeCandidateControl::Continue => Ok(control),
            super::NativeCandidateControl::Skip => {
                if beginning {
                    Ok(control)
                } else {
                    Err(stop(BROKEN))
                }
            }
            super::NativeCandidateControl::Stop => {
                self.visitor_stopped.set(true);
                Err(stop(VISITOR_STOP))
            }
        }
    }

    pub(super) fn meter(&self) -> super::EvaluationMeter<'_> {
        let meter = self.system.evaluation_meter();
        match (meter, &self.cancel) {
            (super::EvaluationMeter::Local(meter), Some(cancel)) => {
                super::EvaluationMeter::Local(Box::new((*meter).with_cancel(cancel.clone())))
            }
            (meter, _) => meter,
        }
    }
    /// The references of every object of the state, in row order.
    pub(super) fn references(&self) -> Vec<ObjectReference> {
        self.rows.iter().map(|row| row.reference.clone()).collect()
    }

    /// The `pre` and `post` clauses of `application` at `row` that
    /// `select` admits by their checked identity: every applicable clause
    /// for a model step, the clauses an attempt's `contracts` select for a
    /// protocol attempt (ADR-027 ST-1).
    #[implements("FR-120-AC-2", "FR-120-AC-15")]
    pub(super) fn selected<'c>(
        &'c self,
        row: &Row,
        application: &Application,
        select: impl Fn(filament_exact::NodeKey) -> bool,
    ) -> Selected<'c> {
        let cached = self.unselected(row, application);
        Selected {
            preconditions: cached
                .preconditions
                .iter()
                .copied()
                .filter(|clause| select(clause.identity.clone()))
                .collect(),
            postconditions: cached
                .postconditions
                .iter()
                .copied()
                .filter(|clause| select(clause.identity.clone()))
                .collect(),
            operation_preconditions: Vec::new(),
            operation_postconditions: Vec::new(),
        }
    }

    /// Model steps additionally read their actual operation's contracts.
    #[implements("FR-120-AC-2", "FR-940-AC-85")]
    pub(super) fn model_selected<'c>(
        &'c self,
        row: &Row,
        application: &Application,
        select: impl Fn(filament_exact::NodeKey) -> bool,
    ) -> Selected<'c> {
        let cached = self.unselected(row, application);
        let mut selected = self.selected(row, application, select);
        selected
            .operation_preconditions
            .clone_from(&cached.operation_preconditions);
        selected
            .operation_postconditions
            .clone_from(&cached.operation_postconditions);
        selected
    }

    /// Ordered clause metadata depends on type and actual operation, never on
    /// the receiver, arguments or a caller's clause selection.
    #[implements("FR-120-AC-2", "FR-120-AC-15", "FR-940-AC-85")]
    fn unselected(&self, row: &Row, application: &Application) -> Rc<Selected<'s>> {
        use filament_semantic_value::location::OperationClauseKind;
        if let Some(selected) = self
            .selected_cache
            .borrow()
            .get(row.type_id())
            .and_then(|operations| operations.get(&application.key))
        {
            return Rc::clone(selected);
        }
        let system: &'s ModelSystem<'a> = self.system;
        let mut selected = Selected {
            preconditions: self.applicable(
                &system.clauses.preconditions,
                row,
                application.declaring.clone(),
                &application.name,
            ),
            postconditions: self.applicable(
                &system.clauses.postconditions,
                row,
                application.declaring.clone(),
                &application.name,
            ),
            operation_preconditions: Vec::new(),
            operation_postconditions: Vec::new(),
        };
        for clause in system.operation_clauses() {
            if clause.operation() != &application.key
                || clause.declaring() != &application.declaring
            {
                continue;
            }
            match clause.kind() {
                OperationClauseKind::Requires => selected.operation_preconditions.push(clause),
                OperationClauseKind::Ensures => selected.operation_postconditions.push(clause),
            }
        }
        selected
            .operation_preconditions
            .sort_by_key(crate::value::OperationClause::position);
        selected
            .operation_postconditions
            .sort_by_key(crate::value::OperationClause::position);
        let selected = Rc::new(selected);
        self.selected_cache
            .borrow_mut()
            .entry(row.type_id().clone())
            .or_default()
            .insert(application.key.clone(), Rc::clone(&selected));
        selected
    }

    /// The clauses in `group` that apply to `row` as the receiver of the
    /// operation `name` declared by `declaring`: the clause resolves to that
    /// operation and the receiver's type conforms to the clause's context
    /// (FR-120 "Contract clauses").
    #[implements("FR-120-AC-2")]
    pub(super) fn applicable<'c>(
        &self,
        group: &'c [ClauseInfo],
        row: &Row,
        declaring: EffectiveId,
        name: &str,
    ) -> Vec<&'c ClauseInfo> {
        group
            .iter()
            .filter(|clause| {
                clause
                    .operation
                    .as_ref()
                    .is_some_and(|(owner, operation)| owner == &declaring && operation == name)
                    && self
                        .system
                        .types
                        .conforms(row.type_id().clone(), clause.context.clone())
            })
            .collect()
    }
}

/// The `pre` and `post` clauses one application evaluates, each kind in
/// ascending name order.
pub(super) struct Selected<'c> {
    pub(super) preconditions: Vec<&'c ClauseInfo>,
    pub(super) postconditions: Vec<&'c ClauseInfo>,
    pub(super) operation_preconditions: Vec<crate::value::OperationClause<'c>>,
    pub(super) operation_postconditions: Vec<crate::value::OperationClause<'c>>,
}

/// A contract finding with the keys its position among its siblings follows:
/// ascending transition-identity bytes, then candidate state-key bytes (none
/// first), then clause name (FR-120 "Invariants").
pub(super) struct ContractFinding {
    pub(super) transition: Vec<u8>,
    pub(super) candidate: Option<Vec<u8>>,
    pub(super) clause: String,
    pub(super) finding: ModelFinding,
    /// The receiver, arguments and, for a postcondition, the candidate
    /// post-state and result the finding was made at (FSpec FR-485 reads
    /// them for a counterexample). Ordinary counterexample production always
    /// retains Some; diagnostic finding-only consumers construct no unused case.
    pub(super) case: Option<Box<FindingCase>>,
}

/// Where a contract finding was made: the application's receiver and
/// arguments and, for a postcondition, the candidate post-state and result.
pub(super) struct FindingCase {
    pub(super) receiver: ObjectReference,
    pub(super) arguments: Vec<Value>,
    pub(super) post: Option<(fsl_semantics::model::state::ModelState, Option<Value>)>,
}

/// One successor of one application (FR-120 "Applications and transition
/// identities"): its transition identity, the state it reaches, and the
/// receiver, argument vector and result the application chose.
#[derive(Clone)]
pub(crate) struct Applied {
    /// The FR-120 transition identity.
    pub(crate) transition: ModelTransition,
    /// The post-state.
    pub(crate) state: ModelSimState,
    /// The receiver.
    pub(crate) receiver: ObjectReference,
    /// The arguments, in parameter order.
    pub(crate) arguments: Vec<Value>,
    /// The result; `None` for an operation with no result.
    pub(crate) result: Option<Value>,
}

/// The original present-row traversal, with storage/identity construction
/// selected before its first object visit. The ordinary policy preserves its
/// original BTreeSet identity dedup; diagnostic rows reuse their held native
/// references without cloning a second index.
trait RowConstruction {
    type Error;
    fn visit(&mut self) -> Result<(), Self::Error>;
    fn reference(
        &mut self,
        system: &ModelSystem<'_>,
        type_key: &DeclarationKey,
        object: &str,
    ) -> Result<ObjectReference, Self::Error>;
    fn unique(&mut self, rows: &[Row], reference: &ObjectReference) -> Result<bool, Self::Error>;
    fn push(
        &mut self,
        rows: &mut Vec<Row>,
        population: &DeclarationKey,
        key: &str,
        type_key: &DeclarationKey,
        reference: ObjectReference,
    ) -> Result<(), Self::Error>;
}

struct OrdinaryRows {
    seen: BTreeSet<ObjectReference>,
}

impl RowConstruction for OrdinaryRows {
    type Error = ExpansionStop;
    fn visit(&mut self) -> Result<(), Self::Error> {
        Ok(())
    }
    fn reference(
        &mut self,
        system: &ModelSystem<'_>,
        type_key: &DeclarationKey,
        object: &str,
    ) -> Result<ObjectReference, Self::Error> {
        system
            .model
            .object_reference(type_key, object)
            .map_err(|_| stop(BROKEN))
    }
    fn unique(&mut self, _: &[Row], reference: &ObjectReference) -> Result<bool, Self::Error> {
        Ok(self.seen.insert(reference.clone()))
    }
    fn push(
        &mut self,
        rows: &mut Vec<Row>,
        population: &DeclarationKey,
        key: &str,
        type_key: &DeclarationKey,
        reference: ObjectReference,
    ) -> Result<(), Self::Error> {
        rows.push(Row {
            population: population.clone(),
            key: key.to_owned(),
            type_key: type_key.clone(),
            reference,
        });
        Ok(())
    }
}

struct FundedRows<'visit, 'budget> {
    values: &'visit mut super::domain::values::Values<'budget>,
}

impl RowConstruction for FundedRows<'_, '_> {
    type Error = super::ModelKeyExpansionError;
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.values.work(1).ok_or_else(|| row_failure(self.values))
    }
    fn reference(
        &mut self,
        system: &ModelSystem<'_>,
        type_key: &DeclarationKey,
        object: &str,
    ) -> Result<ObjectReference, Self::Error> {
        self.values
            .object_reference(&system.model, type_key, object)
            .ok_or_else(|| row_failure(self.values))
    }
    fn unique(&mut self, rows: &[Row], reference: &ObjectReference) -> Result<bool, Self::Error> {
        for row in rows {
            self.visit()?;
            if row_references_equal(self.values, &row.reference, reference)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
    #[implements("FR-226-AC-13")]
    fn push(
        &mut self,
        rows: &mut Vec<Row>,
        population: &DeclarationKey,
        key: &str,
        type_key: &DeclarationKey,
        reference: ObjectReference,
    ) -> Result<(), Self::Error> {
        self.values
            .capacity_room(rows, 1)
            .ok_or_else(|| row_failure(self.values))?;
        let population = row_declaration_copy(self.values, population)?;
        let key = self
            .values
            .text(key)
            .ok_or_else(|| row_failure(self.values))?;
        let type_key = row_declaration_copy(self.values, type_key)?;
        let ready = Row {
            population,
            key,
            type_key,
            reference,
        };
        self.values
            .storage(256)
            .ok_or_else(|| row_failure(self.values))?;
        self.values
            .push(rows, ready)
            .ok_or_else(|| row_failure(self.values))?;
        Ok(())
    }
}

pub(super) fn row_failure(
    values: &mut super::domain::values::Values<'_>,
) -> super::ModelKeyExpansionError {
    values
        .stopped
        .take()
        .unwrap_or_else(|| super::ModelKeyExpansionError::Expansion(stop(BROKEN)))
}

pub(super) fn row_declaration_copy(
    values: &mut super::domain::values::Values<'_>,
    key: &DeclarationKey,
) -> Result<DeclarationKey, super::ModelKeyExpansionError> {
    Ok(DeclarationKey {
        package: values
            .text(&key.package)
            .ok_or_else(|| row_failure(values))?,
        node: values.text(&key.node).ok_or_else(|| row_failure(values))?,
    })
}

/// ObjectReference is the native (universe, effective type, object id) triple.
/// Every component comparison uses its original native equality; its node
/// comparison delegates the single original caller-funded helper.
pub(super) fn row_references_equal(
    values: &mut super::domain::values::Values<'_>,
    left: &ObjectReference,
    right: &ObjectReference,
) -> Result<bool, super::ModelKeyExpansionError> {
    let nodes_equal = values
        .nodes_equal(left.universe().root_type(), right.universe().root_type())
        .ok_or_else(|| row_failure(values))?;
    if !nodes_equal {
        return Ok(false);
    }
    for identity in [left.object_type(), right.object_type()] {
        values.work(1).ok_or_else(|| row_failure(values))?;
        for part in identity.owner_chain() {
            let bytes = part
                .package()
                .len()
                .checked_add(part.node().len())
                .and_then(|n| n.checked_add(1))
                .ok_or(super::ModelKeyError::SizeOverflow)?;
            values
                .work(u64::try_from(bytes).map_err(|_| super::ModelKeyError::SizeOverflow)?)
                .ok_or_else(|| row_failure(values))?;
        }
    }
    if left.object_type() != right.object_type() {
        return Ok(false);
    }
    let bytes = left
        .object()
        .as_str()
        .len()
        .checked_add(right.object().as_str().len())
        .and_then(|n| n.checked_add(1))
        .ok_or(super::ModelKeyError::SizeOverflow)?;
    values
        .work(u64::try_from(bytes).map_err(|_| super::ModelKeyError::SizeOverflow)?)
        .ok_or_else(|| row_failure(values))?;
    Ok(left.object() == right.object())
}

fn rows_of_using<P: RowConstruction>(
    system: &ModelSystem<'_>,
    state: &ModelState,
    construction: &mut P,
) -> Result<Vec<Row>, P::Error> {
    let mut rows = Vec::new();
    for (population, objects) in &state.populations {
        construction.visit()?;
        for (object_key, object) in objects.iter() {
            construction.visit()?;
            let reference = construction.reference(system, &object.type_identity, object_key)?;
            if !construction.unique(&rows, &reference)? {
                continue;
            }
            construction.push(
                &mut rows,
                population,
                object_key,
                &object.type_identity,
                reference,
            )?;
        }
    }
    Ok(rows)
}

/// The objects of `state`, in ascending (population, key) order, with a
/// shared native reference represented once even when several populations
/// list that object.
#[implements("FR-120-AC-2")]
pub fn rows_of(system: &ModelSystem<'_>, state: &ModelState) -> Result<Vec<Row>, ExpansionStop> {
    rows_of_using(
        system,
        state,
        &mut OrdinaryRows {
            seen: BTreeSet::new(),
        },
    )
}

/// The actual constructor runs this temporary metadata work once with no
/// Value adoption. Its owner/witness is checked before any row is created.
pub(super) fn prepare_diagnostic_metadata<T>(
    system: &ModelSystem<'_>,
    construct: &DiagnosticValueConstructor<'_>,
    prepare: &mut impl FnMut(
        &mut super::domain::values::Values<'_>,
    ) -> Result<T, super::ModelKeyExpansionError>,
) -> Result<T, ExpansionStop> {
    let accounting = system
        .diagnostic_budget
        .as_ref()
        .ok_or_else(|| stop(BROKEN))?;
    let record = |cause| {
        let mut first = accounting.stopped.lock().expect("diagnostic stop lock");
        if first.is_none() {
            *first = Some(cause);
        }
    };
    let mut prepared = None;
    construct(&mut |meter, _session, budget| {
        let mut values = super::domain::values::Values {
            meter,
            budget,
            record: &record,
            stopped: None,
        };
        let result = prepare(&mut values);
        if let Some(error) = values.stopped {
            return Err(error);
        }
        prepared = Some(result?);
        Ok(None)
    })?;
    prepared.ok_or_else(|| stop(BROKEN))
}

/// The diagnostic rows of `state` followed by the rows of the objects its
/// universe could name that it does not hold, in lookup order.
pub(super) fn diagnostic_rows_with_absent(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    construct: &DiagnosticValueConstructor<'_>,
) -> Result<Vec<Row>, ExpansionStop> {
    let mut rows = diagnostic_rows_of(system, state.state(), construct)?;
    rows.extend(absent_rows(system, state));
    Ok(rows)
}

pub(super) fn diagnostic_rows_of(
    system: &ModelSystem<'_>,
    state: &ModelState,
    construct: &DiagnosticValueConstructor<'_>,
) -> Result<Vec<Row>, ExpansionStop> {
    prepare_diagnostic_metadata(system, construct, &mut |values| {
        rows_of_using(system, state, &mut FundedRows { values })
    })
}

/// What an expansion of `state` reads: its synthesized observation and its
/// objects (FR-120 "Frame and observation seam"), and the footprints its
/// clauses are held to when the expansion enforces them.
#[implements("FR-226-AC-13")]
pub(super) fn walk_of<'s, 'a>(
    system: &'s ModelSystem<'a>,
    state: &'s ModelSimState,
    enforcement: Option<&'s Enforcement<'s>>,
) -> Result<Walk<'s, 'a>, ExpansionStop> {
    let observation = match system.native_precheck_observation(state) {
        Some(Ok(original)) => Cow::Borrowed(original),
        Some(Err(_original)) => return Err(stop(BROKEN)),
        None => Cow::Owned(
            system
                .observation_of_state(state)
                .map_err(|_| stop(BROKEN))?,
        ),
    };
    walk_with_observation(system, state, observation, enforcement)
}

/// Both ordinary owned walks and retained first-O/diagnostic borrowed walks
/// use this original row/selection initialization. No observation is synthesized
/// or copied inside this initializer.
#[implements("FR-226-AC-7", "FR-226-AC-9", "FR-226-AC-13")]
#[implements("FR-226-AC-13")]
pub(super) fn walk_with_observation<'s, 'a>(
    system: &'s ModelSystem<'a>,
    state: &'s ModelSimState,
    observation: Cow<'s, Observation>,
    enforcement: Option<&'s Enforcement<'s>>,
) -> Result<Walk<'s, 'a>, ExpansionStop> {
    let rows = rows_of(system, state.state())?;
    Ok(walk_with_prepared_rows(
        system,
        state,
        observation,
        enforcement,
        rows,
    ))
}

pub(super) fn diagnostic_walk_with_observation<'s, 'a>(
    system: &'s ModelSystem<'a>,
    state: &'s ModelSimState,
    observation: Cow<'s, Observation>,
    enforcement: Option<&'s Enforcement<'s>>,
    construct: &'s DiagnosticValueConstructor<'s>,
) -> Result<Walk<'s, 'a>, ExpansionStop> {
    let accounting = system
        .diagnostic_budget
        .as_ref()
        .ok_or_else(|| stop(BROKEN))?;
    let rows = diagnostic_rows_of(system, state.state(), construct)?;
    let mut walk = walk_with_prepared_rows(system, state, observation, enforcement, rows);
    walk.diagnostic_value_constructor = Some(construct);
    walk.diagnostic_stop = Some(&accounting.stopped);
    Ok(walk)
}

fn walk_with_prepared_rows<'s, 'a>(
    system: &'s ModelSystem<'a>,
    state: &'s ModelSimState,
    observation: Cow<'s, Observation>,
    enforcement: Option<&'s Enforcement<'s>>,
    rows: Vec<Row>,
) -> Walk<'s, 'a> {
    Walk {
        result_policy: ResultPolicy::FirstResult,
        diagnostic_outcome_visitor: None,
        dispatch_visitor: None,
        diagnostic_recommendation_visitor: None,
        diagnostic_origin_constructor: None,
        diagnostic_value_constructor: None,
        diagnostic_receiver_origin: None,
        diagnostic_clause_stop: None,
        diagnostic_clause_storage: None,
        diagnostic_points: None,
        diagnostic_selection: std::cell::RefCell::new(None),
        diagnostic_package_clauses: None,
        diagnostic_stop: None,
        diagnostic_identity: None,
        cancel: None,
        key_policy: None,
        system,
        state,
        observation,
        rows,
        selected_cache: RefCell::new(BTreeMap::new()),
        enforcement,
        clock_selectors: None,
        post_presence: None,
        candidate_visitor: None,
        omitted_preconditions: None,
        visitor_stopped: std::cell::Cell::new(false),
        plan_candidate_failure: RefCell::new(None),
        retained_occurrences: std::cell::RefCell::new(filament_exact::Integer::one()),
    }
}

/// A source-plan walk does not retain the full node's invocation product.
/// It sorts only one invocation's accounted outcomes before advancing.
/// Operation order is supplied by admitted declarations.
#[implements("FR-226-AC-13", "FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2")]
pub(super) fn visit_plan_candidates(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    operations: &[(EffectiveId, String)],
    timed_guards: Option<&[(EffectiveId, String, String)]>,
    cancel: Option<&filament_exact::Cancel>,
    visitor: &mut dyn for<'event> FnMut(
        super::NativeCandidateEvent<'event>,
    ) -> super::NativeCandidateControl,
) -> Result<super::NativeCandidateVisit, super::NativeCandidateError> {
    let visitor = std::cell::RefCell::new(visitor);
    let mut walk = walk_of(system, state, None)?;
    // Strict package replay retains the original request meter and signal.
    let inherited_cancel = if cancel.is_none() {
        system.plan_cancel_handle()
    } else {
        None
    };
    let cancel = cancel.or(inherited_cancel.as_ref());
    walk.cancel = system.evaluation_cancel(cancel);
    walk.candidate_visitor = Some(&visitor);
    walk.omitted_preconditions = timed_guards.map(|timed| {
        let matched = system
            .clauses
            .preconditions
            .iter()
            .filter(|clause| {
                timed.iter().any(|(declaring, operation, name)| {
                    name == &clause.name
                        && clause.operation.as_ref().is_some_and(
                            |(clause_declaring, clause_operation)| {
                                clause_declaring == declaring && clause_operation == operation
                            },
                        )
                })
            })
            .map(|clause| clause.identity.clone())
            .collect::<BTreeSet<_>>();
        matched
    });
    let mut budget = CandidateCount::visiting(cancel, system);
    for (declaring, name) in operations {
        let result = frames::visit_operation(&walk, declaring, name, &mut budget);
        if let Some(original) = walk.plan_candidate_failure.borrow_mut().take() {
            return Err(original);
        }
        if let Some(cause) = budget.cancelled {
            return Err(super::NativeCandidateError::Cancelled(cause));
        }
        match result {
            Ok(()) => {}
            Err(_) if walk.visitor_stopped.get() => {
                return Ok(super::NativeCandidateVisit::Stopped)
            }
            Err(stop) => return Err(stop),
        }
    }
    Ok(super::NativeCandidateVisit::Complete)
}

/// One model state's expansion.
type ModelExpansion = Expansion<ModelTransition, ModelSimState, ModelFinding>;

/// Expand `state`: its findings and every successor (FR-120).
///
/// No post-state presences are supplied here: a postcondition's
/// `present(self.v)` read on this path fails closed with
/// `place-presence-unrecorded`. Dense timed models route only to EN-6,
/// whose timed subject expands through [`expand_enabled`] with them, so
/// nothing reaches that read here today.
pub(super) fn expand_state(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    enforcement: Option<&Enforcement<'_>>,
) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop> {
    expand_state_with_cancel(system, state, enforcement, None)
}

/// FR-101's bounded successor producer. The one evaluator-created candidate
/// may be live while it is measured and admitted; retained records and all
/// producer vector capacities stay within `scratch_bytes`. This follows the
/// evaluator transient envelope accepted for QSL-4890 (comments 7a22b810 and
/// 56949b6b): one unadmitted value per worker, then admission before the next.
pub(super) fn expand_state_with_scratch(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    scratch_bytes: usize,
) -> Result<ModelExpansion, ExpansionStop> {
    let cancel = system
        .request_cancel
        .lock()
        .expect("request cancellation lock")
        .clone();
    expand(
        system,
        state,
        None,
        None,
        ExpansionSelection::default(),
        cancel.as_ref(),
        None,
        Some(scratch_bytes),
    )
}

pub(super) fn expand_state_with_cancel(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    enforcement: Option<&Enforcement<'_>>,
    caller: Option<&filament_exact::Cancel>,
) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop> {
    let cancel = system
        .request_cancel
        .lock()
        .expect("request cancellation lock")
        .clone();
    expand(
        system,
        state,
        enforcement,
        None,
        ExpansionSelection::default(),
        caller.or(cancel.as_ref()),
        None,
        None,
    )
}

/// Expand the existing model relation while retaining every satisfying result.
pub(super) fn expand_relation_state(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    cancel: &filament_exact::Cancel,
) -> Result<ModelExpansion, ExpansionStop> {
    expand(
        system,
        state,
        None,
        None,
        ExpansionSelection {
            result_policy: ResultPolicy::AllResults,
            ..ExpansionSelection::default()
        },
        Some(cancel),
        None,
        None,
    )
}

/// Expand a state while testing one selected operation clause independently
/// of the relation that generates cases.
pub(super) fn expand_state_omitting_clause(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    clause: &filament_exact::NodeKey,
) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop> {
    expand(
        system,
        state,
        None,
        None,
        ExpansionSelection {
            omitted_clause: Some(clause),
            ..ExpansionSelection::default()
        },
        None,
        None,
        None,
    )
}

/// A generated-state test view keeps predicate verdicts in its native oracle,
/// rather than claiming anchored findings for generated values.
#[implements("FR-752-AC-22")]
pub(super) fn expand_state_for_test(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    omitted_clause: Option<&filament_exact::NodeKey>,
) -> Result<ModelExpansion, ExpansionStop> {
    let cancel = system
        .request_cancel
        .lock()
        .expect("request cancellation lock")
        .clone();
    expand(
        system,
        state,
        None,
        None,
        ExpansionSelection {
            omitted_clause,
            omit_invariants: true,
            ..ExpansionSelection::default()
        },
        cancel.as_ref(),
        None,
        None,
    )
}

/// [`expand_state`] with no footprint enforcement, also returning every
/// argument vector whose effective precondition holds, each with the
/// positions of its successors in the expansion's list (FR-187).
/// `post_presence`, when given, is the presence of each guarded clock place
/// at a candidate post-state, which a postcondition reads.
pub(super) fn expand_enabled<'s>(
    system: &'s ModelSystem<'_>,
    state: &'s ModelSimState,
    post_presence: Option<PostPresence<'s>>,
) -> Result<(ModelExpansion, Vec<frames::EnabledVector>), ExpansionStop> {
    expand_enabled_with_clock_selectors(system, state, post_presence, None)
}

pub(super) fn expand_enabled_with_clock_selectors<'s>(
    system: &'s ModelSystem<'_>,
    state: &'s ModelSimState,
    post_presence: Option<PostPresence<'s>>,
    clock_selectors: Option<&'s super::domain::ClockSelectorMaxima>,
) -> Result<(ModelExpansion, Vec<frames::EnabledVector>), ExpansionStop> {
    expand_enabled_counted(system, state, post_presence, clock_selectors, None)
}

#[implements("FR-249-AC-8")]
pub(super) fn expand_enabled_counted<'s>(
    system: &'s ModelSystem<'_>,
    state: &'s ModelSimState,
    post_presence: Option<PostPresence<'s>>,
    clock_selectors: Option<&'s super::domain::ClockSelectorMaxima>,
    candidates: Option<&'s std::cell::Cell<u64>>,
) -> Result<(ModelExpansion, Vec<frames::EnabledVector>), ExpansionStop> {
    expand_enabled_with_context(
        system,
        state,
        post_presence,
        clock_selectors,
        candidates,
        None,
        None,
    )
}

#[implements("FR-204-AC-43")]
#[implements("FR-249-AC-8")]
pub(super) fn expand_enabled_with_context<'s>(
    system: &'s ModelSystem<'_>,
    state: &'s ModelSimState,
    post_presence: Option<PostPresence<'s>>,
    clock_selectors: Option<&'s super::domain::ClockSelectorMaxima>,
    candidates: Option<&'s std::cell::Cell<u64>>,
    cancel: Option<&filament_exact::Cancel>,
    key_policy: Option<&'s dyn super::key_budget::KeyPolicy>,
) -> Result<(ModelExpansion, Vec<frames::EnabledVector>), ExpansionStop> {
    let mut enabled = Vec::new();
    let expansion = expand(
        system,
        state,
        None,
        Some(&mut enabled),
        ExpansionSelection {
            clock_selectors,
            post_presence,
            candidates,
            ..ExpansionSelection::default()
        },
        cancel,
        key_policy,
        None,
    )?;
    Ok((expansion, enabled))
}

pub(super) fn expand_enabled_with_cancel<'s>(
    system: &'s ModelSystem<'_>,
    state: &'s ModelSimState,
    cancel: &filament_exact::Cancel,
) -> Result<(ModelExpansion, Vec<frames::EnabledVector>), ExpansionStop> {
    let mut enabled = Vec::new();
    let expansion = expand(
        system,
        state,
        None,
        Some(&mut enabled),
        ExpansionSelection::default(),
        Some(cancel),
        None,
        None,
    )?;
    Ok((expansion, enabled))
}

pub(super) fn expand_enabled_with_key_policy<'s>(
    system: &'s ModelSystem<'_>,
    state: &'s ModelSimState,
    cancel: &filament_exact::Cancel,
    key_policy: &'s dyn super::key_budget::KeyPolicy,
) -> Result<(ModelExpansion, Vec<frames::EnabledVector>), ExpansionStop> {
    let mut enabled = Vec::new();
    let expansion = expand(
        system,
        state,
        None,
        Some(&mut enabled),
        ExpansionSelection::default(),
        Some(cancel),
        Some(key_policy),
        None,
    )?;
    Ok((expansion, enabled))
}

#[derive(Default)]
struct ExpansionSelection<'s> {
    omit_invariants: bool,
    result_policy: ResultPolicy,
    clock_selectors: Option<&'s super::domain::ClockSelectorMaxima>,
    post_presence: Option<PostPresence<'s>>,
    omitted_clause: Option<&'s filament_exact::NodeKey>,
    candidates: Option<&'s std::cell::Cell<u64>>,
}

#[implements("FR-752-AC-22", "FR-120-AC-5")]
#[implements("FR-226-AC-13", "FR-940-AC-85")]
fn expand<'s>(
    system: &'s ModelSystem<'_>,
    state: &'s ModelSimState,
    enforcement: Option<&'s Enforcement<'s>>,
    mut enabled: Option<&mut Vec<frames::EnabledVector>>,
    selection: ExpansionSelection<'s>,
    cancel: Option<&filament_exact::Cancel>,
    key_policy: Option<&'s dyn super::key_budget::KeyPolicy>,
    scratch_bytes: Option<usize>,
) -> Result<Expansion<ModelTransition, ModelSimState, ModelFinding>, ExpansionStop> {
    // FR-120: every expansion entry point runs the bound check first, so an
    // expansion never meets a granted field with no finite domain.
    debug_assert!(
        match selection.clock_selectors {
            Some(selectors) => super::check_model_bounds_with_clock_selectors(
                system,
                crate::simulation::BOUND_POSITIONS,
                Some(selectors)
            )
            .is_ok(),
            None => system.bounded(),
        },
        "FR-120: a system the requires-bound check refuses is never expanded"
    );
    let mut walk = walk_of(system, state, enforcement)?;
    walk.result_policy = selection.result_policy;
    walk.cancel = system.evaluation_cancel(cancel);
    walk.key_policy = key_policy;
    walk.post_presence = selection.post_presence;
    walk.clock_selectors = selection.clock_selectors;
    if !system.clock_size_places.is_empty() {
        if let Some(observations) = system.clock_size_observations(
            state.state(),
            walk.observation.environment.clock_slot_rows(),
            key_policy,
        )? {
            walk.observation
                .to_mut()
                .environment
                .set_clock_size_observations(observations);
        }
    }
    let mut budget = system.budget();
    budget.cancel = system
        .evaluation_cancel(cancel)
        .or_else(|| system.probability_cancel.clone());
    if let (Some(meter), Some(cancel)) = (&mut budget.work_meter, &budget.cancel) {
        *meter = meter.clone().with_cancel(cancel.clone());
    }

    let mut scratch = scratch_bytes.map(SuccessorScratch::new);
    let mut findings = if selection.omit_invariants {
        Vec::new()
    } else if let Some(scratch) = scratch.as_mut() {
        contracts::invariants_with_scratch(&walk, scratch)?
    } else {
        contracts::invariants(&walk)?
    };
    let mut contract = Vec::new();
    let mut successors = Vec::new();
    for row in &walk.rows {
        let Some(applications) = system.applications.get(row.type_id()) else {
            continue;
        };
        for application in applications {
            let clauses = walk.model_selected(row, application, |identity| {
                selection.omitted_clause != Some(&identity)
            });
            frames::apply(
                &walk,
                row,
                application,
                &clauses,
                &mut budget,
                frames::Outputs {
                    recommendations: None,
                    contract: &mut contract,
                    successors: &mut successors,
                    scratch: scratch.as_mut(),
                    enabled: enabled.as_deref_mut(),
                    enabled_transitions: None,
                    selected_transitions: None,
                },
            )?;
        }
    }
    #[cfg(feature = "engine-probe")]
    {
        system.record_work(super::probe::ModelWorkEvent::ModelExpansion, 1);
        system.record_work(
            super::probe::ModelWorkEvent::GeneratedSuccessor,
            successors.len(),
        );
    }
    if let Some(candidates) = selection.candidates {
        candidates.set(budget.used());
    }
    if let Some(scratch) = scratch {
        return scratch.finish(successors, findings, contract);
    }
    match key_policy {
        Some(policy) => {
            super::key_budget::sort(policy, &mut contract, |left, right| {
                let transition = policy.compare(&left.transition, &right.transition)?;
                if !transition.is_eq() {
                    return Ok(transition);
                }
                let candidate = match (&left.candidate, &right.candidate) {
                    (Some(left), Some(right)) => policy.compare(left, right)?,
                    (None, None) => std::cmp::Ordering::Equal,
                    (None, Some(_)) => std::cmp::Ordering::Less,
                    (Some(_), None) => std::cmp::Ordering::Greater,
                };
                if !candidate.is_eq() {
                    return Ok(candidate);
                }
                policy.compare(left.clause.as_bytes(), right.clause.as_bytes())
            })?;
            findings.extend(contract.into_iter().map(|entry| entry.finding));
        }
        None => findings.extend(sorted_contract_findings(contract)),
    }
    Ok(Expansion {
        successors: successors
            .into_iter()
            .map(|applied| (applied.transition, applied.state))
            .collect(),
        findings,
    })
}

/// Contract findings in the order their siblings follow (FR-120
/// "Invariants"): ascending transition-identity bytes, then candidate
/// state-key bytes (none first), then clause name.
#[implements("FR-226-AC-13")]
pub(super) fn sorted_contract_findings(mut contract: Vec<ContractFinding>) -> Vec<ModelFinding> {
    contract.sort_by(|left, right| {
        contract_finding_order(None, left, right)
            .expect("ordinary finding ordering has no diagnostic admission")
    });
    contract.into_iter().map(|entry| entry.finding).collect()
}

/// The original transition/candidate/clause order, shared by both storage
/// routes. Diagnostic comparison admits each actual native byte comparison.
#[implements("FR-226-AC-13")]
fn contract_finding_order(
    walk: Option<&Walk<'_, '_>>,
    left: &ContractFinding,
    right: &ContractFinding,
) -> Result<std::cmp::Ordering, ExpansionStop> {
    let order = super::encode::compare_bytes(walk, &left.transition, &right.transition)?;
    if !order.is_eq() {
        return Ok(order);
    }
    if let Some(walk) = walk {
        super::encode::equality_work(Some(walk), 1)?;
    }
    let order = match (left.candidate.as_deref(), right.candidate.as_deref()) {
        (None, None) => std::cmp::Ordering::Equal,
        (None, Some(_)) => std::cmp::Ordering::Less,
        (Some(_), None) => std::cmp::Ordering::Greater,
        (Some(left), Some(right)) => super::encode::compare_bytes(walk, left, right)?,
    };
    if !order.is_eq() {
        return Ok(order);
    }
    super::encode::compare_bytes(walk, left.clause.as_bytes(), right.clause.as_bytes())
}

/// Retain the original sibling order without an uncharged sort scratch
/// buffer or copied finding/evaluation in the diagnostic route.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn sorted_contract_findings_at(
    walk: &Walk<'_, '_>,
    mut contract: Vec<ContractFinding>,
) -> Result<Vec<ModelFinding>, ExpansionStop> {
    if walk.diagnostic_value_constructor.is_none() {
        return Ok(sorted_contract_findings(contract));
    }
    for index in 1..contract.len() {
        super::encode::equality_work(Some(walk), 1)?;
        let mut position = index;
        while position > 0 {
            super::encode::equality_work(Some(walk), 1)?;
            let order =
                contract_finding_order(Some(walk), &contract[position - 1], &contract[position])?;
            if !order.is_gt() {
                break;
            }
            super::encode::equality_work(Some(walk), 1)?;
            contract.swap(position - 1, position);
            position -= 1;
        }
    }
    let mut original = Some(contract);
    walk.prepare_native_values(&mut |admission| {
        let original = original
            .take()
            .ok_or_else(|| super::ModelKeyExpansionError::Expansion(stop(super::BROKEN)))?;
        let findings = admission.capacity(original.len());
        let mut findings = admission.required(findings)?;
        let mut entries = original.into_iter();
        loop {
            let ready = admission.work(1);
            admission.required(ready)?;
            let Some(entry) = entries.next() else { break };
            let initialized = admission.push(&mut findings, entry.finding);
            admission.required(initialized)?;
        }
        Ok(findings)
    })
}

/// Every transition identity of the subject at `state`, enabled or not, in
/// canonical transition order (FR-156 "Candidates", FR-155 "State-free"):
/// each application of the operations of every object the state holds and of
/// every object a universe key could name that it does not hold yet, to every
/// argument vector of its parameter domains. The objects not held are taken at
/// each concrete type their population admits, since a triple carries the
/// most-specific type.
pub(super) fn identities_of(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
) -> Result<Vec<ModelTransition>, ExpansionStop> {
    let mut walk = walk_of(system, state, None)?;
    walk.rows.extend(absent_rows(system, state));
    let mut budget = system.budget();
    budget.cancel = system
        .request_cancel
        .lock()
        .expect("request cancellation lock")
        .clone()
        .or_else(|| system.probability_cancel.clone());
    let mut found = Vec::new();
    for row in &walk.rows {
        let Some(applications) = system.applications.get(row.type_id()) else {
            continue;
        };
        for application in applications {
            frames::identities(&walk, row, application, &mut budget, &mut found)?;
        }
    }
    found.sort();
    Ok(found)
}

/// One row for each universe key a population does not hold at `state`, at
/// each non-abstract object type that conforms to a member type of the
/// population.
pub(super) fn absent_rows(system: &ModelSystem<'_>, state: &ModelSimState) -> Vec<Row> {
    let mut rows = Vec::new();
    for population in &system.populations {
        let Some(keys) = system.universes.get(&population.key) else {
            continue;
        };
        let held = state.state().populations.get(&population.key);
        for key in keys
            .iter()
            .filter(|key| !held.is_some_and(|held| held.contains_key(key.as_str())))
        {
            for declaration in system.types.object_types() {
                let Some(type_key) = system.model.type_key(declaration.key()) else {
                    continue;
                };
                let admitted = population.member_types.iter().any(|member| {
                    system
                        .model
                        .type_identity(member)
                        .is_some_and(|member| system.types.conforms(declaration.key(), member))
                });
                if system.model.is_abstract(type_key) || !admitted {
                    continue;
                }
                if let Ok(reference) = system.model.object_reference(type_key, key) {
                    rows.push(Row {
                        population: population.key.clone(),
                        key: key.clone(),
                        type_key: type_key.clone(),
                        reference,
                    });
                }
            }
        }
    }
    rows
}

/// The original scalar stop slot and immutable converted owner, shared by
/// Walk construction and first-state preparation without another observer.
#[implements("FR-226-AC-13")]
pub(super) fn record_scalar_stop(
    system: &ModelSystem<'_>,
    witness: Option<&super::DiagnosticStopSlot>,
    cause: fsl_foundation::budget::DiagnosticStop,
) {
    if let Err(cause) = system.remember_diagnostic_stop(cause) {
        if let Some(witness) = witness {
            let mut first = witness.lock().expect("diagnostic stop lock");
            if first.is_none() {
                *first = Some(cause);
            }
        }
    }
}

#[implements("FR-226-AC-13")]
pub(super) fn construct_native_value(
    system: &ModelSystem<'_>,
    construct: &DiagnosticValueConstructor<'_>,
    build: &mut impl FnMut(
        &mut super::domain::values::Values<'_>,
    ) -> Result<Option<Value>, super::ModelKeyExpansionError>,
) -> Result<Option<Value>, ExpansionStop> {
    let witness = &system
        .diagnostic_budget
        .as_ref()
        .ok_or_else(|| stop(BROKEN))?
        .stopped;
    construct(&mut |meter, _session, budget| {
        let record = |cause| record_scalar_stop(system, Some(witness), cause);
        let mut admission = super::domain::values::Values {
            meter,
            budget,
            record: &record,
            stopped: None,
        };
        let result = build(&mut admission);
        if let Some(error) = admission.stopped {
            return Err(error);
        }
        result
    })
}

#[implements("FR-226-AC-13")]
pub(super) fn prepare_native_values<T>(
    system: &ModelSystem<'_>,
    construct: &DiagnosticValueConstructor<'_>,
    prepare: &mut impl FnMut(
        &mut super::domain::values::Values<'_>,
    ) -> Result<T, super::ModelKeyExpansionError>,
) -> Result<T, ExpansionStop> {
    prepare_diagnostic_metadata(system, construct, prepare)
}

#[implements("FR-226-AC-13")]
pub(super) fn population_choice(
    system: &ModelSystem<'_>,
    population: &DeclarationKey,
) -> Result<filament_exact::NodeKey, ExpansionStop> {
    let identity = fsl_semantics::model::key::ModelNodeIdentity::new(
        &population.package,
        "relation",
        "population",
        &population.node,
    )
    .map_err(|_| stop(BROKEN))?;
    let key = identity
        .try_to_node_key_with(
            &mut |units| fund_reference_origins(system, 0, units),
            &mut |bytes| fund_reference_origins(system, bytes, 0),
        )
        .map_err(|failure| match failure {
            filament_exact::NodeKeyConstructionError::Policy(error) => Walk::origin_failure(error),
            filament_exact::NodeKeyConstructionError::Construction(
                filament_exact::InvalidNodeKey::Allocation { .. },
            ) => stop(EXHAUSTED),
            filament_exact::NodeKeyConstructionError::Construction(_) => stop(BROKEN),
        })?;
    Ok(key)
}

#[implements("FR-226-AC-13")]
pub(super) fn copied_population_choice(
    system: &ModelSystem<'_>,
    population: &filament_exact::NodeKey,
) -> Result<filament_exact::NodeKey, ExpansionStop> {
    population
        .try_clone_with(&mut |bytes| {
            let work =
                u64::try_from(bytes).map_err(|_| ReferenceOriginProjectionError::SizeOverflow)?;
            fund_reference_origins(system, bytes, work)
        })
        .map_err(|error| match error {
            filament_exact::IdentityCopyError::Policy(error) => Walk::origin_failure(error),
            filament_exact::IdentityCopyError::Allocation { .. }
            | filament_exact::IdentityCopyError::Capacity { .. } => stop(EXHAUSTED),
        })
}

#[cfg(test)]
mod selected_cache_tests {
    use super::walk_of;
    use crate::simulation::sampled::world::{initial, Model, Operation, World};
    use ix_trace_rs::trace;
    use serde_json::json;
    use std::sync::Arc;

    #[test]
    #[trace("FR-101-AC-1", "FR-101-AC-12", "FR-101-AC-13")]
    fn bounded_walk_admits_each_successor_before_constructing_the_next() {
        use crate::simulation::TransitionSystem;
        let package = "test/bounded-successors";
        let level = format!("ix://{package}/Level");
        let world = World::new(&Model {
            package,
            object: "Cell",
            population: "cells",
            key: "a",
            integers: vec![("Level", 0, 31)],
            fields: vec![("value", level.clone())],
            operations: vec![Operation {
                name: "set",
                parameters: vec![("n", level)],
                modifies: vec!["value"],
            }],
            body: "post Put using v on M::Cell::set { self.value = n }\ninvariant Positive using v on M::Cell at current { self.value > 0 }".to_owned(),
            initial: json!({"value": {"integer": "0"}}),
        });
        let system = world.system();
        let state = initial(&system);
        let ordinary = system.successors(&state).expect("reference walk");
        assert_eq!(ordinary.successors.len(), 32);
        assert_eq!(ordinary.findings.len(), 1);
        assert!(matches!(ordinary.findings[0], super::ModelFinding::InvariantViolated { .. }));

        let mut budget = super::SuccessorScratch::new(usize::MAX - 1);
        let row = &walk_of(&system, &state, None).expect("walk").rows[0];
        let mut staged = Vec::new();
        for (transition, state) in ordinary.successors {
            budget
                .push_successor(
                    &mut staged,
                    super::Applied {
                        transition,
                        state,
                        receiver: row.reference.clone(),
                        arguments: Vec::new(),
                        result: None,
                    },
                )
                .expect("record fits a generous envelope");
            assert!(budget.bytes() <= budget.limit);
        }
        assert_eq!(staged.len(), 32);
        let required = budget.bytes();
        let bounded = system
            .successors_with_scratch(&state, required.saturating_mul(8))
            .expect("all real successor records fit within the envelope");
        assert_eq!(bounded.successors.len(), staged.len());
        assert_eq!(bounded.findings.len(), 1);
        assert!(matches!(bounded.findings[0], super::ModelFinding::InvariantViolated { .. }));
        let identity = super::super::identity_limits();
        for ((transition, state), expected) in bounded.successors.iter().zip(&staged) {
            assert_eq!(transition, &expected.transition);
            assert_eq!(
                system.encoded_state_key(state, identity).expect("bounded state key"),
                system.encoded_state_key(&expected.state, identity).expect("reference state key")
            );
        }
        let denied = match system.successors_with_scratch(&state, 1) {
            Err(stop) => stop,
            Ok(_) => panic!("an insufficient physical envelope must refuse"),
        };
        assert!(denied.allocation_requested.is_some());
        assert!(denied.limit.is_none());

        // The complete consumer also reserves its canonical key and sort
        // output, and preserves the native identity of every successor.
        let expanded = crate::simulation::order::expand_under_scratch(
            &system,
            &state,
            identity,
            system.successor_order(),
            required.saturating_mul(16),
        )
        .expect("bounded canonical ordering");
        let crate::simulation::order::Expanded::Successors { successors, findings } = expanded else {
            panic!("the complete envelope fits");
        };
        assert_eq!(successors.len(), 32);
        assert_eq!(findings.len(), 1);
        let transition_keys: Vec<_> = successors.iter().map(|item| {
            assert_eq!(item.key, system.encoded_state_key(&item.state, identity).expect("native key"));
            system.encoded_transition_key(&item.transition, identity).expect("transition key")
        }).collect();
        assert!(transition_keys.windows(2).all(|pair| pair[0] < pair[1]));

        let mut scratch = super::SuccessorScratch::new(0);
        let mut findings = Vec::new();
        let refused = scratch.push_finding(&mut findings, bounded.findings[0].clone()).unwrap_err();
        assert!(refused.allocation_requested.is_some());
        assert!(findings.is_empty());

        // A denied candidate leaves the previous admitted prefix and the
        // capacity reservation intact, even when the next push would grow.
        let mut scratch = super::SuccessorScratch::new(usize::MAX - 1);
        let mut prefix = Vec::new();
        scratch
            .push_successor(&mut prefix, staged[0].clone())
            .expect("first fits");
        while prefix.len() < prefix.capacity() {
            scratch.push_successor(&mut prefix, staged[0].clone())
                .expect("fill the pre-admitted capacity");
        }
        scratch.limit = scratch.bytes();
        let before = (prefix.len(), prefix.capacity(), scratch.bytes());
        let denied = scratch
            .push_successor(&mut prefix, staged[1].clone())
            .unwrap_err();
        assert!(denied.allocation_requested.is_some());
        assert_eq!((prefix.len(), prefix.capacity(), scratch.bytes()), before);
    }

    #[test]
    #[trace("FR-120-AC-2")]
    fn clause_metadata_is_shared_by_type_and_operation_but_selection_stays_local() {
        let package = "test/selected-cache";
        let operation = |name| Operation {
            name,
            parameters: Vec::new(),
            modifies: Vec::new(),
        };
        let world = World::new(&Model {
            package,
            object: "Cell",
            population: "cells",
            key: "a",
            integers: vec![("Level", 0, 1)],
            fields: vec![("value", format!("ix://{package}/Level"))],
            operations: vec![operation("touch"), operation("other")],
            body: "pre A using v on M::Cell::touch { true }\npre B using v on M::Cell::touch { false }\npre C using v on M::Cell::other { true }".to_owned(),
            initial: json!({"value": {"integer": "0"}}),
        }).with_universe_keys(&["a", "b"]);
        let system = world.system();
        let mut state = initial(&system);
        let objects = state
            .state_mut()
            .populations
            .values_mut()
            .next()
            .expect("one population");
        let template = objects.get("a").expect("a exists").clone();
        Arc::make_mut(objects).insert(Arc::<str>::from("b"), template);
        let walk = walk_of(&system, &state, None).expect("walk");
        assert_eq!(walk.rows.len(), 2);
        let first = &walk.rows[0];
        let second = &walk.rows[1];
        let operations = system
            .applications
            .get(first.type_id())
            .expect("Cell operations");
        let touch = operations
            .iter()
            .find(|operation| operation.name == "touch")
            .expect("touch");
        let other = operations
            .iter()
            .find(|operation| operation.name == "other")
            .expect("other");
        let all = walk.selected(first, touch, |_| true);
        let names = |selected: &super::Selected<'_>| {
            selected
                .preconditions
                .iter()
                .map(|clause| clause.name.clone())
                .collect::<Vec<_>>()
        };
        assert_eq!(names(&all), ["A", "B"]);
        let omit = all.preconditions[1].identity.clone();
        let filtered = walk.selected(second, touch, |identity| identity != omit);
        assert_eq!(names(&filtered), ["A"]);
        assert_eq!(names(&walk.selected(first, touch, |_| true)), ["A", "B"]);
        assert_eq!(names(&walk.selected(second, other, |_| true)), ["C"]);
        for (row, selected, expected) in [(first, &all, 0), (second, &filtered, 1)] {
            let mut budget = system.budget();
            let mut findings = Vec::new();
            let mut successors = Vec::new();
            super::frames::apply(
                &walk,
                row,
                touch,
                selected,
                &mut budget,
                super::frames::Outputs {
                    recommendations: None,
                    contract: &mut findings,
                    successors: &mut successors,
                    scratch: None,
                    enabled: None,
                    enabled_transitions: None,
                    selected_transitions: None,
                },
            )
            .expect("selected application evaluates");
            assert_eq!(
                successors.len(),
                expected,
                "only a selection without the false precondition enables the receiver"
            );
            assert!(findings.is_empty());
            if expected == 1 {
                assert_eq!(successors[0].receiver, second.reference);
            }
        }
        let first_metadata = walk.unselected(first, touch);
        let second_metadata = walk.unselected(second, touch);
        assert!(
            std::rc::Rc::ptr_eq(&first_metadata, &second_metadata),
            "receivers reuse the same metadata allocation"
        );
        let cache = walk.selected_cache.borrow();
        assert_eq!(cache.len(), 1, "both receivers share one type");
        assert_eq!(
            cache.get(first.type_id()).expect("cached type").len(),
            2,
            "actual operations have separate metadata"
        );
    }
}

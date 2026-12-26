// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-027 TS-3: FR-120's one application function, as a protocol attempt
//! calls it. An attempt applies its operation to every receiver of its
//! receiver type and every argument vector, under the `pre` and `post`
//! clauses its `contracts` select, through the same `frames::apply`
//! [`ModelSystem`]'s own expansion calls; there is no second contract
//! evaluator.

use ix_trace_rs::implements;

use filament_checked::key::DeclarationKey;
use filament_exact::{EffectiveId, NodeKey, ObjectReference, Value, ValueArc};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_semantics::model::observation::Observation;
use fsl_semantics::model::state::ModelState;

use std::borrow::Cow;
use std::cell::{OnceCell, RefCell};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::{Arc, Mutex};

use super::clock_domain::construction_stop;
use super::key_budget::ModelKeyExpansionError;
use super::walk::{
    diagnostic_walk_with_observation, rows_of, sorted_contract_findings_at, stop, walk_of, Applied,
    CandidateCount, Row, Walk,
};
use super::{contracts, frames, Application, ModelFinding, ModelSimState, ModelSystem, BROKEN};
use crate::context::EvalContext;
use crate::simulation::expansion::{ExpansionFailure, ExpansionLimit};

/// The operation an attempt applies (FR-114): the type that declares it, its
/// name, and the type of the attempt's receiver.
#[derive(Clone, Debug)]
pub struct OperationRef<'o> {
    /// The declaring type.
    pub declaring: EffectiveId,
    /// The operation's name.
    pub name: &'o str,
    /// The receiver type the attempt names.
    pub receiver: EffectiveId,
}

pub(crate) struct DiagnosticOperationInputs<'borrow, 'operation, 'authority, 'package> {
    pub(crate) observed: &'borrow ModelSimState,
    pub(crate) observation: &'borrow Observation,
    pub(crate) identity: filament_semantic_value::identity_limits::IdentityLimits,
    pub(crate) points: &'borrow crate::value::PreparedDiagnosticPoints<'authority>,
    pub(crate) package_clauses: Option<super::walk::DiagnosticPackageClauses<'package>>,
    pub(crate) operation: &'borrow OperationRef<'operation>,
    pub(crate) select: &'borrow dyn Fn(NodeKey) -> bool,
    pub(crate) budget: &'borrow mut CandidateCount,
    pub(crate) construct: &'borrow super::walk::DiagnosticOriginConstructor<'borrow>,
    pub(crate) construct_value: &'borrow super::walk::DiagnosticValueConstructor<'borrow>,
    pub(crate) receiver_origin: &'borrow super::walk::DiagnosticReceiverOrigin<'borrow>,
    pub(crate) clause_stop: &'borrow super::walk::DiagnosticClauseStop<'borrow>,
    pub(crate) clause_storage: &'borrow super::walk::DiagnosticClauseStorage<'borrow>,
}

pub(crate) struct DiagnosticValueInputs<'borrow> {
    pub(crate) observed: &'borrow ModelSimState,
    pub(crate) observation: &'borrow Observation,
    pub(crate) identity: filament_semantic_value::identity_limits::IdentityLimits,
    pub(crate) value_type: &'borrow filament_exact::ValueType,
    pub(crate) candidates: &'borrow mut CandidateCount,
    pub(crate) construct_origins: &'borrow super::walk::DiagnosticOriginConstructor<'borrow>,
    pub(crate) construct_value: &'borrow super::walk::DiagnosticValueConstructor<'borrow>,
}

/// The successors and contract findings of one attempt's applications.
pub(crate) struct Applications {
    /// Every successor, receivers in ascending (population, key) order.
    pub(crate) successors: Vec<Applied>,
    /// The contract findings, in FR-120's sibling order.
    pub(crate) findings: Vec<ModelFinding>,
}

/// One operation application admitted by its preconditions alone.
pub(crate) struct RecommendedApplication {
    /// The operation's canonical declaration identity.
    pub(crate) operation: String,
    /// The receiver of the recommended call.
    pub(crate) receiver: ObjectReference,
    /// Arguments in declared parameter order.
    pub(crate) arguments: Vec<Value>,
}

/// Preconditions-only applications and their undecided contract findings.
pub(crate) struct Recommendations {
    /// Every application whose selected precondition holds.
    pub(crate) applications: Vec<RecommendedApplication>,
    /// Findings from preconditions that decided no Boolean.
    pub(crate) findings: Vec<ModelFinding>,
}

/// ADR-027 PD-4: how the first application of an attempt, in canonical
/// order, reads its selected preconditions.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum FirstApplication {
    /// The state holds no receiver of the attempt's type, or its operation
    /// has no argument vector.
    None,
    /// The first selected precondition, in clause order, that is not true.
    Precondition(String),
    /// Every selected precondition holds for the application with this
    /// FR-120 transition identity.
    Enabled(ModelTransition),
}

impl<'a> ModelSystem<'a> {
    /// The package's type environment.
    pub(crate) fn types(&self) -> &'a filament_semantic_value::declaration::TypeEnvironment {
        self.types
    }

    /// The domain package identity that declares the object type `type_id`;
    /// `None` when no selected model declares it.
    pub(crate) fn declaring_package(&self, type_id: EffectiveId) -> Option<&str> {
        self.model.type_key(type_id).map(|key| key.package.as_str())
    }

    /// The `semantic` member of `state`'s key (FR-120 "State, state key and
    /// anchor"), the member a protocol state's key shares (ADR-027 PS-8).
    pub(crate) fn semantic_enc(&self, state: &ModelSimState) -> super::encode::Enc {
        super::encode::semantic_enc(&self.model, state.state(), self.typing())
    }

    /// Write the protocol key's semantic member using the original admitted projection.
    #[implements("FR-120-AC-42")]
    pub(crate) fn write_semantic_into<'k, S: filament_canonical::Sink + ?Sized>(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ctx: &impl super::key_budget::KeyRoute<'k>,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), super::ModelKeyError> {
        super::encode::bounded::write_semantic_into(
            &self.model,
            state.state(),
            self.typing(),
            identity,
            ctx,
            writer,
        )
    }

    /// Every value of `value_type` over the objects of `state`, in FR-120's
    /// domain order, each counted against `budget`; `None` when the type
    /// has no finite domain here (FR-120 "Bounds").
    ///
    /// # Errors
    ///
    /// `resource_exhausted`/`insufficient-next-charge` when the budget runs
    /// out.
    pub(crate) fn values_of(
        &self,
        value_type: &filament_exact::ValueType,
        state: &ModelSimState,
        budget: &mut CandidateCount,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Vec<filament_exact::Value>>, ExpansionFailure> {
        self.record_values(value_type, state, budget, &[], ctx)
    }

    /// Use the same domain order and budget with a narrowed root record.
    #[implements("FR-206-AC-14")]
    pub(crate) fn record_values(
        &self,
        value_type: &filament_exact::ValueType,
        state: &ModelSimState,
        budget: &mut CandidateCount,
        targets: &[crate::value::record_targets::RecordTarget],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Vec<Value>>, ExpansionFailure> {
        let references: Vec<_> = rows_of(self, state.state(), ctx)?
            .into_iter()
            .map(|row| row.reference)
            .collect();
        if let filament_exact::ValueType::Composite(_) | filament_exact::ValueType::Enum(_) =
            value_type
        {
            // A Clock reference in the record ranges over this universe's
            // declared places, never over nothing; no candidates, no domain.
            let Some(clock_references) = self.clock_references_for(value_type, None, ctx)? else {
                return Ok(None);
            };
            // Each candidate is charged as it is built, so the charge needs
            // the context mutably while the space reads it.
            return super::domain::composite_values_with_clock_references(
                value_type,
                &references,
                &clock_references,
                self.types,
                &self.record_orders,
                targets,
                ctx,
                |ctx: &mut EvalContext<'_>| {
                    budget.charge(ctx).map_err(ModelKeyExpansionError::from)
                },
            )
            .map_err(construction_stop);
        }
        let Some(domain) = self.value_domain(value_type, &references, ctx)? else {
            return Ok(None);
        };
        let mut values = Vec::new();
        let mut index = 0u128;
        while let Some(value) = domain.nth(index, ctx).map_err(construction_stop)? {
            budget.charge(ctx)?;
            values.try_reserve(1).map_err(|_| {
                ExpansionFailure::from_stop(filament_exact::Stop::Physical(
                    filament_exact::PhysicalStop::Allocation {
                        requested_bytes: size_of::<Value>(),
                    },
                ))
            })?;
            values.push(value);
            index = index.saturating_add(1);
        }
        Ok(Some(values))
    }

    /// Whether [`Self::values_of`] enumerates `value_type`: a type FR-120
    /// enumerates, or an enum, record, tuple or union of finite fields.
    pub(crate) fn enumerates(
        &self,
        value_type: &filament_exact::ValueType,
        ctx: &EvalContext<'_>,
    ) -> Result<bool, ExpansionFailure> {
        if !super::domain::enumerable_in(value_type, self.types, ctx).map_err(construction_stop)? {
            return Ok(false);
        }
        self.clock_candidates_exist(value_type, ctx)
    }

    /// The child-index paths of the leaves of `value_type` that
    /// [`Self::enumerates`] refuses.
    pub(crate) fn unenumerable_paths(
        &self,
        value_type: &filament_exact::ValueType,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<Vec<u32>>, ExpansionFailure> {
        let mut paths = super::domain::unenumerable_paths(value_type, self.types, ctx)
            .map_err(construction_stop)?;
        if !self.clock_candidates_exist(value_type, ctx)? {
            // The Clock leaves cannot be ranged here (no declaration authority,
            // or too many places), so they are the unenumerable ones.
            paths.extend(
                super::domain::clock_reference_paths(value_type, self.types, ctx)
                    .map_err(construction_stop)?,
            );
            paths.sort();
            paths.dedup();
        }
        Ok(paths)
    }

    /// The candidate budget of one expansion (FR-120 "Post-states").
    pub(crate) fn budget(&self) -> CandidateCount {
        CandidateCount::scoped(self.limits.max_candidates, self)
    }

    /// FR-120's synthesized observation of `state` (FR-120 "Frame and
    /// observation seam"), the observation a protocol slot reads.
    ///
    /// # Errors
    ///
    /// `runtime_invariant`/`established-invariant-broken` when the state
    /// cannot be observed.
    #[implements("FR-226-AC-13")]
    pub(crate) fn observation_of(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Observation, ExpansionFailure> {
        Ok(walk_of(self, state, None, ctx)?.observation.into_owned())
    }

    /// FR-120 "Invariants": the invariant findings of `state`.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when an evaluation stops.
    pub(crate) fn invariant_findings(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelFinding>, ExpansionFailure> {
        contracts::invariants(&walk_of(self, state, None, ctx)?)
    }

    /// FR-634 "Invariant findings": the invariant findings of `state`
    /// evaluated alone, a broken clause evaluation reported undetermined.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when the state cannot be read.
    pub(crate) fn invariant_findings_alone(
        &self,
        state: &ModelSimState,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelFinding>, ExpansionFailure> {
        contracts::invariants_alone(&walk_of(self, state, None, ctx)?)
    }

    /// FR-752: the invariant finding of `state` for one checked clause only.
    pub(crate) fn invariant_finding_alone(
        &self,
        state: &ModelSimState,
        name: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelFinding>, ExpansionFailure> {
        contracts::invariant_alone(&walk_of(self, state, None, ctx)?, name)
    }

    /// The same native invariant evaluations without claiming an observation anchor.
    #[implements("FR-752-AC-22")]
    pub(super) fn invariant_values(
        &self,
        state: &ModelSimState,
        selected: Option<&str>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<(ObjectReference, contracts::ClauseEvaluationVerdict)>, ExpansionFailure> {
        contracts::invariant_values(&walk_of(self, state, None, ctx)?, selected)
    }

    /// The application `operation` names at `row`, by its declaring type
    /// and name in the row's effective view, conformance decided under
    /// `ctx`.
    ///
    /// # Errors
    ///
    /// The kernel stop of the conformance walk.
    pub(super) fn application_at(
        &self,
        row: &Row,
        operation: &OperationRef<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<&Application<'_>>, ExpansionFailure> {
        if !self
            .types
            .conforms(
                row.type_id(),
                &operation.receiver,
                ctx.bounds(),
                ctx.builder(),
            )
            .map_err(ExpansionFailure::from_stop)?
        {
            return Ok(None);
        }
        Ok(self
            .applications
            .get(row.type_id())
            .and_then(|applications| {
                applications.iter().find(|application| {
                    application.declaring == operation.declaring
                        && application.name == operation.name
                })
            }))
    }

    /// ADR-027 ST-1 and TS-3: every application of `operation` at the
    /// thread observation `observed`, over the `pre` and `post` clauses
    /// whose checked identity `select` admits, counted against `budget`.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when the successor set cannot be known.
    pub(crate) fn apply_operation(
        &self,
        observed: &ModelSimState,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        budget: &mut CandidateCount,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Applications, ExpansionFailure> {
        self.apply_operation_matching(observed, operation, select, None, budget, ctx)
    }

    /// ST-16 and ST-17 need only the existence of a dispatch. Share the
    /// ST-11 walk so each argument vector is charged exactly once.
    #[implements("FR-893-AC-6")]
    pub(crate) fn apply_compensation(
        &self,
        observed: &ModelSimState,
        operation: &OperationRef<'_>,
        budget: &mut CandidateCount,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(bool, Applications), ExpansionFailure> {
        let dispatched = std::cell::Cell::new(false);
        let visit = |_: &ObjectReference, _: &[(String, Value)], _: &ModelTransition| {
            dispatched.set(true);
            Ok(std::ops::ControlFlow::Continue(()))
        };
        let mut walk = walk_of(self, observed, None, ctx)?;
        walk.dispatch_visitor = Some(&visit);
        let applications = self.apply_walk(&walk, operation, &|_| true, None, budget, None)?;
        Ok((dispatched.get(), applications))
    }

    /// Each environment outcome depends on the union of dispatch reads.
    /// Stop before post-state enumeration even if there is no valid post.
    #[implements("FR-893-AC-6")]
    pub(crate) fn compensation_dispatches(
        &self,
        observed: &ModelSimState,
        operation: &OperationRef<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelTransition>, ExpansionFailure> {
        let transitions = std::cell::RefCell::new(Vec::new());
        let visit = |_: &ObjectReference, _: &[(String, Value)], transition: &ModelTransition| {
            transitions.borrow_mut().push(transition.clone());
            Ok(std::ops::ControlFlow::Break(()))
        };
        let mut walk = walk_of(self, observed, None, ctx)?;
        walk.dispatch_visitor = Some(&visit);
        self.apply_walk(&walk, operation, &|_| true, None, &mut self.budget(), None)?;
        Ok(transitions.into_inner())
    }

    /// Enumerate calls using the ordinary operation loop, stopping after its
    /// selected preconditions, before any frame or post-state is computed.
    pub(crate) fn recommend_operation(
        &self,
        observed: &ModelSimState,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        budget: &mut CandidateCount,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Recommendations, ExpansionFailure> {
        let walk = walk_of(self, observed, None, ctx)?;
        let mut applications = Vec::new();
        let findings =
            self.recommend_walk(&walk, operation, select, budget, Some(&mut applications))?;
        Ok(Recommendations {
            applications,
            findings,
        })
    }

    /// Visit each original call whose selected preconditions hold, borrowing
    /// the supplied observation and the actual diagnostic constructor owner.
    /// Recommendation acceptance never evaluates a result or postcondition.
    ///
    /// # Errors
    /// Returns the first original expansion, construction or visitor stop;
    /// undecided preconditions retain their native ordered findings.
    ///
    pub(crate) fn visit_diagnostic_recommendations(
        &self,
        inputs: DiagnosticOperationInputs<'_, '_, '_, '_>,
        visitor: &super::walk::DiagnosticRecommendationVisitor<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelFinding>, ExpansionFailure> {
        let DiagnosticOperationInputs {
            observed,
            observation,
            identity,
            points,
            package_clauses,
            operation,
            select,
            budget,
            construct,
            construct_value,
            receiver_origin,
            clause_stop,
            clause_storage,
        } = inputs;
        let mut walk = diagnostic_walk_with_observation(
            self,
            observed,
            Cow::Borrowed(observation),
            None,
            construct_value,
            ctx,
        )?;
        walk.diagnostic_identity = Some(identity);
        walk.diagnostic_origin_constructor = Some(construct);
        walk.diagnostic_receiver_origin = Some(receiver_origin);
        walk.diagnostic_clause_stop = Some(clause_stop);
        walk.diagnostic_clause_storage = Some(clause_storage);
        walk.diagnostic_package_clauses = package_clauses;
        walk.diagnostic_points = Some(points);
        walk.diagnostic_recommendation_visitor = Some(visitor);
        self.recommend_walk(&walk, operation, select, budget, None)
    }

    /// The original native receiver/argument/precondition loop, shared with
    /// the ordinary owning recommendation interface. Its empty successor
    /// output slot is never populated by either recommendations-only branch.
    fn recommend_walk(
        &self,
        walk: &Walk<'_, '_, '_>,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        budget: &mut CandidateCount,
        mut recommendations: Option<&mut Vec<RecommendedApplication>>,
    ) -> Result<Vec<ModelFinding>, ExpansionFailure> {
        let mut contract = Vec::new();
        let mut successors = Vec::new();
        for row in &walk.rows {
            let Some(application) = self.application_at(row, operation, &walk.ctx())? else {
                continue;
            };
            let clauses = walk.selected(row, application, select)?;
            frames::apply(
                walk,
                row,
                application,
                &clauses,
                budget,
                frames::Outputs {
                    contract: &mut contract,
                    successors: &mut successors,
                    recommendations: recommendations.as_deref_mut(),
                    enabled: None,
                    enabled_transitions: None,
                    selected_transitions: None,
                    charged: None,
                },
            )?;
        }
        sorted_contract_findings_at(walk, contract)
    }

    /// As [`Self::apply_operation`], checking only candidate identities in
    /// `selected_transitions` when supplied. The full argument domain is
    /// still enumerated and charged against `budget`.
    pub(crate) fn apply_operation_matching(
        &self,
        observed: &ModelSimState,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        selected_transitions: Option<&std::collections::BTreeSet<ModelTransition>>,
        budget: &mut CandidateCount,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Applications, ExpansionFailure> {
        let walk = walk_of(self, observed, None, ctx)?;
        self.apply_walk(&walk, operation, select, selected_transitions, budget, None)
    }

    /// Visit every satisfying result/post-state alternative through the ordinary
    /// native selected-contract walk, before allocating a retained successor.
    /// The caller supplies its actual diagnostic-converted system, candidate
    /// count and borrowed-outcome visitor; no ordinary attempt memo is read.
    ///
    /// # Errors
    /// Returns the original native expansion or visitor stop. Undecided
    /// selected contracts retain their original findings in clause order.
    ///
    #[implements("FR-226-AC-7", "FR-226-AC-13", "FR-226-AC-16")]
    #[implements("FR-893-AC-6")]
    pub(crate) fn visit_diagnostic_operation(
        &self,
        inputs: DiagnosticOperationInputs<'_, '_, '_, '_>,
        dispatch: &super::walk::DispatchVisitor<'_>,
        visitor: &super::walk::DiagnosticOutcomeVisitor<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelFinding>, ExpansionFailure> {
        let DiagnosticOperationInputs {
            observed,
            observation,
            identity,
            points,
            package_clauses,
            operation,
            select,
            budget,
            construct,
            construct_value,
            receiver_origin,
            clause_stop,
            clause_storage,
        } = inputs;
        let mut walk = diagnostic_walk_with_observation(
            self,
            observed,
            Cow::Borrowed(observation),
            None,
            construct_value,
            ctx,
        )?;
        walk.result_policy = super::walk::ResultPolicy::AllResults;
        walk.dispatch_visitor = Some(dispatch);
        walk.diagnostic_outcome_visitor = Some(visitor);
        walk.diagnostic_origin_constructor = Some(construct);
        walk.diagnostic_receiver_origin = Some(receiver_origin);
        walk.diagnostic_clause_stop = Some(clause_stop);
        walk.diagnostic_clause_storage = Some(clause_storage);
        walk.diagnostic_package_clauses = package_clauses;
        walk.diagnostic_points = Some(points);
        walk.diagnostic_identity = Some(identity);
        self.apply_walk(&walk, operation, select, None, budget, None)
            .map(|applications| applications.findings)
    }

    /// Visit the original native choices of one supplied value type, with
    /// the same row, clock and observation authority as selected contracts.
    /// Values remain borrowed during the callback and are not accumulated.
    ///
    /// # Errors
    ///
    /// Returns the first original candidate, construction or visitor stop.
    #[implements("FR-226-AC-9", "FR-226-AC-13")]
    pub(crate) fn visit_diagnostic_values(
        &self,
        inputs: DiagnosticValueInputs<'_>,
        visitor: &dyn Fn(
            Value,
            fsl_semantics::model::object_environment::ReferenceOrigins,
            &mut CandidateCount,
        ) -> Result<(), ExpansionFailure>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        let DiagnosticValueInputs {
            observed,
            observation,
            identity,
            value_type,
            candidates,
            construct_origins,
            construct_value,
        } = inputs;
        let mut walk = diagnostic_walk_with_observation(
            self,
            observed,
            Cow::Borrowed(observation),
            None,
            construct_value,
            ctx,
        )?;
        walk.diagnostic_origin_constructor = Some(construct_origins);
        walk.diagnostic_identity = Some(identity);
        let (objects, populations) = walk.diagnostic_reference_choices()?;
        let domain = walk
            .attributed_value_domain(value_type, &objects, &populations)?
            .ok_or_else(|| stop(BROKEN))?;
        for index in 0..walk.diagnostic_domain_len(&domain)? {
            candidates.charge(&mut walk.ctx())?;
            let (value, origins) = walk
                .chosen_origins(&domain, index)?
                .ok_or_else(|| stop(BROKEN))?;
            visitor(value, origins, candidates)?;
        }
        Ok(())
    }

    /// Visit the ORIGINAL stored protocol OVER domain without rebuilding its
    /// reference choices from the supplied observation. The ordinary producer
    /// already admitted this domain and its exact finite cardinality.
    ///
    /// # Errors
    /// Preserves the original candidate, native constructor/origin or visitor
    /// stop. A stored cardinality/index disagreement is the native invariant.
    #[implements("FR-882-AC-3", "FR-226-AC-9", "FR-226-AC-13")]
    #[cfg(test)]
    pub(in crate::simulation) fn visit_diagnostic_over_values(
        &self,
        domain: &super::BoundedDomain,
        candidates: &mut CandidateCount,
        construct_origins: &super::walk::DiagnosticOriginConstructor<'_>,
        construct_value: &super::walk::DiagnosticValueConstructor<'_>,
        visitor: &dyn Fn(
            Value,
            fsl_semantics::model::object_environment::ReferenceOrigins,
        ) -> Result<(), ExpansionFailure>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        self.visit_diagnostic_over_values_with_counter(
            domain,
            candidates,
            construct_origins,
            construct_value,
            &|value, origins, _counter| visitor(value, origins),
            ctx,
        )
    }

    /// Visit that SAME original stored OVER loop, temporarily lending the
    /// actual unique candidate counter to its real native consumer. The loan
    /// follows nth/whole construction; no counter is copied, reset or deferred.
    ///
    /// # Errors
    /// The original chooser, counter, constructor/origin or native visitor stop.
    #[implements("FR-226-AC-13")]
    pub(in crate::simulation) fn visit_diagnostic_over_values_with_counter(
        &self,
        domain: &super::BoundedDomain,
        candidates: &mut CandidateCount,
        construct_origins: &super::walk::DiagnosticOriginConstructor<'_>,
        construct_value: &super::walk::DiagnosticValueConstructor<'_>,
        visitor: &dyn Fn(
            Value,
            fsl_semantics::model::object_environment::ReferenceOrigins,
            &mut CandidateCount,
        ) -> Result<(), ExpansionFailure>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), ExpansionFailure> {
        if self.diagnostic_budget.is_none() {
            return Err(stop(BROKEN));
        }
        for index in 0..domain.cardinality {
            candidates.charge(ctx)?;
            // Each candidate is built by the diagnostic's own constructor,
            // under the context and admission it lends the build.
            let mut origins = None;
            let value = construct_value(&mut |build, _session, _admission| {
                let Some((value, occurrences)) = domain.domain.nth_with_origins(index, build)?
                else {
                    return Ok(None);
                };
                origins = Some(occurrences);
                Ok(Some(value))
            })?;
            let (Some(value), Some(origins)) = (value, origins) else {
                return Err(stop(BROKEN));
            };
            visitor(value, construct_origins(origins)?, candidates)?;
        }
        Ok(())
    }

    /// [`Self::apply_operation_matching`] over the walk `walk`, recording in
    /// `charged`, when given, the candidates each enabled argument vector
    /// charged beyond its own count, by transition identity.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn apply_walk(
        &self,
        walk: &Walk<'_, '_, '_>,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        selected_transitions: Option<&std::collections::BTreeSet<ModelTransition>>,
        budget: &mut CandidateCount,
        mut charged: Option<&mut Vec<(ModelTransition, u64)>>,
    ) -> Result<Applications, ExpansionFailure> {
        let mut contract = Vec::new();
        let mut successors = Vec::new();
        for row in &walk.rows {
            let Some(application) = self.application_at(row, operation, &walk.ctx())? else {
                continue;
            };
            let clauses = walk.selected(row, application, select)?;
            frames::apply(
                walk,
                row,
                application,
                &clauses,
                budget,
                frames::Outputs {
                    contract: &mut contract,
                    successors: &mut successors,
                    recommendations: None,
                    enabled: None,
                    enabled_transitions: None,
                    selected_transitions,
                    charged: charged.as_deref_mut(),
                },
            )?;
        }
        Ok(Applications {
            successors,
            findings: sorted_contract_findings_at(walk, contract)?,
        })
    }

    /// FR-220 MA-1: the enabled transition identities over the walk `walk`,
    /// checking only candidate identities in `selected_transitions` when
    /// supplied. Candidate enumeration and budget charges still cover the
    /// full domain.
    fn enabled_walk(
        &self,
        walk: &Walk<'_, '_, '_>,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        selected_transitions: Option<&std::collections::BTreeSet<ModelTransition>>,
        budget: &mut CandidateCount,
    ) -> Result<Vec<ModelTransition>, ExpansionFailure> {
        let mut contract = Vec::new();
        let mut successors = Vec::new();
        let mut transitions = Vec::new();
        for row in &walk.rows {
            let Some(application) = self.application_at(row, operation, &walk.ctx())? else {
                continue;
            };
            let clauses = walk.selected(row, application, select)?;
            frames::apply(
                walk,
                row,
                application,
                &clauses,
                budget,
                frames::Outputs {
                    contract: &mut contract,
                    successors: &mut successors,
                    recommendations: None,
                    enabled: None,
                    enabled_transitions: Some(&mut transitions),
                    selected_transitions,
                    charged: None,
                },
            )?;
        }
        Ok(transitions)
    }

    /// ADR-027 PD-4: how the first application of `operation` at
    /// `observed`, in canonical order (receiver, then argument vector),
    /// reads the selected preconditions.
    ///
    /// # Errors
    ///
    /// An [`ExpansionFailure`] when an evaluation stops.
    pub(crate) fn first_application(
        &self,
        observed: &ModelSimState,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        ctx: &mut EvalContext<'_>,
    ) -> Result<FirstApplication, ExpansionFailure> {
        let rows = rows_of(self, observed.state(), ctx)?;
        let walk: Walk<'_, '_, '_> = walk_of(self, observed, None, ctx)?;
        for row in rows {
            let Some(application) = self.application_at(&row, operation, &walk.ctx())? else {
                continue;
            };
            let clauses = walk.selected(&row, application, select)?;
            return Ok(
                match frames::first_precondition(&walk, &row, application, &clauses)? {
                    None => FirstApplication::None,
                    Some((_, Some(clause))) => FirstApplication::Precondition(clause),
                    Some((transition, None)) => FirstApplication::Enabled(transition),
                },
            );
        }
        Ok(FirstApplication::None)
    }
}

/// An observed state's identity in the application memo: its key bytes and
/// anchor. `None` when the state has no key, which is then not remembered.
type ObservedIdentity = Option<(Vec<u8>, String)>;

/// A thread's observation of a model state with its memo identity, encoded
/// once however many attempts are applied to it.
pub(crate) struct Observed<'s> {
    state: Cow<'s, ModelSimState>,
    identity: ObservedIdentity,
    /// FR-120's synthesized observation of the state, once a body reads it.
    observation: OnceCell<Arc<Observation>>,
}

/// A field value as a departure from a base state names it. An integer or a
/// string is held as a copy made under the route's bounds, so the memo owns
/// it and its storage.
#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Held {
    Absent,
    Boolean(bool),
    Scalar(Scalar),
    Reference(ObjectReference),
}

/// An integer or string field value the memo owns, compared by value.
#[derive(Debug)]
struct Scalar(Value);

impl PartialEq for Scalar {
    fn eq(&self, other: &Self) -> bool {
        self.cmp(other).is_eq()
    }
}

impl Eq for Scalar {}

impl PartialOrd for Scalar {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Scalar {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        // Held::of builds a Scalar of an integer or a string only; integers
        // order before strings.
        match (&self.0, &other.0) {
            (Value::Integer(left), Value::Integer(right)) => left.cmp(right),
            (Value::String(left), Value::String(right)) => left.as_str().cmp(right.as_str()),
            (Value::Integer(_), _) => std::cmp::Ordering::Less,
            (_, Value::Integer(_)) => std::cmp::Ordering::Greater,
            _ => std::cmp::Ordering::Equal,
        }
    }
}

impl Held {
    /// `value` as a departure names it; `Ok(None)` for a value of another
    /// form.
    ///
    /// # Errors
    ///
    /// The stop of copying an integer or string under `bounds` and
    /// `storage`.
    fn of(
        value: Option<&Value>,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Option<Self>, filament_exact::Stop> {
        Ok(Some(match value {
            None => Self::Absent,
            Some(Value::Boolean(held)) => Self::Boolean(*held),
            Some(held @ (Value::Integer(_) | Value::String(_))) => {
                Self::Scalar(Scalar(held.checked_copy(bounds, storage)?))
            }
            Some(Value::Reference(held)) => Self::Reference(held.clone()),
            Some(_) => return Ok(None),
        }))
    }
}

/// Whether two field values are the same value: equal Booleans, integers,
/// strings or references, or one shared option, record, tuple, union or
/// collection. Two values this cannot tell apart may still be equal.
fn identical(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Boolean(left), Value::Boolean(right)) => left == right,
        (Value::Integer(left), Value::Integer(right)) => left == right,
        (Value::String(left), Value::String(right)) => left.as_str() == right.as_str(),
        (Value::Reference(left), Value::Reference(right)) => left == right,
        (Value::Option(left), Value::Option(right)) => ValueArc::ptr_eq(left, right),
        (Value::Composite(left), Value::Composite(right)) => ValueArc::ptr_eq(left, right),
        (Value::Union(left), Value::Union(right)) => ValueArc::ptr_eq(left, right),
        (Value::Collection(left), Value::Collection(right)) => ValueArc::ptr_eq(left, right),
        _ => false,
    }
}

/// How a model state departs from a base state with the same objects and
/// extents: each (population, object, field) whose value is not
/// [`identical`] to the base's, with the value the state holds there. Two
/// states with one departure from one base are the same state.
type Departure = Vec<(DeclarationKey, String, DeclarationKey, Held)>;

/// The departure of `state` from `base`; `None` when they differ in their
/// populations, objects, object types or extents, or in a field value
/// [`Held`] cannot name.
///
/// # Errors
///
/// The stop of copying a departed integer or string under `bounds` and
/// `storage`.
fn departure(
    base: &ModelState,
    state: &ModelState,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<Departure>, filament_exact::Stop> {
    if base.populations.len() != state.populations.len() || base.extents != state.extents {
        return Ok(None);
    }
    let mut departed = Vec::new();
    for ((population, before), (other, after)) in base.populations.iter().zip(&state.populations) {
        if population != other || before.len() != after.len() {
            return Ok(None);
        }
        for ((key, before), (other, after)) in before.iter().zip(after.iter()) {
            if key != other || before.type_identity != after.type_identity {
                return Ok(None);
            }
            let fields: BTreeSet<&DeclarationKey> =
                before.fields.keys().chain(after.fields.keys()).collect();
            for field in fields {
                let held = after.fields.get(field);
                match (before.fields.get(field), held) {
                    (Some(left), Some(right)) if identical(left, right) => {}
                    _ => {
                        let Some(held) = Held::of(held.map(|held| &**held), bounds, storage)?
                        else {
                            return Ok(None);
                        };
                        departed.push((population.clone(), key.to_string(), field.clone(), held));
                    }
                }
            }
        }
    }
    Ok(Some(departed))
}

/// The memo identities of the observations one expansion makes of the
/// model state `base`, by anchor and departure from `base`, so a state
/// observed again (by another thread, another attempt or another message of
/// the same value) is not encoded again.
pub(crate) struct ObservedIdentities<'b> {
    base: &'b ModelState,
    known: RefCell<BTreeMap<(String, Departure), ObservedIdentity>>,
}

impl<'b> ObservedIdentities<'b> {
    /// No identity yet of an observation of `base`.
    pub(crate) fn new(base: &'b ModelSimState) -> Self {
        Self {
            base: base.state(),
            known: RefCell::new(BTreeMap::new()),
        }
    }
}

impl Observed<'_> {
    /// The observed model state.
    pub(crate) fn state(&self) -> &ModelSimState {
        &self.state
    }
}

/// What one attempt's application of an observed state came to, beside the
/// observed state's identity: the attempt (its operation and the clauses it
/// selects are the attempt's alone), the transition identities the caller
/// checks, and whether only enabled identities were asked for.
type AppliedAt = (String, Option<BTreeSet<ModelTransition>>, bool);

/// A memoized application and the candidates it charged.
#[derive(Clone)]
enum AppliedKind {
    /// The applications, with the candidates each enabled argument vector
    /// charged beyond its own count, by transition identity.
    Applications(Arc<Applications>, Arc<[(ModelTransition, u64)]>),
    Enabled(Vec<ModelTransition>),
}

/// `all`, the applications of every argument vector, restricted to those
/// whose transition identity `selected` holds: what the application checking
/// only `selected` finds, since an unselected vector adds no successor and
/// no finding (FR-220 MA-1).
///
/// # Errors
///
/// `runtime_invariant`/`established-invariant-broken` for a contract
/// finding that names no transition.
fn restricted(
    all: &Applications,
    selected: &BTreeSet<ModelTransition>,
    ctx: &EvalContext<'_>,
) -> Result<Applications, ExpansionFailure> {
    let mut findings = Vec::new();
    for finding in &all.findings {
        let ModelFinding::ContractUndetermined { transition, .. } = finding else {
            return Err(stop(BROKEN));
        };
        if selected.contains(transition) {
            findings.push(finding.clone());
        }
    }
    Ok(Applications {
        successors: all
            .successors
            .iter()
            .filter(|applied| selected.contains(&applied.transition))
            .map(|applied| applied.checked_copy(ctx.bounds(), ctx.builder()))
            .collect::<Result<_, _>>()?,
        findings,
    })
}

/// The memoized applications of one run, by observed state identity, then by
/// attempt.
type AppliedByObservation = BTreeMap<(Vec<u8>, String), BTreeMap<AppliedAt, (AppliedKind, u64)>>;

/// The applications of one run's attempts. An application is a function of
/// the observed state, the attempt and the checked identities (each call
/// draws its own budget), so a state seen again gives the same result, and
/// the candidates it charged are charged again. So is a state's synthesized
/// observation. The system owns the memo, so it lives and dies with the run.
#[derive(Default)]
pub(crate) struct AppliedMemo {
    applied: Mutex<AppliedByObservation>,
    observations: Mutex<ObservationsByIdentity>,
    bounded: Mutex<BoundedExpansions>,
}

/// An expansion's observed state identity, omitted clause and whether it
/// omits invariants.
type BoundedAt = (Vec<u8>, String, Option<NodeKey>, bool);

/// The expansions of one run that stopped at the candidate bound. The bound
/// and the candidates charged toward it are the state's and the selection's
/// alone, so expanding one again only rebuilds up to the bound to reach the
/// same stop.
type BoundedExpansions = BTreeMap<BoundedAt, ExpansionFailure>;

/// The synthesized observations of one run, by observed state identity.
type ObservationsByIdentity = BTreeMap<(Vec<u8>, String), Arc<Observation>>;

impl<'a> ModelSystem<'a> {
    /// `state` as an observation the application memo identifies by its
    /// model key bytes and anchor.
    pub(crate) fn observed<'s>(&self, state: Cow<'s, ModelSimState>) -> Observed<'s> {
        let key = super::encode::model_key_tree(&self.model, state.state(), self.typing());
        let identity = self
            .canonical()
            .to_vec(
                &key,
                filament_canonical::Limits::new(super::identity_limits().input_bytes),
            )
            .ok()
            .map(|bytes| (bytes, format!("{:?}", state.anchor())));
        Observed {
            state,
            identity,
            observation: OnceCell::new(),
        }
    }

    /// The walk of `observed`, over the observation it holds or the memo
    /// remembers of its identity, or else a newly synthesized one.
    ///
    /// # Errors
    ///
    /// As [`walk_of`].
    #[implements("FR-226-AC-13")]
    fn walk_observed<'s, 'b>(
        &'s self,
        observed: &'s Observed<'_>,
        ctx: &'s mut EvalContext<'b>,
    ) -> Result<Walk<'s, 'a, 'b>, ExpansionFailure> {
        match self.remembered_observation(observed) {
            Some(observation) => {
                let rows = rows_of(self, observed.state().state(), ctx)?;
                Ok(Walk {
                    result_policy: super::walk::ResultPolicy::FirstResult,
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
                    key_policy: None,
                    ctx: RefCell::new(ctx),
                    system: self,
                    state: observed.state(),
                    observation: Cow::Borrowed(observation.as_ref()),
                    rows,
                    selected_cache: RefCell::new(BTreeMap::new()),
                    enforcement: None,
                    // Protocol attempts have no timed-profile selector authority.
                    // check_protocol_bounds runs the model's requires-bound
                    // preflight before an attempt can expand frames.
                    clock_selectors: None,
                    post_presence: None,
                    candidate_visitor: None,
                    omitted_preconditions: None,
                    visitor_stopped: std::cell::Cell::new(false),
                    plan_candidate_failure: RefCell::new(None),
                    retained_occurrences: std::cell::RefCell::new(filament_exact::Integer::one()),
                })
            }
            None => walk_of(self, observed.state(), None, ctx),
        }
    }

    /// The observation `observed` holds, or else the one the memo remembers
    /// of its identity, which it then holds.
    fn remembered_observation<'o>(
        &self,
        observed: &'o Observed<'_>,
    ) -> Option<&'o Arc<Observation>> {
        if let Some(observation) = observed.observation.get() {
            return Some(observation);
        }
        let identity = observed.identity.as_ref()?;
        let remembered = self.lock_observations().get(identity).cloned()?;
        Some(observed.observation.get_or_init(|| remembered))
    }

    /// Hold `observation`, synthesized of `observed`'s state, as its
    /// observation unless it holds one, remembering it by its identity.
    fn keep_observation<'o>(
        &self,
        observed: &'o Observed<'_>,
        observation: Observation,
    ) -> &'o Arc<Observation> {
        observed.observation.get_or_init(|| {
            let observation = Arc::new(observation);
            if let Some(identity) = &observed.identity {
                self.lock_observations()
                    .insert(identity.clone(), Arc::clone(&observation));
            }
            observation
        })
    }

    /// [`Self::observed`], reusing the identity of a state `identities`
    /// already holds.
    ///
    /// # Errors
    ///
    /// The stop of copying a departed integer or string into the memo key
    /// under `ctx`.
    pub(crate) fn observed_from<'s>(
        &self,
        state: Cow<'s, ModelSimState>,
        identities: &ObservedIdentities<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<Observed<'s>, ExpansionFailure> {
        let Some(departure) =
            departure(identities.base, state.state(), ctx.bounds(), ctx.builder())?
        else {
            return Ok(self.observed(state));
        };
        let key = (format!("{:?}", state.anchor()), departure);
        if let Some(identity) = identities.known.borrow().get(&key) {
            return Ok(Observed {
                state,
                identity: identity.clone(),
                observation: OnceCell::new(),
            });
        }
        let observed = self.observed(state);
        identities
            .known
            .borrow_mut()
            .insert(key, observed.identity.clone());
        Ok(observed)
    }

    /// [`Self::observation_of`] `observed`, built once per observation.
    ///
    /// # Errors
    ///
    /// As [`Self::observation_of`].
    pub(crate) fn observation_at<'o>(
        &self,
        observed: &'o Observed<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<&'o Observation, ExpansionFailure> {
        if let Some(observation) = self.remembered_observation(observed) {
            return Ok(observation);
        }
        let observation = self.observation_of(observed.state(), ctx)?;
        Ok(self.keep_observation(observed, observation))
    }

    /// [`Self::apply_operation_matching`] for the attempt `attempt`, whose
    /// `operation` and `select` it names, remembered per observed state.
    /// Checking only `selected_transitions` of a state whose every
    /// application is remembered restricts those applications, charging
    /// what the selected argument vectors charged.
    ///
    /// # Errors
    ///
    /// As [`Self::apply_operation_matching`].
    #[implements("FR-226-AC-13")]
    pub(crate) fn apply_attempt(
        &self,
        attempt: &str,
        observed: &Observed<'_>,
        operation: &OperationRef<'_>,
        (select, selected_transitions): (
            &dyn Fn(NodeKey) -> bool,
            Option<&BTreeSet<ModelTransition>>,
        ),
        budget: &mut CandidateCount,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Arc<Applications>, ExpansionFailure> {
        let at = (attempt.to_owned(), selected_transitions.cloned(), false);
        if let Some((AppliedKind::Applications(found, _), charged)) =
            self.remembered(&observed.identity, &at)
        {
            budget.charge_many(usize::try_from(charged).unwrap_or(usize::MAX), ctx)?;
            return Ok(found);
        }
        if let Some(selected) = selected_transitions {
            let every = (attempt.to_owned(), None, false);
            if let Some((AppliedKind::Applications(all, by_transition), charged)) =
                self.remembered(&observed.identity, &every)
            {
                let unselected: u64 = by_transition
                    .iter()
                    .filter(|(transition, _)| !selected.contains(transition))
                    .map(|(_, charged)| charged)
                    .sum();
                let charged = charged
                    .checked_sub(unselected)
                    .ok_or_else(|| stop(BROKEN))?;
                budget.charge_many(usize::try_from(charged).unwrap_or(usize::MAX), ctx)?;
                return Ok(Arc::new(restricted(&all, selected, ctx)?));
            }
        }
        let before = budget.used();
        let mut by_transition = Vec::new();
        let mut walk = self.walk_observed(observed, ctx)?;
        // Protocol attempts with a result constraint must consider every
        // value in the operation's result domain. The ordinary model walk
        // retains only its first satisfying result, which can make a free
        // Boolean result appear to be only `false` and incorrectly block an
        // attempt whose binder constraint admits `true`.
        walk.result_policy = super::walk::ResultPolicy::AllResults;
        let applications = self.apply_walk(
            &walk,
            operation,
            select,
            selected_transitions,
            budget,
            Some(&mut by_transition),
        );
        self.keep_observation(observed, walk.observation.into_owned());
        let applications = Arc::new(applications?);
        self.remember(
            &observed.identity,
            at,
            AppliedKind::Applications(Arc::clone(&applications), by_transition.into()),
            budget.used() - before,
        );
        Ok(applications)
    }

    /// FR-220 MA-1: the enabled transition identities of the attempt `attempt`,
    /// remembered per observed state.
    ///
    /// # Errors
    ///
    /// As [`Self::apply_operation_matching`].
    #[implements("FR-226-AC-13")]
    pub(crate) fn enabled_attempt(
        &self,
        attempt: &str,
        observed: &Observed<'_>,
        operation: &OperationRef<'_>,
        (select, selected_transitions): (
            &dyn Fn(NodeKey) -> bool,
            Option<&BTreeSet<ModelTransition>>,
        ),
        budget: &mut CandidateCount,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Vec<ModelTransition>, ExpansionFailure> {
        let at = (attempt.to_owned(), selected_transitions.cloned(), true);
        if let Some((AppliedKind::Enabled(found), charged)) =
            self.remembered(&observed.identity, &at)
        {
            budget.charge_many(usize::try_from(charged).unwrap_or(usize::MAX), ctx)?;
            return Ok(found);
        }
        let before = budget.used();
        let walk = self.walk_observed(observed, ctx)?;
        let enabled = self.enabled_walk(&walk, operation, select, selected_transitions, budget);
        self.keep_observation(observed, walk.observation.into_owned());
        let enabled = enabled?;
        self.remember(
            &observed.identity,
            at,
            AppliedKind::Enabled(enabled.clone()),
            budget.used() - before,
        );
        Ok(enabled)
    }

    fn lock_applied(&self) -> std::sync::MutexGuard<'_, AppliedByObservation> {
        self.applied
            .applied
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    fn lock_observations(&self) -> std::sync::MutexGuard<'_, ObservationsByIdentity> {
        self.applied
            .observations
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// Forget every memoized application, so a later expansion meets the
    /// state's cuts and findings again.
    pub(crate) fn forget_applications(&self) {
        self.lock_applied().clear();
        self.forget_bounded_expansions();
    }

    /// Forget every remembered candidate-bound stop. A stop holds only under
    /// the settings it was reached with, so each run that changes them
    /// forgets the earlier ones.
    pub(super) fn forget_bounded_expansions(&self) {
        self.lock_bounded().clear();
    }

    fn lock_bounded(&self) -> std::sync::MutexGuard<'_, BoundedExpansions> {
        self.applied
            .bounded
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    /// `expand`'s expansion of `state` under the selection, or the stop it
    /// already reached at the candidate bound in this run. A diagnostic
    /// budget charges each expansion, so such a run expands every time.
    ///
    /// # Errors
    ///
    /// The stop of `expand`, or of a cancelled or spent context.
    #[implements("FR-752-AC-13")]
    pub(super) fn remembering_bound<T>(
        &self,
        state: &ModelSimState,
        omitted_clause: Option<&NodeKey>,
        omit_invariants: bool,
        ctx: &mut EvalContext<'_>,
        expand: impl FnOnce(&mut EvalContext<'_>) -> Result<T, ExpansionFailure>,
    ) -> Result<T, ExpansionFailure> {
        if self.diagnostic_budget.is_some() {
            return expand(ctx);
        }
        let at = || -> Option<BoundedAt> {
            let (key, anchor) = self.observed(Cow::Borrowed(state)).identity?;
            Some((key, anchor, omitted_clause.cloned(), omit_invariants))
        };
        // No state is keyed until some expansion of the run has stopped.
        if !self.lock_bounded().is_empty() {
            if let Some(stopped) = at().and_then(|at| self.lock_bounded().get(&at).cloned()) {
                ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                return Err(stopped);
            }
        }
        let expanded = expand(ctx);
        if let Err(stop) = &expanded {
            if stop.limit() == Some(ExpansionLimit::MaxCandidates) {
                if let Some(at) = at() {
                    self.lock_bounded().insert(at, stop.clone());
                }
            }
        }
        expanded
    }

    /// The remembered application `at` of the observed state `identity`.
    fn remembered(
        &self,
        identity: &ObservedIdentity,
        at: &AppliedAt,
    ) -> Option<(AppliedKind, u64)> {
        let identity = identity.as_ref()?;
        let applied = self.lock_applied();
        let (kind, charged) = applied.get(identity)?.get(at)?;
        Some((kind.clone(), *charged))
    }

    /// Remember the application `at` of the observed state `identity`.
    fn remember(
        &self,
        identity: &ObservedIdentity,
        at: AppliedAt,
        kind: AppliedKind,
        charged: u64,
    ) {
        let Some(identity) = identity else {
            return;
        };
        let mut applied = self.lock_applied();
        if let Some(entries) = applied.get_mut(identity) {
            entries.insert(at, (kind, charged));
        } else {
            applied.insert(identity.clone(), BTreeMap::from([(at, (kind, charged))]));
        }
    }
}

#[cfg(test)]
mod tests {
    use std::borrow::Cow;
    use std::collections::BTreeSet;

    use filament_semantic_value::model_transition::ModelTransition;
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::super::walk::{rows_of, CandidateCount};
    use super::{Applications, OperationRef};
    use crate::context::{EvalContext, StorageSettings};
    use crate::simulation::expansion::ExpansionLimit;
    use filament_exact::{Bounds, Cancel};

    fn bounds() -> Bounds {
        Bounds::new(crate::test_support::value_limits(), Cancel::new())
    }

    fn context(bounds: &Bounds) -> EvalContext<'_> {
        EvalContext::route_root(
            bounds,
            filament_eval::StorageLimits {
                pending_bytes: 1 << 20,
                builder_bytes: 1 << 20,
            },
            StorageSettings {
                builder: "storage.builder_bytes",
                pending: "storage.session_bytes",
            },
        )
    }
    use crate::simulation::sampled::world::{initial, Model, Operation, World};

    /// One cell `c` whose `v: Int[0, 3]` is 0, and `set(n: Int[0, 3])`,
    /// whose postcondition `Put` makes `v` the argument.
    fn cells() -> Model {
        const PACKAGE: &str = "test/cells";
        let val = format!("ix://{PACKAGE}/Val");
        Model {
            package: PACKAGE,
            object: "Cell",
            population: "cells",
            key: "c",
            integers: vec![("Val", 0, 3)],
            fields: vec![("v", val.clone())],
            operations: vec![Operation {
                name: "set",
                parameters: vec![("n", val)],
                modifies: vec!["v"],
            }],
            body: "post Put using v on M::Cell::set { self.v = n }\n".to_owned(),
            initial: json!({"v": {"integer": "0"}}),
        }
    }

    /// The applications' transitions, arguments and post-states, and their
    /// findings.
    fn view(applications: &Applications) -> (Vec<String>, String) {
        let successors = applications
            .successors
            .iter()
            .map(|applied| {
                format!(
                    "{:?} {:?} {:?}",
                    applied.transition, applied.arguments, applied.state
                )
            })
            .collect();
        (successors, format!("{:?}", applications.findings))
    }

    /// FR-120's candidate budget: an attempt that checks only some argument
    /// vectors of a state whose every application the run remembers
    /// restricts the remembered application, and charges what applying only
    /// those vectors afresh charges. It completes under exactly that many
    /// candidates, with the fresh application's successors and findings, and
    /// stops naming `MaxCandidates` under one fewer.
    #[trace("TC-472", "FR-120-AC-21")]
    #[test]
    fn a_restricted_remembered_application_charges_what_a_fresh_one_does() {
        let world = World::new(&cells());
        let system = world.system();
        let state = initial(&system);
        let bounds = bounds();
        let mut ctx = context(&bounds);
        let [row] = <[_; 1]>::try_from(rows_of(&system, state.state(), &ctx).expect("rows"))
            .unwrap_or_else(|_| panic!("one cell"));
        let operation = OperationRef {
            declaring: row.type_id().clone(),
            name: "set",
            receiver: row.type_id().clone(),
        };
        let select = |_| true;

        let mut every = CandidateCount::new(u64::MAX);
        let all = system
            .apply_operation_matching(&state, &operation, &select, None, &mut every, &mut ctx)
            .expect("applies");
        let transitions: Vec<ModelTransition> = all
            .successors
            .iter()
            .map(|applied| applied.transition.clone())
            .collect();
        assert_eq!(transitions.len(), 4, "one successor per argument");
        let selected: BTreeSet<ModelTransition> = transitions[1..3].iter().cloned().collect();

        let mut alone = CandidateCount::new(u64::MAX);
        let fresh = system
            .apply_operation_matching(
                &state,
                &operation,
                &select,
                Some(&selected),
                &mut alone,
                &mut ctx,
            )
            .expect("applies");
        let charge = alone.used();
        assert!(charge < every.used(), "the unselected vectors charge");

        let observed = system.observed(Cow::Borrowed(&state));
        system
            .apply_attempt(
                "a",
                &observed,
                &operation,
                (&select, None),
                &mut CandidateCount::new(u64::MAX),
                &mut ctx,
            )
            .expect("applies");

        let mut exact = CandidateCount::new(charge);
        let restricted = system
            .apply_attempt(
                "a",
                &observed,
                &operation,
                (&select, Some(&selected)),
                &mut exact,
                &mut ctx,
            )
            .expect("the selected vectors' charge fits");
        assert_eq!(exact.used(), charge);
        assert_eq!(view(&restricted), view(&fresh));

        let stopped = system.apply_attempt(
            "a",
            &observed,
            &operation,
            (&select, Some(&selected)),
            &mut CandidateCount::new(charge - 1),
            &mut ctx,
        );
        assert_eq!(
            stopped.err().map(|stop| stop.limit()),
            Some(Some(ExpansionLimit::MaxCandidates))
        );
    }

    /// The original first-O result is moved into its model owner exactly at
    /// the first actual walk. Equal state contents do not borrow that authority;
    /// native applications/candidate counts remain the same on both paths.
    #[trace("FR-226-AC-13", "FR-220-AC-11")]
    #[test]
    fn the_retained_precheck_state_lends_its_original_observation_to_native_walks() {
        use super::super::walk::walk_of;
        let world = World::new(&cells());
        let system = world.system();
        assert!(system.precheck_native_observation.get().is_none());
        let bounds = bounds();
        let first = system
            .precheck_observation(&context(&bounds))
            .expect("original first native state")
            .expect("fixture has a first state");
        assert!(
            system.precheck_native_observation.get().is_none(),
            "merely pulling the state creates no extra observation"
        );
        let mut retained_ctx = context(&bounds);
        let retained =
            walk_of(&system, first, None, &mut retained_ctx).expect("original first walk");
        assert!(matches!(&retained.observation, Cow::Borrowed(_)));
        let original = retained.observation.as_ref();
        let mut repeated_ctx = context(&bounds);
        let repeated = walk_of(&system, first, None, &mut repeated_ctx)
            .expect("next original classifier walk");
        assert!(std::ptr::eq(original, repeated.observation.as_ref()));
        let equal_state = (*first).clone();
        let mut ordinary_ctx = context(&bounds);
        let ordinary = walk_of(&system, &equal_state, None, &mut ordinary_ctx)
            .expect("equal independent state");
        assert!(matches!(&ordinary.observation, Cow::Owned(_)));
        assert!(!std::ptr::eq(original, ordinary.observation.as_ref()));
        let mut ctx = context(&bounds);
        let [row] = <[_; 1]>::try_from(rows_of(&system, first.state(), &ctx).expect("native rows"))
            .unwrap_or_else(|_| panic!("one native Cell"));
        let operation = OperationRef {
            declaring: row.type_id().clone(),
            name: "set",
            receiver: row.type_id().clone(),
        };
        let mut retained_count = CandidateCount::new(u64::MAX);
        let retained_results = system
            .apply_operation_matching(
                first,
                &operation,
                &|_| true,
                None,
                &mut retained_count,
                &mut ctx,
            )
            .expect("retained-O applications");
        let mut ordinary_count = CandidateCount::new(u64::MAX);
        let ordinary_results = system
            .apply_operation_matching(
                &equal_state,
                &operation,
                &|_| true,
                None,
                &mut ordinary_count,
                &mut ctx,
            )
            .expect("ordinary applications");
        assert_eq!(view(&retained_results), view(&ordinary_results));
        assert_eq!(retained_count.used(), ordinary_count.used());
        assert_eq!(retained_results.successors.len(), 4);
        assert!(std::ptr::eq(
            original,
            system
                .native_precheck_observation(first, ctx.bounds(), ctx.builder())
                .expect("no stop")
                .expect("same owner")
                .as_ref()
                .expect("same original native observation")
        ));
    }

    /// Package H uses the exact first native O, without re-admitting it as a
    /// protocol snapshot. Equal objects and another admitted model do not
    /// inherit this authority; rejection precedes all diagnostic execution.
    #[trace("FR-226-AC-13", "FR-226-AC-16", "FR-533-AC-5")]
    #[test]
    fn package_native_history_frame_requires_its_original_state_and_observation() {
        use super::super::PackageModelInput;
        use filament_exact::{Cancel, Value};
        use fsl_foundation::budget::DiagnosticBudget;
        use fsl_foundation::diagnostic::{
            DiagnosticEvaluation, DiagnosticFrameError, ProtocolFrame,
        };
        use fsl_package::{BarePackage, BareSupply, EmitLimits, V2ReadLimits};
        use fsl_semantics::model::accounting::ModelNormalizationLimits;
        use fsl_semantics::model::object_environment::ReferenceOrigins;
        let mut model = cells();
        model.body.push_str(
            "protocol Frames using p over (c: M::Cell) on origin {\n\
             capture saved: Boolean = true;\n\
             role Observer on M::Cell;\n\
             run sequence Main { check Ready using v { true }; }\n\
             finish End as (finished: Boolean) { true };\n}\n",
        );
        let world = World::with_profiles(&model, &[("p", "filament.protocol.finite-global/v1")]);
        let read = fsl_package::read_evaluation_package(
            &world.package,
            fsl_semantics::library::LibraryName::new(world.package.checked().package_name())
                .expect("library name"),
            world.packages(),
            V2ReadLimits::fixture(),
            EmitLimits::fixture(),
        )
        .expect("strict package emission");
        let bounds = bounds();
        let ctx = context(&bounds);
        let identities = fsl_package_read::source_read::identity_rows(
            read.emission(),
            read.admitted(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("original emitted identity rows");
        let equality = fsl_package_read::source_read::equality_witness(
            read.emission(),
            read.admitted(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("original emitted equality witness");
        let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
            .execution_resources(&filament_exact::Cancel::new());
        let bare = BarePackage::new(read.admitted())
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &witness_bounds,
                &witness_storage,
            )
            .expect("authentic strict package owner");
        let input = PackageModelInput::of_bounded(
            &bare,
            world.packages(),
            ModelNormalizationLimits::default(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("actual package input");
        let system = world
            .admit_input(input.input(), 1_000_000)
            .expect("package native model");
        let state = system
            .precheck_observation(&ctx)
            .expect("original first state")
            .expect("fixture has a first state");
        let observation = system
            .native_precheck_observation(state, ctx.bounds(), ctx.builder())
            .expect("no stop")
            .expect("same first state")
            .as_ref()
            .expect("original native O");
        let (original_world, _) = system
            .precheck_package_context((state, observation))
            .expect("same authenticated original model context");
        assert!(std::ptr::eq(original_world, input.refinement_world()));
        let keys = world
            .package
            .checked()
            .protocol_node_keys("Frames")
            .expect("native protocol keys");
        let slot = bare
            .select_protocol_slot(
                &fsl_package_read::ProtocolSlotDescriptor::new(
                    keys.clause().expect("original clause key").clone(),
                    "captures".to_owned(),
                    Some(0),
                ),
                ctx.bounds(),
                ctx.builder(),
            )
            .expect("native selected capture");
        // Preparation is fixture setup, not evidence of paid cache admission.
        let projection = bare
            .project_protocol_slot(&slot, ctx.bounds(), ctx.builder())
            .expect("original reader projection");
        let global_slots = slot
            .sources()
            .iter()
            .map(|source| source.index() + 1)
            .max()
            .unwrap_or(0);
        let frame = || ProtocolFrame {
            frame: (0..global_slots).map(|_| None).collect(),
            reference_origins: (0..global_slots)
                .map(|_| ReferenceOrigins::default())
                .collect(),
            unavailable: Default::default(),
            binder_slots: slot
                .sources()
                .iter()
                .map(|source| (source.index(), source.binder().to_owned()))
                .collect(),
        };
        let invocation = (
            filament_eval::SessionLimits {
                live_occurrences: 4096,
                held: 0,
                held_frames: 0,
            },
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, crate::test_support::value_limits(), &cancel);
        let evaluated = system
            .evaluate_precheck_package_frame_diagnostic(
                (state, observation),
                (&slot, &projection),
                frame(),
                invocation,
                &owner,
            )
            .expect("same owner runs the original reader Machine");
        assert!(matches!(
            evaluated,
            DiagnosticEvaluation::Completed {
                value: Value::Boolean(true),
                ..
            }
        ));
        assert!(std::ptr::eq(
            observation,
            system
                .precheck_native_observation
                .get()
                .expect("retained original O")
                .as_ref()
                .expect("same admission")
        ));
        let equal_state = (*state).clone();
        let equal_observation = observation.clone();
        let foreign = world
            .admit_input(input.input(), 1_000_000)
            .expect("another genuine model");
        let foreign_state = foreign
            .precheck_observation(&ctx)
            .expect("other first state")
            .expect("fixture has a first state");
        let foreign_observation = foreign
            .native_precheck_observation(foreign_state, ctx.bounds(), ctx.builder())
            .expect("no stop")
            .expect("other state owner")
            .as_ref()
            .expect("other original O");
        let untouched = world
            .admit_input(input.input(), 1_000_000)
            .expect("another owner whose first-O has never been synthesized");
        assert!(untouched.precheck_native_observation.get().is_none());
        let before = owner.usage();
        for (receiver, current) in [
            (&system, (&equal_state, observation)),
            (&system, (state, &equal_observation)),
            (&system, (foreign_state, foreign_observation)),
            (&foreign, (state, observation)),
            (&untouched, (state, observation)),
        ] {
            assert!(matches!(
                receiver.evaluate_precheck_package_frame_diagnostic(
                    current,
                    (&slot, &projection),
                    frame(),
                    invocation,
                    &owner,
                ),
                Err(DiagnosticFrameError::Fault(_))
            ));
            assert_eq!(
                owner.usage(),
                before,
                "foreign authority is rejected before evaluation"
            );
        }
        assert!(
            untouched.precheck_native_observation.get().is_none(),
            "rejecting a foreign O never synthesizes another native observation"
        );
    }
}

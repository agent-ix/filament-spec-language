// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-027 TS-3: FR-120's one application function, as a protocol attempt
//! calls it. An attempt applies its operation to every receiver of its
//! receiver type and every argument vector, under the `pre` and `post`
//! clauses its `contracts` select, through the same `frames::apply`
//! [`ModelSystem`]'s own expansion calls; there is no second contract
//! evaluator.

use ix_trace_rs::implements;

use filament_exact::{EffectiveId, NodeKey, ObjectReference, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_semantics::model::observation::Observation;

use std::borrow::Cow;
use std::collections::BTreeSet;
use std::sync::Arc;

use super::walk::{
    diagnostic_walk_with_observation, rows_of, sorted_contract_findings_at, stop, walk_of, Applied,
    CandidateCount, Row, Walk,
};
use super::{contracts, frames, Application, ModelFinding, ModelSimState, ModelSystem, BROKEN};
use crate::simulation::expansion::ExpansionStop;

/// The operation an attempt applies (FR-114): the type that declares it, its
/// name, and the type of the attempt's receiver.
#[derive(Clone, Debug)]
pub(crate) struct OperationRef<'o> {
    /// The declaring type.
    pub(crate) declaring: EffectiveId,
    /// The operation's name.
    pub(crate) name: &'o str,
    /// The receiver type the attempt names.
    pub(crate) receiver: EffectiveId,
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
#[derive(Clone)]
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
    pub(crate) fn write_semantic_into<S: filament_canonical::Sink + ?Sized>(
        &self,
        state: &ModelSimState,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        budget: &mut dyn super::ModelKeyBudget,
        cancel: &filament_exact::Cancel,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), super::ModelKeyError> {
        super::encode::bounded::write_semantic_into(
            &self.model,
            state.state(),
            self.typing(),
            identity,
            budget,
            cancel,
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
    ) -> Result<Option<Vec<filament_exact::Value>>, ExpansionStop> {
        let references: Vec<_> = rows_of(self, state.state())?
            .into_iter()
            .map(|row| row.reference)
            .collect();
        if let filament_exact::ValueType::Composite(_) | filament_exact::ValueType::Enum(_) =
            value_type
        {
            // A Clock reference in the record ranges over this universe's
            // declared places, never over nothing; no candidates, no domain.
            let Some(clock_references) = self.clock_references_for(value_type, None)? else {
                return Ok(None);
            };
            return super::domain::composite_values_with_clock_references(
                value_type,
                &references,
                &clock_references,
                self.types,
                &self.record_orders,
                || budget.charge(),
            );
        }
        let Some(domain) = self.value_domain(value_type, &references)? else {
            return Ok(None);
        };
        let mut values = Vec::new();
        let mut index = 0u128;
        while let Some(value) = domain.nth(index) {
            budget.charge()?;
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
    ) -> Result<bool, ExpansionStop> {
        if !super::domain::enumerable_in(value_type, self.types) {
            return Ok(false);
        }
        self.clock_candidates_exist(value_type)
    }

    /// The child-index paths of the leaves of `value_type` that
    /// [`Self::enumerates`] refuses.
    pub(crate) fn unenumerable_paths(
        &self,
        value_type: &filament_exact::ValueType,
    ) -> Result<Vec<Vec<u32>>, ExpansionStop> {
        let mut paths = super::domain::unenumerable_paths(value_type, self.types);
        if !self.clock_candidates_exist(value_type)? {
            // The Clock leaves cannot be ranged here (no declaration authority,
            // or too many places), so they are the unenumerable ones.
            paths.extend(super::domain::clock_reference_paths(value_type, self.types));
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
    ) -> Result<Observation, ExpansionStop> {
        Ok(walk_of(self, state, None)?.observation.into_owned())
    }

    /// FR-120 "Invariants": the invariant findings of `state`.
    ///
    /// # Errors
    ///
    /// An [`ExpansionStop`] when an evaluation stops.
    pub(crate) fn invariant_findings(
        &self,
        state: &ModelSimState,
    ) -> Result<Vec<ModelFinding>, ExpansionStop> {
        contracts::invariants(&walk_of(self, state, None)?)
    }

    /// FR-634 "Invariant findings": the invariant findings of `state`
    /// evaluated alone, a broken clause evaluation reported undetermined.
    ///
    /// # Errors
    ///
    /// An [`ExpansionStop`] when the state cannot be read.
    pub(crate) fn invariant_findings_alone(
        &self,
        state: &ModelSimState,
    ) -> Result<Vec<ModelFinding>, ExpansionStop> {
        contracts::invariants_alone(&walk_of(self, state, None)?)
    }

    /// FR-752: the invariant finding of `state` for one checked clause only.
    pub(crate) fn invariant_finding_alone(
        &self,
        state: &ModelSimState,
        name: &str,
    ) -> Result<Vec<ModelFinding>, ExpansionStop> {
        contracts::invariant_alone(&walk_of(self, state, None)?, name)
    }

    /// The same native invariant evaluations without claiming an observation anchor.
    #[implements("FR-752-AC-22")]
    pub(super) fn invariant_values(
        &self,
        state: &ModelSimState,
        selected: Option<&str>,
    ) -> Result<Vec<(ObjectReference, contracts::ClauseEvaluationVerdict)>, ExpansionStop> {
        contracts::invariant_values(&walk_of(self, state, None)?, selected)
    }

    /// The application `operation` names at `row`, by its declaring type
    /// and name in the row's effective view.
    pub(super) fn application_at(
        &self,
        row: &Row,
        operation: &OperationRef<'_>,
    ) -> Option<&Application> {
        if !self
            .types
            .conforms(row.type_id().clone(), operation.receiver.clone())
        {
            return None;
        }
        self.applications
            .get(row.type_id())?
            .iter()
            .find(|application| {
                application.declaring == operation.declaring && application.name == operation.name
            })
    }

    /// ADR-027 ST-1 and TS-3: every application of `operation` at the
    /// thread observation `observed`, over the `pre` and `post` clauses
    /// whose checked identity `select` admits, counted against `budget`.
    ///
    /// # Errors
    ///
    /// An [`ExpansionStop`] when the successor set cannot be known.
    pub(crate) fn apply_operation(
        &self,
        observed: &ModelSimState,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        budget: &mut CandidateCount,
    ) -> Result<Applications, ExpansionStop> {
        self.apply_operation_matching(observed, operation, select, None, budget)
    }

    /// ST-16 and ST-17 need only the existence of a dispatch. Share the
    /// ST-11 walk so each argument vector is charged exactly once.
    #[implements("FR-893-AC-6")]
    pub(crate) fn apply_compensation(
        &self,
        observed: &ModelSimState,
        operation: &OperationRef<'_>,
        budget: &mut CandidateCount,
    ) -> Result<(bool, Applications), ExpansionStop> {
        let dispatched = std::cell::Cell::new(false);
        let visit = |_: &ObjectReference, _: &[(String, Value)], _: &ModelTransition| {
            dispatched.set(true);
            Ok(std::ops::ControlFlow::Continue(()))
        };
        let mut walk = walk_of(self, observed, None)?;
        walk.dispatch_visitor = Some(&visit);
        let applications = self.apply_walk(&walk, operation, &|_| true, None, budget)?;
        Ok((dispatched.get(), applications))
    }

    /// Each environment outcome depends on the union of dispatch reads.
    /// Stop before post-state enumeration even if there is no valid post.
    #[implements("FR-893-AC-6")]
    pub(crate) fn compensation_dispatches(
        &self,
        observed: &ModelSimState,
        operation: &OperationRef<'_>,
    ) -> Result<Vec<ModelTransition>, ExpansionStop> {
        let transitions = std::cell::RefCell::new(Vec::new());
        let visit = |_: &ObjectReference, _: &[(String, Value)], transition: &ModelTransition| {
            transitions.borrow_mut().push(transition.clone());
            Ok(std::ops::ControlFlow::Break(()))
        };
        let mut walk = walk_of(self, observed, None)?;
        walk.dispatch_visitor = Some(&visit);
        self.apply_walk(&walk, operation, &|_| true, None, &mut self.budget())?;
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
    ) -> Result<Recommendations, ExpansionStop> {
        let walk = walk_of(self, observed, None)?;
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
    ) -> Result<Vec<ModelFinding>, ExpansionStop> {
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
        walk: &Walk<'_, '_>,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        budget: &mut CandidateCount,
        mut recommendations: Option<&mut Vec<RecommendedApplication>>,
    ) -> Result<Vec<ModelFinding>, ExpansionStop> {
        let mut contract = Vec::new();
        let mut successors = Vec::new();
        for row in &walk.rows {
            let Some(application) = self.application_at(row, operation) else {
                continue;
            };
            let clauses = walk.selected(row, application, select);
            frames::apply(
                walk,
                row,
                application,
                &clauses,
                budget,
                frames::Outputs {
                    contract: &mut contract,
                    successors: &mut successors,
                    scratch: None,
                    recommendations: recommendations.as_deref_mut(),
                    enabled: None,
                    enabled_transitions: None,
                    selected_transitions: None,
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
    ) -> Result<Applications, ExpansionStop> {
        let walk = walk_of(self, observed, None)?;
        self.apply_walk(&walk, operation, select, selected_transitions, budget)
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
    ) -> Result<Vec<ModelFinding>, ExpansionStop> {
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
        self.apply_walk(&walk, operation, select, None, budget)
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
        ) -> Result<(), ExpansionStop>,
    ) -> Result<(), ExpansionStop> {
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
        )?;
        walk.diagnostic_origin_constructor = Some(construct_origins);
        walk.diagnostic_identity = Some(identity);
        let (objects, populations) = walk.diagnostic_reference_choices()?;
        let domain = walk
            .attributed_value_domain(value_type, &objects, &populations)?
            .ok_or_else(|| stop(BROKEN))?;
        for index in 0..walk.diagnostic_domain_len(&domain)? {
            candidates.charge()?;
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
        ) -> Result<(), ExpansionStop>,
    ) -> Result<(), ExpansionStop> {
        self.visit_diagnostic_over_values_with_counter(
            domain,
            candidates,
            construct_origins,
            construct_value,
            &|value, origins, _counter| visitor(value, origins),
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
        ) -> Result<(), ExpansionStop>,
    ) -> Result<(), ExpansionStop> {
        let accounting = self
            .diagnostic_budget
            .as_ref()
            .ok_or_else(|| stop(BROKEN))?;
        let record = |cause| {
            if let Err(original) = self.remember_diagnostic_stop(cause) {
                let mut first = accounting.stopped.lock().expect("diagnostic stop lock");
                if first.is_none() {
                    *first = Some(original);
                }
            }
        };
        let fund = |bytes, work| super::walk::fund_reference_origins(self, bytes, work);
        for index in 0..domain.cardinality {
            candidates.charge()?;
            let (value, origins) = domain
                .domain
                .nth_with_origins(
                    index,
                    &fund,
                    construct_value,
                    &record,
                    &Walk::origin_failure,
                )?
                .ok_or_else(|| stop(BROKEN))?;
            visitor(value, construct_origins(origins)?, candidates)?;
        }
        Ok(())
    }

    /// [`Self::apply_operation_matching`] over the walk `walk`.
    #[implements("FR-226-AC-13", "FR-226-AC-16")]
    fn apply_walk(
        &self,
        walk: &Walk<'_, '_>,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        selected_transitions: Option<&std::collections::BTreeSet<ModelTransition>>,
        budget: &mut CandidateCount,
    ) -> Result<Applications, ExpansionStop> {
        let mut contract = Vec::new();
        let mut successors = Vec::new();
        for row in &walk.rows {
            let Some(application) = self.application_at(row, operation) else {
                continue;
            };
            let clauses = walk.selected(row, application, select);
            frames::apply(
                walk,
                row,
                application,
                &clauses,
                budget,
                frames::Outputs {
                    contract: &mut contract,
                    successors: &mut successors,
                    scratch: None,
                    recommendations: None,
                    enabled: None,
                    enabled_transitions: None,
                    selected_transitions,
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
        walk: &Walk<'_, '_>,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        selected_transitions: Option<&std::collections::BTreeSet<ModelTransition>>,
        budget: &mut CandidateCount,
    ) -> Result<Vec<ModelTransition>, ExpansionStop> {
        let mut contract = Vec::new();
        let mut successors = Vec::new();
        let mut transitions = Vec::new();
        for row in &walk.rows {
            let Some(application) = self.application_at(row, operation) else {
                continue;
            };
            let clauses = walk.selected(row, application, select);
            frames::apply(
                walk,
                row,
                application,
                &clauses,
                budget,
                frames::Outputs {
                    contract: &mut contract,
                    successors: &mut successors,
                    scratch: None,
                    recommendations: None,
                    enabled: None,
                    enabled_transitions: Some(&mut transitions),
                    selected_transitions,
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
    /// An [`ExpansionStop`] when an evaluation stops.
    pub(crate) fn first_application(
        &self,
        observed: &ModelSimState,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
    ) -> Result<FirstApplication, ExpansionStop> {
        let walk: Walk<'_, '_> = walk_of(self, observed, None)?;
        for row in rows_of(self, observed.state())? {
            let Some(application) = self.application_at(&row, operation) else {
                continue;
            };
            let clauses = walk.selected(&row, application, select);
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

/// A thread's observed model state.
pub(crate) struct Observed<'s> {
    state: Cow<'s, ModelSimState>,
}

impl Observed<'_> {
    /// The observed model state.
    pub(crate) fn state(&self) -> &ModelSimState {
        &self.state
    }
}

impl<'a> ModelSystem<'a> {
    /// Wrap a thread's observed state.
    pub(crate) fn observed<'s>(&self, state: Cow<'s, ModelSimState>) -> Observed<'s> {
        Observed { state }
    }

    /// Read the observation of this state.
    ///
    /// # Errors
    ///
    /// As [`Self::observation_of`].
    pub(crate) fn observation_at<'o>(
        &self,
        observed: &'o Observed<'_>,
    ) -> Result<Cow<'o, Observation>, ExpansionStop> {
        self.observation_of(observed.state()).map(Cow::Owned)
    }

    /// Apply the selected operation and clauses to the observed state.
    ///
    /// # Errors
    ///
    /// As [`Self::apply_operation_matching`].
    #[implements("FR-226-AC-13")]
    pub(crate) fn apply_attempt(
        &self,
        observed: &Observed<'_>,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        selected_transitions: Option<&BTreeSet<ModelTransition>>,
        budget: &mut CandidateCount,
    ) -> Result<Arc<Applications>, ExpansionStop> {
        let mut walk = walk_of(self, observed.state(), None)?;
        // Protocol attempts with a result constraint must consider every
        // value in the operation's result domain.
        walk.result_policy = super::walk::ResultPolicy::AllResults;
        self.apply_walk(&walk, operation, select, selected_transitions, budget)
            .map(Arc::new)
    }

    /// FR-220 MA-1: the enabled transition identities of the selected attempt.
    ///
    /// # Errors
    ///
    /// As [`Self::apply_operation_matching`].
    #[implements("FR-226-AC-13")]
    pub(crate) fn enabled_attempt(
        &self,
        observed: &Observed<'_>,
        operation: &OperationRef<'_>,
        select: &dyn Fn(NodeKey) -> bool,
        selected_transitions: Option<&BTreeSet<ModelTransition>>,
        budget: &mut CandidateCount,
    ) -> Result<Vec<ModelTransition>, ExpansionStop> {
        let walk = walk_of(self, observed.state(), None)?;
        self.enabled_walk(&walk, operation, select, selected_transitions, budget)
    }
}

#[cfg(test)]
mod tests {
    use std::borrow::Cow;
    use std::collections::BTreeSet;

    use filament_exact::{LimitKind, WorkScope};
    use filament_semantic_value::model_transition::ModelTransition;
    use ix_trace_rs::trace;
    use serde_json::json;

    use super::super::walk::{rows_of, CandidateCount};
    use super::{Applications, OperationRef};
    use crate::simulation::expansion::ExpansionLimit;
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

    #[trace("FR-120-AC-35", "FR-226-AC-13")]
    #[test]
    fn repeated_attempt_reaches_an_unfunded_clause() {
        let mut model = cells();
        model
            .body
            .push_str("pre NonNegative using v on M::Cell::set { n >= 0 }\n");
        let world = World::new(&model);
        let mut system = world.system();
        let state = initial(&system);
        let rows = rows_of(&system, state.state()).expect("rows");
        let [row] = rows.as_slice() else {
            panic!("one cell");
        };
        let operation = OperationRef {
            declaring: row.type_id().clone(),
            name: "set",
            receiver: row.type_id().clone(),
        };
        let warm = system.observed(Cow::Borrowed(&state));
        let apply = |system: &super::ModelSystem<'_>,
                     observed: &super::Observed<'_>,
                     budget: &mut CandidateCount| {
            system.apply_attempt(observed, &operation, &|_| true, None, budget)
        };
        apply(&system, &warm, &mut CandidateCount::new(u64::MAX))
            .expect("initial application is funded");
        let mut limits = system.meter_limits();
        limits.work_units = 0;
        let scope = WorkScope::new(limits);
        system.probability_work = Some(scope.clone());
        let cold = system.observed(Cow::Borrowed(&state));
        for observed in [&cold, &warm] {
            let mut budget = CandidateCount::new(u64::MAX);
            let Err(denied) = apply(&system, observed, &mut budget) else {
                panic!("the first clause is unfunded");
            };
            assert_eq!(
                denied.limit,
                Some(ExpansionLimit::EvaluationMeter(LimitKind::WorkUnits))
            );
            assert_eq!(budget.used(), 1);
        }
        assert_eq!(scope.consumed_work(), 0);
    }

    /// FR-120's candidate budget: an attempt that checks only some argument
    /// vectors of a previously visited state charges what applying only
    /// those vectors afresh charges. It completes under exactly that many
    /// candidates, with the fresh application's successors and findings, and
    /// stops naming `MaxCandidates` under one fewer.
    #[trace("TC-472", "FR-120-AC-21")]
    #[test]
    fn a_restricted_application_charges_what_a_fresh_one_does() {
        let world = World::new(&cells());
        let system = world.system();
        let state = initial(&system);
        let [row] = <[_; 1]>::try_from(rows_of(&system, state.state()).expect("rows"))
            .unwrap_or_else(|_| panic!("one cell"));
        let operation = OperationRef {
            declaring: row.type_id().clone(),
            name: "set",
            receiver: row.type_id().clone(),
        };
        let select = |_| true;

        let mut every = CandidateCount::new(u64::MAX);
        let all = system
            .apply_operation_matching(&state, &operation, &select, None, &mut every)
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
            .apply_operation_matching(&state, &operation, &select, Some(&selected), &mut alone)
            .expect("applies");
        let charge = alone.used();
        assert!(charge < every.used(), "the unselected vectors charge");

        let observed = system.observed(Cow::Borrowed(&state));
        system
            .apply_attempt(
                &observed,
                &operation,
                &select,
                None,
                &mut CandidateCount::new(u64::MAX),
            )
            .expect("applies");

        let mut exact = CandidateCount::new(charge);
        let restricted = system
            .apply_attempt(&observed, &operation, &select, Some(&selected), &mut exact)
            .expect("the selected vectors' charge fits");
        assert_eq!(exact.used(), charge);
        assert_eq!(view(&restricted), view(&fresh));

        let stopped = system.apply_attempt(
            &observed,
            &operation,
            &select,
            Some(&selected),
            &mut CandidateCount::new(charge - 1),
        );
        assert_eq!(
            stopped.err().map(|stop| stop.limit),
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
        let first = system
            .precheck_observation()
            .expect("original first native state")
            .expect("fixture has a first state");
        assert!(
            system.precheck_native_observation.get().is_none(),
            "merely pulling the state creates no extra observation"
        );
        let retained = walk_of(&system, first, None).expect("original first walk");
        assert!(matches!(&retained.observation, Cow::Borrowed(_)));
        let original = retained.observation.as_ref();
        let repeated = walk_of(&system, first, None).expect("next original classifier walk");
        assert!(std::ptr::eq(original, repeated.observation.as_ref()));
        let equal_state = (*first).clone();
        let ordinary = walk_of(&system, &equal_state, None).expect("equal independent state");
        assert!(matches!(&ordinary.observation, Cow::Owned(_)));
        assert!(!std::ptr::eq(original, ordinary.observation.as_ref()));
        let [row] = <[_; 1]>::try_from(rows_of(&system, first.state()).expect("native rows"))
            .unwrap_or_else(|_| panic!("one native Cell"));
        let operation = OperationRef {
            declaring: row.type_id().clone(),
            name: "set",
            receiver: row.type_id().clone(),
        };
        let mut retained_count = CandidateCount::new(u64::MAX);
        let retained_results = system
            .apply_operation_matching(first, &operation, &|_| true, None, &mut retained_count)
            .expect("retained-O applications");
        let mut ordinary_count = CandidateCount::new(u64::MAX);
        let ordinary_results = system
            .apply_operation_matching(
                &equal_state,
                &operation,
                &|_| true,
                None,
                &mut ordinary_count,
            )
            .expect("ordinary applications");
        assert_eq!(view(&retained_results), view(&ordinary_results));
        assert_eq!(retained_count.used(), ordinary_count.used());
        assert_eq!(retained_results.successors.len(), 4);
        assert!(std::ptr::eq(
            original,
            system
                .native_precheck_observation(first)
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
        let identities = fsl_package_read::source_read::identity_rows(
            read.emission(),
            read.admitted(),
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("original emitted identity rows");
        let equality = fsl_package_read::source_read::equality_witness(
            read.emission(),
            read.admitted(),
            &mut V2ReadLimits::fixture().native_join_budget(),
        )
        .expect("original emitted equality witness");
        let bare = BarePackage::new(read.admitted())
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: Some(&equality),
                },
                &mut V2ReadLimits::fixture().native_join_budget(),
            )
            .expect("authentic strict package owner");
        let input =
            PackageModelInput::of(&bare, world.packages(), ModelNormalizationLimits::default())
                .expect("actual package input");
        let system = world
            .admit_input(input.input(), 1_000_000)
            .expect("package native model");
        let state = system
            .precheck_observation()
            .expect("original first state")
            .expect("fixture has a first state");
        let observation = system
            .native_precheck_observation(state)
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
            .select_protocol_slot(&fsl_package_read::ProtocolSlotDescriptor::new(
                keys.clause().expect("original clause key").clone(),
                "captures".to_owned(),
                Some(0),
            ))
            .expect("native selected capture");
        // Preparation is fixture setup, not evidence of paid cache admission.
        let projection = bare
            .project_protocol_slot(&slot)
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
            },
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        );
        let cancel = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, system.meter(), &cancel);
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
            .precheck_observation()
            .expect("other first state")
            .expect("fixture has a first state");
        let foreign_observation = foreign
            .native_precheck_observation(foreign_state)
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

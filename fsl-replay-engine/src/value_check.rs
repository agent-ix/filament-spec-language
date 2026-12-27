// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-483 and FR-484: the native evaluation of one assignment for the
//! `value-validity` check arm.
//!
//! The arm decides a claim over a checked package by evaluating the claim's
//! function at assignments of its parameters through the S6a seam
//! (`CheckedPackage::call`), the same evaluator that replays a counterexample
//! (FR-098). This module owns that evaluation, so the arm in `fsl-engine-arms`
//! and the replay of the arm's counterexample run one code path over one
//! package:
//!
//! * [`ValueTarget::select`] reads the claim's function and occurrence and
//!   refuses a claim that selects no form ([`ValueCheckSelection::NoForm`]);
//! * [`ValueTarget::evaluate`] evaluates one [`Assignment`] and reports a
//!   [`ValueCheckVerdict`];
//! * [`ValueTarget::replay`] re-evaluates a violating assignment and returns
//!   a [`ReproducedViolation`] only when the same violation recurs. That
//!   token is the only evidence `settle::value_check::refuted_by_assignment`
//!   accepts, so an arm cannot report `refuted` for a candidate its native
//!   replay did not reproduce (FR-483 "Counterexample and evidence kind").
//!
//! Two claim forms are evaluated:
//!
//! * `clause`: a `Boolean` function declaration's `declaration` occurrence.
//!   The goal holds at an assignment when the function completes `true`; it
//!   is violated when the function completes `false` or has no value
//!   ([`Violation::undefined`] names the innermost undefined occurrence, which
//!   lies in the callee's body when the undefinedness is inside a function
//!   application, because the evaluator reports the innermost location).
//! * `scalar-operation`: a `value-validity` requirement record the function
//!   owns. The evaluator records each operator occurrence that completed.
//!   The goal is violated when the call stops undefined at the record's own
//!   site, holds when the occurrence completed, and is not decisive when the
//!   call path never reached it.

pub use fsl_replay_base::proof_result::claim_forms::ClaimForm;
mod induction;
use filament_checked::model::capability::Capability;
use filament_eval::{CallFailure, FamilyOutcome};
use filament_exact::{
    Bounds, CollectionKind, CollectionType, IntegerInterval, NodeKey, Outcome, SemanticStop, Stop,
    StorageBudget, Undefined, Value, ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::value::{ApplicationObservationOptions, CheckedPackageEvaluation};
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::{QualifiedName, QualifiedNameError};
use fsl_package::{AnalysisView, BarePackage, BareSelectionFailure, CheckedPackage};
use fsl_semantics::model::object_environment::ObjectEnvironment;
pub(crate) use induction::InductionBody;
pub use induction::InductionObligation;
#[cfg(feature = "test-support")]
pub use induction::{
    NativeInductionCheck, NativeInductionFinding, NativeInductionQualification,
    NativeInductionQualificationRefusal,
};
use std::sync::Arc;

use fsl_replay_base::outcome::label::{self, kernel_undefined_reason};
use ix_trace_rs::implements;

use fsl_replay_base::value_check::vocabulary;
pub use vocabulary::{
    Assignment, ParameterDomain, UndefinedAt, UnsupportedDomain, ValueCheckVerdict, Violation,
    DEFAULT_MAX_CASES,
};

/// A replay's result: the reproduced violation or its absence, or the
/// stop that ended the replay; the function-body cases it evaluated; and
/// whether the case budget ran out.
pub type Replayed = (Result<Option<ReproducedViolation>, label::Stop>, u64, bool);

/// A violation the native replay reproduced: the only evidence of a
/// `refuted` arm outcome.
#[derive(Debug)]
pub struct ReproducedViolation {
    assignment: Assignment,
    violation: Violation,
    package_wire: Option<
        Result<
            serde_json::Value,
            fsl_replay_base::outcome::counterexample::CounterexampleWireError,
        >,
    >,
}

impl ReproducedViolation {
    /// The violating assignment, in the target's parameter order.
    pub fn assignment(&self) -> &[Value] {
        &self.assignment
    }

    /// The violation the replay reproduced.
    pub fn violation(&self) -> &Violation {
        &self.violation
    }

    /// The assignment encoded with package-authenticated declarations, when replayed from bytes.
    pub fn package_wire(
        &self,
    ) -> Option<
        &Result<
            serde_json::Value,
            fsl_replay_base::outcome::counterexample::CounterexampleWireError,
        >,
    > {
        self.package_wire.as_ref()
    }
}

/// Why a claim selects no evaluable target.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueCheckSelection {
    /// The claim's node and occurrence select none of the forms, or select a
    /// node the package does not hold: `declined` `invalid-input` (FSpec
    /// FR-483 "The check input").
    NoForm,
    /// The package lacks a node the form requires: `declined`
    /// `incomplete-input`.
    MissingNode,
    /// A broken invariant of the checked package; the item settles `failed`.
    Fault(InternalFault),
    /// A stop of the caller's bounds while the target was read: carried to
    /// the caller's route, never a selection verdict.
    Stopped(fsl_foundation::stop_record::StopRecord),
}

pub(super) fn selected_stop(stop: Stop) -> ValueCheckSelection {
    match StopRecord::from_kernel(stop, fsl_replay_spine::route::BUILDER_BYTES_SETTING) {
        Ok(record) => ValueCheckSelection::Stopped(record),
        Err(_) => ValueCheckSelection::Fault(InternalFault::new(
            "value-check",
            "selection-stop-is-portable",
        )),
    }
}

/// Why a claim of an admitted package selects no evaluable target.
#[derive(Debug)]
pub enum PackageSelection {
    /// The claim selects no form, or the package breaks an invariant, as on
    /// the source route.
    Selection(ValueCheckSelection),
    /// The package's function does not project to an evaluator form: a
    /// parameter or result type, or a body operation, the reader has no form
    /// for.
    Unread(BareSelectionFailure),
    /// The typed row retains node-held references without an authoritative holder.
    UnresolvedRequirementHolder,
}

/// One parameter of the claim's function.
#[derive(Debug)]
pub struct TargetParameter {
    node: NodeKey,
    domain: ParameterDomain,
    integer_set: Option<ValueType>,
}

impl TargetParameter {
    fn new(
        node: NodeKey,
        domain: ParameterDomain,
        value_type: &ValueType,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let integer_set = match value_type {
            ValueType::Collection(collection)
                if collection.kind() == CollectionKind::Set
                    && matches!(collection.element(), ValueType::Integer | ValueType::Int(_)) =>
            {
                Some(value_type.checked_copy(bounds, storage)?)
            }
            _ => None,
        };
        Ok(Self {
            node,
            domain,
            integer_set,
        })
    }

    /// The declared integer set type for this parameter, when present. The
    /// finite native check still cannot enumerate this parameter.
    pub fn integer_set(&self) -> Option<&CollectionType> {
        match &self.integer_set {
            Some(ValueType::Collection(collection)) => Some(collection),
            _ => None,
        }
    }

    /// The parameter's node.
    pub fn node(&self) -> NodeKey {
        self.node.clone()
    }

    /// The parameter's wire node id.
    pub fn wire(&self) -> NodeKey {
        self.node.clone()
    }

    /// The values the parameter ranges over.
    pub fn domain(&self) -> &ParameterDomain {
        &self.domain
    }
}

/// The package a target evaluates over.
#[derive(Clone, Copy)]
enum Evaluator<'p> {
    /// The source route's checked package.
    Source(&'p CheckedPackage),
    /// The package route's admitted package read (FR-940).
    Package(&'p BarePackage<'p>),
}

impl Evaluator<'_> {
    fn call_observing_applications(
        self,
        function: &QualifiedName,
        arguments: Vec<Value>,
        objects: &ObjectEnvironment,
        ctx: &mut EvalContext<'_>,
        options: ApplicationObservationOptions,
    ) -> fsl_eval::value::ApplicationObservation {
        match self {
            Self::Source(package) => {
                package.call_observing_applications(function, arguments, objects, ctx, options)
            }
            Self::Package(package) => {
                package.call_observing_applications(function, arguments, objects, ctx, options)
            }
        }
    }
}

/// Where an undefined evaluation's location is mapped to an occurrence.
enum Loci<'p> {
    /// The checked graph's occurrences.
    Source(&'p CheckedPackage),
    /// The applications the admitted `body_locations` rows locate.
    Package(Vec<(Location, OccurrenceKey)>),
}

/// A claim's function, form and parameter domains over one checked package,
/// on the source route or over an admitted package read (FR-940).
pub struct ValueTarget<'p> {
    evaluator: Evaluator<'p>,
    loci: Loci<'p>,
    name: QualifiedName,
    form: ClaimForm,
    claim: OccurrenceKey,
    claim_location: Option<Location>,
    result_bound: Option<ValueType>,
    extent: Option<fsl_semantics::family::ClaimExtent>,
    parameters: Vec<TargetParameter>,
    scalar_smt_identity: Arc<()>,
    induction: Option<Box<InductionObligation>>,
}

impl<'p> ValueTarget<'p> {
    /// The source-checked evaluator and graph for an authentic scalar SMT
    /// selection. Admitted package readers are handled by the package route
    /// rather than manufacturing source identities.
    pub(crate) fn scalar_smt_source(
        &self,
    ) -> Option<(
        &'p filament_checked::CheckedGraph,
        filament_checked::CheckedNode<'p>,
    )> {
        let Evaluator::Source(package) = self.evaluator else {
            return None;
        };
        let graph = package.checked();
        let function = graph.functions().callable(&self.name.render_dotted())?;
        let state = graph
            .functions()
            .function_by_identity(function.identity())?;
        Some((graph, state.body()))
    }

    /// Opaque identity for an FR-1065 query bound to this exact target and
    /// its retained package, profile, and definition context.
    pub(crate) fn scalar_smt_identity(&self) -> Arc<()> {
        Arc::clone(&self.scalar_smt_identity)
    }

    /// The target of the claim at `claim` of the function named `function`.
    ///
    /// A `Boolean` function's body expression node at occurrence role
    /// `declaration` or `claim` is a `clause`; an
    /// occurrence a `value-validity` requirement record of the function keys
    /// is a `scalar-operation`. Every other occurrence selects no form.
    ///
    /// # Errors
    ///
    /// [`ValueCheckSelection`] names why the claim selects no evaluable target.
    #[implements("FR-1065-AC-6", "FSpec-FR-347-AC-1")]
    pub fn select(
        package: &'p CheckedPackage,
        function: &str,
        claim: &OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, ValueCheckSelection> {
        let graph = package.checker_record();
        let fault =
            |invariant| ValueCheckSelection::Fault(InternalFault::new("value-check", invariant));
        let callable = graph
            .checked()
            .functions()
            .callable(function)
            .ok_or(ValueCheckSelection::NoForm)?;
        let name =
            QualifiedName::unqualified(function, bounds, storage).map_err(|error| match error {
                QualifiedNameError::Stopped(stop) => selected_stop(stop),
                QualifiedNameError::Invalid(_) => fault("function-name-is-an-identifier"),
            })?;
        let semantic = graph.semantic_graph();
        let parameters = semantic
            .node(callable.identity().clone())
            .and_then(|node| node.function_parameters())
            .ok_or_else(|| fault("callable-identity-is-a-function-node"))?;
        if parameters.len() != callable.parameters().len() {
            return Err(fault("function-node-parameters-match-signature"));
        }
        // FR-484 "Forms" and FSpec FR-290: a clause is a Boolean `expression`
        // node at occurrence role `claim` or `declaration`; for a `Boolean`
        // function that node is its body. Either role selects the one clause.
        let is_clause_key = semantic
            .node(callable.identity().clone())
            .and_then(|node| node.function_body())
            .is_some_and(|body| {
                *claim.node() == body
                    && ["declaration", "claim"].contains(&claim.origin().role().as_str())
                    && graph
                        .checked()
                        .occurrences()
                        .resolve(&body, claim.origin())
                        .is_some()
            });
        let form = if is_clause_key {
            if *callable.result() != ValueType::Boolean {
                return Err(ValueCheckSelection::NoForm);
            }
            ClaimForm::Clause
        } else {
            let owned = graph.requirements().get(claim).is_some_and(|record| {
                record.requirements().kind() == Capability::ValueValidity
                    && record.owner() == Some(function)
            });
            if !owned {
                return Err(ValueCheckSelection::NoForm);
            }
            semantic
                .node(claim.node().clone())
                .ok_or(ValueCheckSelection::MissingNode)?;
            graph
                .checked()
                .occurrences()
                .resolve(&claim.node().clone(), claim.origin())
                .ok_or(ValueCheckSelection::MissingNode)?;
            ClaimForm::ScalarOperation
        };
        let types = graph.scope().types();
        let parameters = parameters
            .into_iter()
            .zip(callable.parameters())
            .map(|(node, (_, value_type))| {
                TargetParameter::new(
                    node,
                    parameter_domain(value_type, types, bounds, storage)?,
                    value_type,
                    bounds,
                    storage,
                )
            })
            .collect::<Result<_, Stop>>()
            .map_err(selected_stop)?;
        let claim_location = graph
            .checked()
            .occurrences()
            .resolve(&claim.node().clone(), claim.origin())
            .cloned();
        // A shared body node can carry a sibling property's occurrence.
        if form == ClaimForm::Clause && !graph.inductions().is_empty() {
            use filament_semantic_value::location::ExpressionOwner;
            if !matches!(
                claim_location.as_ref().map(|location| &location.origin),
                Some(ExpressionOwner::Body { function: owner, .. }) if owner == function
            ) {
                return Err(ValueCheckSelection::NoForm);
            }
        }
        let result_bound = graph
            .requirements()
            .get(claim)
            .filter(|_| form == ClaimForm::ScalarOperation)
            .map(|record| {
                record
                    .result_bound()
                    .value_type()
                    .checked_copy(bounds, storage)
            })
            .transpose()
            .map_err(selected_stop)?;
        Ok(Self {
            evaluator: Evaluator::Source(package),
            induction: induction::source(package, form, callable.identity(), bounds, storage)?,
            loci: Loci::Source(package),
            name,
            form,
            claim: claim.clone(),
            claim_location,
            result_bound,
            extent: None,
            parameters,
            scalar_smt_identity: Arc::new(()),
        })
    }

    /// Select a Boolean value clause or an owned scalar-operation record
    /// from the admitted package's function, requirement and location rows.
    /// The operation keeps its recorded result bound and exact occurrence;
    /// a non-Boolean function's own declaration selects no form.
    ///
    /// # Errors
    ///
    /// [`PackageSelection::Selection`] as [`Self::select`];
    /// [`PackageSelection::Unread`] when the package's function does not
    /// project (its types or body have no evaluator form).
    #[implements("FR-940-AC-71", "FSpec-FR-347-AC-1")]
    pub fn select_package(
        package: &'p BarePackage<'p>,
        function: &fsl_package::ValueFunction,
        claim: &OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, PackageSelection> {
        let stopped = |stop| PackageSelection::Selection(selected_stop(stop));
        let node_key = |node| package.node_key(node, bounds, storage);
        let fault = |invariant| {
            PackageSelection::Selection(ValueCheckSelection::Fault(InternalFault::new(
                "value-check",
                invariant,
            )))
        };
        let body = package
            .value_function_body(function, bounds, storage)
            .map_err(unread)?
            .ok_or(PackageSelection::Selection(ValueCheckSelection::NoForm))?;
        let projection = package
            .project_value_function(function, bounds, storage)
            .map_err(unread)?
            .ok_or(PackageSelection::Selection(ValueCheckSelection::NoForm))?;
        let selected = projection
            .selected_function()
            .ok_or_else(|| fault("projection-selects-its-function"))?;
        let name = QualifiedName::unqualified(&function.name, bounds, storage).map_err(
            |error| match error {
                QualifiedNameError::Stopped(stop) => stopped(stop),
                QualifiedNameError::Invalid(_) => fault("function-name-is-an-identifier"),
            },
        )?;
        let is_clause_key = *claim.node() == body.node
            && ["declaration", "claim"].contains(&claim.origin().role().as_str())
            && body.occurrences.contains(claim);
        // Every node-key read below is bounded; a stop is carried, never read
        // as an unresolved holder or an absent record.
        if !is_clause_key {
            for row in package.requirement_items() {
                let Some(record) = value_validity_record(row) else {
                    continue;
                };
                if node_key(&record.owner).map_err(stopped)?.as_ref() != Some(selected.node) {
                    continue;
                }
                let mut unresolved = node_key(&row.claim).map_err(stopped)?.is_none()
                    || node_key(&record.application).map_err(stopped)?.is_none()
                    || node_key(&record.result_bound).map_err(stopped)?.is_none();
                for guard in package.package().path_condition(record).iter() {
                    unresolved = unresolved || node_key(guard.guard).map_err(stopped)?.is_none();
                }
                if unresolved {
                    return Err(PackageSelection::UnresolvedRequirementHolder);
                }
            }
        }
        let mut record = None;
        for row in package.requirement_items() {
            let owned = match value_validity_record(row) {
                Some(found) => {
                    node_key(&found.owner).map_err(stopped)?.as_ref() == Some(selected.node)
                }
                None => false,
            };
            if owned
                && row.occurrence.role == filament_contract_model::CheckedOccurrenceRole::Expression
                && row.occurrence.ordinal == claim.origin().ordinal()
                && row.kind == filament_contract_model::CapabilityKind::ValueValidity
                && node_key(&row.claim).map_err(stopped)?.as_ref() == Some(claim.node())
            {
                record = Some(row);
                break;
            }
        }
        let form = if is_clause_key {
            if *selected.result_type != ValueType::Boolean {
                return Err(PackageSelection::Selection(ValueCheckSelection::NoForm));
            }
            ClaimForm::Clause
        } else if record.is_some() {
            ClaimForm::ScalarOperation
        } else {
            return Err(PackageSelection::Selection(ValueCheckSelection::NoForm));
        };
        let induction = induction::admitted(package, form, &function.node, bounds, storage)?;
        if induction.is_some()
            && !package
                .value_function_clause(function, bounds, storage)
                .map_err(stopped)?
                .is_some_and(|clause| clause.occurrences.contains(claim))
        {
            return Err(PackageSelection::Selection(ValueCheckSelection::NoForm));
        }
        let world = package
            .world(bounds, storage)
            .map_err(|failure| match unread(failure) {
                PackageSelection::Selection(ValueCheckSelection::Stopped(stop)) => {
                    PackageSelection::Selection(ValueCheckSelection::Stopped(stop))
                }
                _ => fault("package-world-reads"),
            })?;
        let parameters = selected
            .parameters
            .iter()
            .map(|parameter| {
                TargetParameter::new(
                    parameter.node.clone(),
                    parameter_domain(&parameter.value_type, world.types(), bounds, storage)?,
                    &parameter.value_type,
                    bounds,
                    storage,
                )
            })
            .collect::<Result<_, Stop>>()
            .map_err(stopped)?;
        let roots: Vec<(NodeKey, &ValueType)> = selected
            .parameters
            .iter()
            .map(|parameter| (parameter.node.clone(), &parameter.value_type))
            .collect();
        // A type that does not classify has no extent; a stop is carried.
        let extent = match fsl_semantics::family::requirements::classify_extent(
            &roots,
            world.types(),
            u64::MAX,
            bounds,
            storage,
        ) {
            Ok(extent) => Some(extent),
            Err(fsl_semantics::family::requirements::ClassifyFailure::Stopped(stop)) => {
                return Err(stopped(stop))
            }
            Err(_) => None,
        };
        let result_bound = record
            .and_then(value_validity_record)
            .map(|record| {
                package
                    .exact_type_projections()
                    .get(&record.result_bound)
                    .and_then(|projection| projection.as_ref().ok())
                    .ok_or_else(|| fault("record-result-bound-has-exact-type"))?
                    .value_type()
                    .checked_copy(bounds, storage)
                    .map_err(stopped)
            })
            .transpose()?;
        let claim_location = projection
            .located_applications()
            .find(|(_, occurrence)| *occurrence == claim)
            .map(|(location, _)| location.clone());
        if form == ClaimForm::ScalarOperation && claim_location.is_none() {
            return Err(PackageSelection::Selection(
                ValueCheckSelection::MissingNode,
            ));
        }
        let loci = projection
            .located_applications()
            .filter(|(_, occurrence)| occurrence.origin().role().as_str() == "expression")
            .map(|(location, occurrence)| (location.clone(), occurrence.clone()))
            .collect();
        Ok(Self {
            evaluator: Evaluator::Package(package),
            induction,
            loci: Loci::Package(loci),
            name,
            form,
            claim: claim.clone(),
            claim_location,
            result_bound,
            extent,
            parameters,
            scalar_smt_identity: Arc::new(()),
        })
    }

    /// The extent of the Boolean value clause an admitted package's target
    /// is, from its parameter domains; `None` on the source route, which
    /// reads it from its checked graph, and for types that do not classify.
    pub fn clause_extent(&self) -> Option<&fsl_semantics::family::ClaimExtent> {
        self.extent.as_ref()
    }

    /// This target with the integer parameter at `node` restricted to
    /// `interval` (a `ProofBound` of kind `integer-range`, FSpec FR-483
    /// "The check input"). A restriction that leaves no value empties the
    /// parameter's domain. A bound on a parameter that is not an integer one
    /// changes nothing. The restricted interval is retained under the caller's
    /// bounds and storage.
    ///
    /// # Errors
    ///
    /// The kernel stop retaining the interval raised.
    #[implements("FSpec-FR-483-AC-2", "FSpec-FR-484-AC-8", "FR-1065-AC-6")]
    pub fn bounded(
        mut self,
        node: NodeKey,
        interval: &IntegerInterval,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let mut changed = false;
        for parameter in &mut self.parameters {
            if parameter.node != node {
                continue;
            }
            match &mut parameter.domain {
                ParameterDomain::Integers(declared) => {
                    *declared = match declared.take() {
                        Some(declared) => intersect(&declared, interval, bounds, storage)?,
                        None => None,
                    };
                    changed = true;
                }
                ParameterDomain::Unbounded => {
                    parameter.domain =
                        ParameterDomain::Integers(Some(interval.checked_copy(bounds, storage)?));
                    changed = true;
                }
                ParameterDomain::Boolean
                | ParameterDomain::Values(_)
                | ParameterDomain::Union(_)
                | ParameterDomain::Unsupported(_) => {}
            }
        }
        if changed {
            self.scalar_smt_identity = Arc::new(());
        }
        Ok(self)
    }

    /// The claim's form.
    pub fn form(&self) -> ClaimForm {
        self.form
    }

    /// The FR-349 technique named by the original checked value target.
    #[implements("FR-075-AC-25", "FSpec-FR-349-AC-2")]
    pub fn solver_obligation_form(&self) -> Option<fsl_foundation::ObligationForm> {
        use filament_checked::node::{NodeKind, Visit};
        use fsl_foundation::ObligationForm;

        if self.induction().is_some() {
            return Some(ObligationForm::Induction);
        }
        match self.form() {
            ClaimForm::Clause => self.scalar_smt_source().and_then(|(_, root)| {
                matches!(
                    root.kind(),
                    NodeKind::Query {
                        visit: Visit::Forall | Visit::Exists,
                        ..
                    }
                )
                .then_some(ObligationForm::Quantification)
            }),
            ClaimForm::ScalarOperation => matches!(self.result_bound(), Some(ValueType::Integer))
                .then_some(ObligationForm::MathematicalInteger),
        }
    }

    /// The result domain recorded for a scalar-operation claim, if it has one.
    pub fn result_bound(&self) -> Option<&ValueType> {
        self.result_bound.as_ref()
    }

    /// The claim's `{node, occurrence}`, the locus of every `where`.
    pub fn claim(&self) -> &OccurrenceKey {
        &self.claim
    }

    /// The checked function whose body contains this target.
    pub fn function_name(&self) -> &QualifiedName {
        &self.name
    }

    /// The function's parameters, in declared order.
    pub fn parameters(&self) -> &[TargetParameter] {
        &self.parameters
    }

    /// Encode an assignment using the admitted package's authentic enum identities.
    /// Source targets defer to their checked scope at settlement. A stop of
    /// the encoding is carried as [`CounterexampleWireError::Stopped`].
    ///
    /// [`CounterexampleWireError::Stopped`]: fsl_replay_base::outcome::counterexample::CounterexampleWireError::Stopped
    pub fn package_assignment_wire(
        &self,
        assignment: &[Value],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Option<
        Result<
            serde_json::Value,
            fsl_replay_base::outcome::counterexample::CounterexampleWireError,
        >,
    > {
        self.assignment_wire(&self.parameters, assignment, bounds, storage)
    }

    #[implements("FSpec-FR-347-AC-3")]
    fn assignment_wire(
        &self,
        parameters: &[TargetParameter],
        assignment: &[Value],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Option<
        Result<
            serde_json::Value,
            fsl_replay_base::outcome::counterexample::CounterexampleWireError,
        >,
    > {
        use fsl_replay_base::outcome::counterexample::CounterexampleWireError;
        let Evaluator::Package(package) = self.evaluator else {
            return None;
        };
        Some((|| {
            let world =
                package
                    .world(bounds, storage)
                    .map_err(|failure| match unread(failure) {
                        PackageSelection::Selection(ValueCheckSelection::Stopped(stop)) => {
                            CounterexampleWireError::Stopped(stop)
                        }
                        _ => CounterexampleWireError::Unspelled("value-check scope"),
                    })?;
            let mut values = Vec::with_capacity(parameters.len());
            for (parameter, value) in parameters.iter().zip(assignment) {
                values.push(serde_json::json!({
                    "parameter": fsl_foundation::node_wire::node_key_to_json(
                        &parameter.node,
                        bounds,
                        storage,
                    )
                    .map_err(|stop| match StopRecord::from_kernel(
                        stop,
                        fsl_replay_spine::route::BUILDER_BYTES_SETTING,
                    ) {
                        Ok(record) => CounterexampleWireError::Stopped(record),
                        Err(failure) => CounterexampleWireError::KernelFailure(failure),
                    })?,
                    "value": fsl_eval::simulation::model::package_value_json(
                        value,
                        world.types(),
                        world.enum_members(),
                    )
                    .ok_or(CounterexampleWireError::Unspelled("assignment value"))?,
                }));
            }
            Ok(serde_json::json!({"type": "assignments", "values": values}))
        })())
    }

    /// Evaluate the claim at `assignment`, under the caller's route context.
    ///
    /// # Errors
    ///
    /// An [`InternalFault`] when the evaluator breaks one of its invariants
    /// or `assignment` does not fit the target's parameters.
    #[implements("FR-255-AC-47")]
    pub fn evaluate(
        &self,
        assignment: &[Value],
        ctx: &mut EvalContext<'_>,
    ) -> Result<ValueCheckVerdict, InternalFault> {
        self.evaluate_with_case_budget(assignment, ctx, DEFAULT_MAX_CASES)
            .map(|(verdict, _)| verdict)
    }

    /// Evaluate `assignment` under a limit on value-function body
    /// evaluations. The returned count lets the check arm charge nested
    /// callees to the same `max_cases` budget as parameter assignments.
    /// A stop of the caller's bounds is the verdict
    /// [`ValueCheckVerdict::Stopped`], carried as the stop it is.
    #[deny(clippy::wildcard_enum_match_arm)]
    pub fn evaluate_with_case_budget(
        &self,
        assignment: &[Value],
        ctx: &mut EvalContext<'_>,
        function_case_limit: u64,
    ) -> Result<(ValueCheckVerdict, u64), InternalFault> {
        if function_case_limit == 0 {
            return Ok((ValueCheckVerdict::CaseLimit, 0));
        }
        let arguments = match copy_values(assignment, ctx.bounds(), ctx.builder()) {
            Ok(arguments) => arguments,
            Err(stop) => return Ok((ValueCheckVerdict::Stopped(carried(ctx, stop, None)?), 0)),
        };
        let objects = ObjectEnvironment::default().with_unresolved_references();
        let call = self.evaluator.call_observing_applications(
            &self.name,
            arguments,
            &objects,
            ctx,
            ApplicationObservationOptions {
                function_case_limit,
            },
        );
        let observed = call.observed;
        let unavailable_imported_call = call.unavailable_imported_call;
        let function_evaluations = call.function_evaluations;
        let function_case_limit_reached = call.function_case_limit_reached;
        let stopped = |verdict: label::Stop| {
            Ok::<_, InternalFault>((ValueCheckVerdict::Stopped(verdict), function_evaluations))
        };
        let evaluation = match call.evaluation {
            Ok(evaluation) => evaluation,
            Err(CallFailure::Fault(_)) if function_case_limit_reached => {
                return Ok((ValueCheckVerdict::CaseLimit, function_evaluations));
            }
            Err(CallFailure::Fault(_)) if unavailable_imported_call => {
                return Ok((ValueCheckVerdict::CallNotEvaluable, function_evaluations));
            }
            Err(CallFailure::Cancelled(cause)) => return stopped(label::Stop::Cancelled(cause)),
            Err(CallFailure::Storage { stop, .. }) => return stopped(carried(ctx, stop, None)?),
            Err(CallFailure::Input(
                filament_semantic_value::call::InputRefusal::UnknownFunction(_),
            )) => return Ok((ValueCheckVerdict::CallNotEvaluable, function_evaluations)),
            Err(CallFailure::Fault(fault)) => return Err(fault),
            Err(
                CallFailure::Input(_)
                | CallFailure::Admission(_)
                | CallFailure::Body(_)
                | CallFailure::Supplied(_)
                | CallFailure::UnsupportedHelper(_)
                | CallFailure::Unsupported(_)
                | CallFailure::Limit(_),
            ) => {
                return Err(InternalFault::new(
                    "value-check",
                    "assignment-is-admitted-by-the-call",
                ))
            }
        };
        if function_case_limit_reached {
            return Ok((ValueCheckVerdict::CaseLimit, function_evaluations));
        }
        if let Some(cause) = ctx.bounds().cancel().tripped() {
            return stopped(label::Stop::Cancelled(cause));
        }
        let target_location = self.claim_location.as_ref();
        let result_bound = self.result_bound.as_ref();
        let target_value = target_location.and_then(|target| {
            observed
                .iter()
                .find(|(at, _)| at == target)
                .map(|(_, value)| value)
        });
        let reached = target_value.is_some();
        let out_of_bound = match result_bound.zip(target_value) {
            Some((bound, value)) => match bound.admits(value, ctx.bounds(), ctx.builder()) {
                Ok(admitted) => !admitted,
                Err(stop) => return stopped(carried(ctx, stop, None)?),
            },
            None => false,
        };
        let scalar_result = || {
            if out_of_bound {
                ValueCheckVerdict::Violated(Violation {
                    undefined: Some(UndefinedAt {
                        locus: self.claim.clone(),
                        reason: "integer-out-of-range",
                    }),
                })
            } else {
                ValueCheckVerdict::Holds
            }
        };
        let filament_eval::Evaluation {
            outcome,
            location,
            stop: at,
            ..
        } = evaluation;
        let verdict = match (outcome, self.form) {
            (
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true))),
                ClaimForm::Clause,
            ) => ValueCheckVerdict::Holds,
            (
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false))),
                ClaimForm::Clause,
            ) => ValueCheckVerdict::Violated(Violation { undefined: None }),
            (FamilyOutcome::Evaluated(Outcome::Completed(_)), ClaimForm::ScalarOperation) => {
                if reached {
                    scalar_result()
                } else {
                    ValueCheckVerdict::NotDecisive
                }
            }
            (FamilyOutcome::Evaluated(Outcome::Completed(_)), ClaimForm::Clause) => {
                return Err(InternalFault::new(
                    "value-check",
                    "boolean-function-completes-a-boolean",
                ))
            }
            (
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                    SemanticStop::Undefined(reason),
                ))),
                form,
            ) => {
                let found = location
                    .as_ref()
                    .and_then(|location| self.locus_of(location));
                match (form, found) {
                    (ClaimForm::Clause, Some(locus)) => ValueCheckVerdict::Violated(Violation {
                        undefined: Some(UndefinedAt {
                            locus,
                            reason: undefined_reason(reason),
                        }),
                    }),
                    (ClaimForm::Clause, None) => ValueCheckVerdict::Unlocated,
                    (ClaimForm::ScalarOperation, Some(locus)) if locus == self.claim => {
                        ValueCheckVerdict::Violated(Violation {
                            undefined: Some(UndefinedAt {
                                locus,
                                reason: undefined_reason(reason),
                            }),
                        })
                    }
                    (ClaimForm::ScalarOperation, _) if reached => scalar_result(),
                    (ClaimForm::ScalarOperation, _) => ValueCheckVerdict::NotDecisive,
                }
            }
            (FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(_))), form) => {
                if form == ClaimForm::ScalarOperation && reached {
                    scalar_result()
                } else {
                    ValueCheckVerdict::Refused
                }
            }
            (FamilyOutcome::Evaluated(Outcome::Stopped(_)), ClaimForm::ScalarOperation)
                if reached =>
            {
                scalar_result()
            }
            (FamilyOutcome::Evaluated(Outcome::Stopped(stop)), _) => {
                ValueCheckVerdict::Stopped(carried(ctx, stop, at.as_deref())?)
            }
            (FamilyOutcome::FamilyEvaluated(_), ClaimForm::ScalarOperation) if reached => {
                scalar_result()
            }
            (FamilyOutcome::FamilyEvaluated(_), _) => ValueCheckVerdict::Refused,
            #[cfg(seam_probe_replay_downstream)]
            (FamilyOutcome::__SeamProbe, _) => {
                unreachable!("never constructed outside the probe build")
            }
        };
        Ok((verdict, function_evaluations))
    }

    /// Whether `assignment` is one of the target's assignments: one value
    /// per parameter, each of the parameter's type and within its domain.
    #[implements("FR-1065-AC-11")]
    pub fn admits(&self, assignment: &[Value]) -> bool {
        assignment.len() == self.parameters.len()
            && assignment
                .iter()
                .zip(&self.parameters)
                .all(|(value, parameter)| match (value, &parameter.domain) {
                    (Value::Boolean(_), ParameterDomain::Boolean) => true,
                    (Value::Integer(n), ParameterDomain::Integers(Some(interval))) => {
                        n >= interval.lower() && n <= interval.upper()
                    }
                    // A mathematical `Integer` has no bound to leave: a
                    // counterexample an unbounded backend reports (FSpec
                    // FR-147-AC-7, AC-8) replays at its own integers, never
                    // narrowed to an `Int[..]` (FR-495-AC-5).
                    (Value::Integer(_), ParameterDomain::Unbounded) => true,
                    (Value::Collection(value), ParameterDomain::Unsupported(_)) => parameter
                        .integer_set()
                        .is_some_and(|declared| declared == value.collection_type()),
                    (value, ParameterDomain::Values(values)) => {
                        values.iter().any(|candidate| same_value(candidate, value))
                    }
                    (Value::Union(union), ParameterDomain::Union(cases)) => cases
                        .iter()
                        .find(|(member, _)| {
                            member.declaration() == union.declaration()
                                && member.variant() == union.member().variant()
                        })
                        .is_some_and(|(_, domains)| {
                            union.payload().len() == domains.len()
                                && union
                                    .payload()
                                    .iter()
                                    .zip(domains)
                                    .all(|(value, domain)| value_in_domain(value, domain))
                        }),
                    _ => false,
                })
    }

    /// Replay `assignment` through the native evaluator: the violation it
    /// reproduces, or `None` when the evaluator does not violate the goal at
    /// it, or violates it differently from `expected` (FSpec FR-483: the
    /// verdict and cause are compared, never the counterexample).
    ///
    /// # Errors
    ///
    /// As [`Self::evaluate`].
    #[implements("FR-255-AC-47")]
    pub fn replay(
        &self,
        assignment: &[Value],
        expected: &Violation,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Option<ReproducedViolation>, label::Stop>, InternalFault> {
        self.replay_with_case_budget(assignment, expected, ctx, DEFAULT_MAX_CASES)
            .map(|(reproduced, _, _)| reproduced)
    }

    /// Replay a candidate under a remaining function-body case budget. A
    /// reproduced violation retains its assignment copied under the caller's
    /// bounds. A stop of the replay, or of that copy, is the inner `Err`:
    /// carried, never read as a reproduction or its absence.
    pub fn replay_with_case_budget(
        &self,
        assignment: &[Value],
        expected: &Violation,
        ctx: &mut EvalContext<'_>,
        function_case_limit: u64,
    ) -> Result<Replayed, InternalFault> {
        if !self.admits(assignment) {
            return Ok((Ok(None), 0, false));
        }
        let (verdict, function_evaluations) =
            self.evaluate_with_case_budget(assignment, ctx, function_case_limit)?;
        let case_limit = matches!(verdict, ValueCheckVerdict::CaseLimit);
        Ok((
            match verdict {
                ValueCheckVerdict::Violated(found) if found == *expected => {
                    match copy_values(assignment, ctx.bounds(), ctx.builder()) {
                        Ok(assignment) => Ok(Some(ReproducedViolation {
                            package_wire: self.package_assignment_wire(
                                &assignment,
                                ctx.bounds(),
                                ctx.builder(),
                            ),
                            assignment,
                            violation: found,
                        })),
                        Err(stop) => Err(carried(ctx, stop, None)?),
                    }
                }
                ValueCheckVerdict::Stopped(stop) => Err(stop),
                ValueCheckVerdict::Violated(_)
                | ValueCheckVerdict::Holds
                | ValueCheckVerdict::NotDecisive
                | ValueCheckVerdict::CallNotEvaluable
                | ValueCheckVerdict::CaseLimit
                | ValueCheckVerdict::Refused
                | ValueCheckVerdict::Unlocated => Ok(None),
            },
            function_evaluations,
            case_limit,
        ))
    }

    /// The `{node, occurrence}` the evaluator's `location` stands for, as
    /// [`fsl_eval::value::expression_locus`] reads it for a source package.
    /// `None` when no candidate or more than one remains.
    fn locus_of(&self, location: &Location) -> Option<OccurrenceKey> {
        match &self.loci {
            Loci::Source(package) => fsl_eval::value::expression_locus(package, location),
            Loci::Package(applications) => {
                let mut found: Vec<&OccurrenceKey> = applications
                    .iter()
                    .filter(|(at, _)| at == location)
                    .map(|(_, occurrence)| occurrence)
                    .collect();
                found.sort();
                found.dedup();
                match found.as_slice() {
                    [only] => Some((*only).clone()),
                    _ => None,
                }
            }
        }
    }
}

/// A package read failure as the selection refusal: a stop of the caller's
/// bounds is carried as [`ValueCheckSelection::Stopped`], never read as an
/// unprojected function.
fn unread(failure: BareSelectionFailure) -> PackageSelection {
    let stop = match &failure {
        BareSelectionFailure::Slot(fsl_package::SlotSelectionFailure::Stopped(stop)) => {
            Some(stop.clone())
        }
        BareSelectionFailure::NativeJoin(join) => join.stop().cloned(),
        _ => None,
    };
    match stop {
        Some(stop) => PackageSelection::Selection(selected_stop(stop)),
        None => PackageSelection::Unread(failure),
    }
}

/// The enumerable domain for a claim parameter. Primitive numeric and union
/// payload domains stay lazy; enum domains retain their finite checked values.
/// Every retained interval, member and type read is bounded by the caller's
/// bounds and storage; a stop is carried.
fn parameter_domain(
    value_type: &ValueType,
    types: &TypeEnvironment,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ParameterDomain, Stop> {
    Ok(match value_type {
        ValueType::Boolean => ParameterDomain::Boolean,
        ValueType::Int(interval) => {
            ParameterDomain::Integers(Some(interval.checked_copy(bounds, storage)?))
        }
        ValueType::Integer => ParameterDomain::Unbounded,
        ValueType::Enum(shape) => {
            let mut values = Vec::with_capacity(shape.variants().count());
            for (rank, variant) in shape.variants().enumerate() {
                let Ok(rank) = u32::try_from(rank) else {
                    continue;
                };
                values.push(Value::Enum(filament_exact::EnumMember::construct(
                    variant.clone(),
                    rank,
                    bounds,
                    storage,
                )?));
            }
            ParameterDomain::Values(values)
        }
        ValueType::Composite(declaration) => {
            let union = match types.composite(declaration, bounds, storage)? {
                Some(composite) => match composite.shape() {
                    CompositeShape::Union(members) => union_domains(members, bounds, storage)?,
                    _ => None,
                },
                None => None,
            };
            union.map_or(
                ParameterDomain::Unsupported(UnsupportedDomain::ParameterType),
                ParameterDomain::Union,
            )
        }
        _ => ParameterDomain::Unsupported(UnsupportedDomain::ParameterType),
    })
}

/// One union member and its payload domains.
type UnionDomain = (filament_exact::UnionMember, Vec<ParameterDomain>);

/// The lazy per-member domains of a closed union with Boolean or bounded
/// integer payloads. Refuse a declaration with an unsupported payload
/// instead of silently proving over a partial member domain.
fn union_domains(
    members: &[filament_semantic_value::declaration::UnionMemberDeclaration],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Vec<UnionDomain>>, Stop> {
    let mut cases = Vec::new();
    let mut members: Vec<_> = members.iter().collect();
    members.sort_by(|left, right| {
        left.identifier()
            .as_bytes()
            .cmp(right.identifier().as_bytes())
    });
    for member in members {
        let Some(identity) = member.member() else {
            return Ok(None);
        };
        let mut payload_domains = Vec::with_capacity(member.positions().len());
        for position in member.positions() {
            payload_domains.push(match position {
                ValueType::Boolean => ParameterDomain::Boolean,
                ValueType::Int(interval) => {
                    ParameterDomain::Integers(Some(interval.checked_copy(bounds, storage)?))
                }
                _ => return Ok(None),
            });
        }
        let identity = filament_exact::UnionMember::construct(
            identity.declaration().clone(),
            identity.identifier().to_owned(),
            bounds,
            storage,
        )?;
        cases.push((identity, payload_domains));
    }
    Ok(Some(cases))
}

/// Equality for the deliberately small materialized domain used by union
/// payloads. The kernel `Value` stays non-comparable; this identity check is
/// used only to validate a candidate against known Boolean, integer and union
/// values.
fn same_value(left: &Value, right: &Value) -> bool {
    match (left, right) {
        (Value::Boolean(left), Value::Boolean(right)) => left == right,
        (Value::Integer(left), Value::Integer(right)) => left == right,
        (Value::Enum(left), Value::Enum(right)) => left == right,
        _ => false,
    }
}

fn value_in_domain(value: &Value, domain: &ParameterDomain) -> bool {
    match (value, domain) {
        (Value::Boolean(_), ParameterDomain::Boolean) => true,
        (Value::Integer(n), ParameterDomain::Integers(Some(interval))) => {
            n >= interval.lower() && n <= interval.upper()
        }
        (value, ParameterDomain::Values(values)) => {
            values.iter().any(|candidate| same_value(candidate, value))
        }
        _ => false,
    }
}

/// A kernel stop of the caller's bounds as the verdict's stop: a cancellation
/// as itself, every other stop as the route context's portable record. A stop
/// the context cannot carry is a broken invariant.
fn carried(
    ctx: &EvalContext<'_>,
    stop: Stop,
    at: Option<&filament_eval::StopRecord>,
) -> Result<label::Stop, InternalFault> {
    match stop {
        Stop::Cancelled { cause } => Ok(label::Stop::Cancelled(cause)),
        stop => ctx
            .portable_stop(stop, at)
            .map(label::Stop::Stopped)
            .map_err(|_| InternalFault::new("value-check", "kernel-stop-is-portable")),
    }
}

/// `values` copied one by one under the caller's bounds and storage.
fn copy_values(
    values: &[Value],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<Value>, Stop> {
    let mut copied = Vec::with_capacity(values.len());
    for value in values {
        copied.push(value.checked_copy(bounds, storage)?);
    }
    Ok(copied)
}

fn undefined_reason(reason: Undefined) -> &'static str {
    kernel_undefined_reason(reason)
}

/// `a` restricted to `b`, or `None` when they share no value.
fn intersect(
    a: &IntegerInterval,
    b: &IntegerInterval,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<IntegerInterval>, Stop> {
    let lower = if a.lower() >= b.lower() {
        a.lower()
    } else {
        b.lower()
    };
    let upper = if a.upper() <= b.upper() {
        a.upper()
    } else {
        b.upper()
    };
    if lower > upper {
        return Ok(None);
    }
    IntegerInterval::construct(
        lower.checked_copy(bounds, storage)?,
        upper.checked_copy(bounds, storage)?,
        bounds,
        storage,
    )
    .map(Some)
}

/// The value-validity record a requirement row carries; an operation-contract
/// row or a row without a record has none.
fn value_validity_record(
    row: &filament_contract_model::RequirementItemRow,
) -> Option<&filament_contract_model::ValueValidityRecord> {
    match &row.record {
        Some(filament_contract_model::RequirementRecord::ValueValidity(record)) => Some(record),
        _ => None,
    }
}

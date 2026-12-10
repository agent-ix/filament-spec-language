// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-483 and FR-484: the native evaluation of one assignment for the
//! `value-validity` check arm.
//!
//! The arm decides a claim over a checked package by evaluating the claim's
//! function at assignments of its parameters through the S6a seam
//! (`CheckedPackage::call`), the same evaluator that replays a counterexample
//! (FR-098). This module owns that evaluation, so the arm in `fsl-analyze`
//! and the replay of the arm's counterexample run one code path over one
//! package:
//!
//! * [`ValueTarget::select`] reads the claim's function and occurrence and
//!   refuses a claim that selects no form ([`ValueCheckSelection::NoForm`]);
//! * [`ValueTarget::evaluate`] evaluates one [`Assignment`] and reports a
//!   [`ValueCheckVerdict`];
//! * [`ValueTarget::replay`] re-evaluates a violating assignment and returns
//!   a [`ReproducedViolation`] only when the same violation recurs. That
//!   token is the only evidence [`crate::TerminalRecord::refuted_by_assignment`]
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

use filament_eval::{CallFailure, FamilyOutcome};
use filament_exact::{
    Cancel, Integer, IntegerInterval, Meter, NodeKey, Outcome, Role, Undefined, Value, ValueType,
};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::declaration::{CompositeShape, TypeEnvironment};
use filament_semantic_value::location::ExpressionLocation as Location;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::value::{ApplicationObservationOptions, CheckedPackageEvaluation};
use fsl_foundation::budget::BudgetStop;
use fsl_foundation::QualifiedName;
use fsl_package::{AnalysisView, BarePackage, BareSelectionFailure, CheckedPackage};
use fsl_semantics::check::Capability;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use std::sync::Arc;

use crate::limits::AccountingLimits;
use crate::spine::kernel_undefined_reason;
use ix_trace_rs::implements;

/// Why a value-validity engine evaluation stopped.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Stop {
    /// A setting's configured bound was exceeded.
    Limit(fsl_foundation::diagnostic::LimitExceeded),
    /// A scalar accounting counter was denied.
    Meter(filament_exact::Incomplete),
    /// The caller cancelled, or its deadline ended the run.
    Cancelled(filament_exact::CancelCause),
}

mod domain_walk;

/// The claim form a target selects (FSpec FR-484 "Forms").
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ClaimForm {
    /// A Boolean clause: a `Boolean` function declaration's own occurrence.
    Clause,
    /// A scalar operation application of a function body.
    ScalarOperation,
}

impl ClaimForm {
    /// The form's wire spelling (FSpec FR-484 "Forms").
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Clause => "clause",
            Self::ScalarOperation => "scalar-operation",
        }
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

/// What of a parameter's domain the arm cannot enumerate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum UnsupportedDomain {
    /// A parameter whose declared type is neither `Boolean` nor an integer
    /// type. The arm substitutes the `integer` domain kind only.
    ParameterType,
}

/// The values one parameter ranges over.
pub enum ParameterDomain {
    /// `Boolean`: `false` and `true`.
    Boolean,
    /// An integer type's inclusive bounds, restricted by the item's bounds.
    /// `None` when the restriction left no value.
    Integers(Option<IntegerInterval>),
    /// A finite enum or union domain, in the checked declaration's order.
    Values(Vec<Value>),
    /// A union whose payload domains are enumerated lazily under `max_cases`.
    /// Its payload domains are `Boolean` or `Integers` only: `union_domains`
    /// refuses any other payload (below, in the `position` match). Public
    /// construction may nest unions; their owned operations walk iteratively.
    Union(Vec<(filament_exact::UnionMember, Vec<ParameterDomain>)>),
    /// The mathematical `Integer`, which a bound must restrict.
    Unbounded,
    /// A type the arm does not enumerate.
    Unsupported(UnsupportedDomain),
}

/// The published default for `max_cases` (FSpec FR-483): the function-body
/// evaluations one assignment may spend when a caller names no case budget
/// (`evaluate` and `replay`). `fsl-analyze`'s value-validity descriptor
/// publishes the same value.
pub const DEFAULT_MAX_CASES: u64 = 1_048_576;

/// One parameter of the claim's function.
#[derive(Clone, Debug)]
pub struct TargetParameter {
    node: NodeKey,
    domain: ParameterDomain,
}

impl TargetParameter {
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

/// One assignment of a target's parameters, in declared order.
pub type Assignment = Vec<Value>;

/// Where an evaluation was undefined, and why.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UndefinedAt {
    /// The `{node, occurrence}` of the innermost undefined subexpression.
    pub locus: OccurrenceKey,
    /// The catalogued reason the native evaluator reports.
    pub reason: &'static str,
}

/// A violation of the goal at one assignment.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Violation {
    /// `Some` when the goal had no value there (FSpec FR-484 "Clause and
    /// function application"); `None` when it was defined and false.
    pub undefined: Option<UndefinedAt>,
}

/// What evaluating one assignment showed.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ValueCheckVerdict {
    /// The goal holds at the assignment.
    Holds,
    /// The goal is false or undefined at the assignment.
    Violated(Violation),
    /// The evaluation neither violated the claim nor showed it held: a
    /// `scalar-operation` assignment whose executed path did not reach the
    /// selected occurrence.
    NotDecisive,
    /// The evaluation stopped.
    Stopped(BudgetStop),
    /// A called function body is outside the checked package closure.
    CallNotEvaluable,
    /// A function body could not start within the remaining `max_cases`.
    CaseLimit,
    /// The evaluator refused: the result is defined but not admitted.
    Refused,
    /// The goal is undefined at the assignment but the package locates the
    /// undefined subexpression at no single `expression` occurrence, so the
    /// violation cannot be named: neither a refutation nor a pass.
    Unlocated,
}

/// A violation the native replay reproduced: the only evidence of a
/// `refuted` arm outcome.
#[derive(Clone, Debug)]
pub struct ReproducedViolation {
    assignment: Assignment,
    violation: Violation,
    package_wire: Option<Result<serde_json::Value, crate::CounterexampleWireError>>,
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
    ) -> Option<&Result<serde_json::Value, crate::CounterexampleWireError>> {
        self.package_wire.as_ref()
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
        meter: &mut Meter,
        options: ApplicationObservationOptions,
    ) -> fsl_eval::value::ApplicationObservation {
        match self {
            Self::Source(package) => {
                package.call_observing_applications(function, arguments, objects, meter, options)
            }
            Self::Package(package) => {
                package.call_observing_applications(function, arguments, objects, meter, options)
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
    limits: AccountingLimits,
    scalar_smt_identity: Arc<()>,
}

impl<'p> ValueTarget<'p> {
    /// The source-checked evaluator and graph for an authentic scalar SMT
    /// selection. Admitted package readers are handled by the package route
    /// rather than manufacturing source identities.
    pub(crate) fn scalar_smt_source(
        &self,
    ) -> Option<(
        &'p fsl_semantics::check::FslCheckedGraph,
        fsl_semantics::source::CheckedNode<'p>,
    )> {
        let Evaluator::Source(package) = self.evaluator else {
            return None;
        };
        let graph = package.graph();
        let function = graph.callable(&self.name.render_dotted())?;
        let state = graph.function_by_identity(function.identity)?;
        Some((graph, state.body))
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
    #[implements("FR-1065-AC-6")]
    pub fn select(
        package: &'p CheckedPackage,
        function: &str,
        claim: &OccurrenceKey,
    ) -> Result<Self, ValueCheckSelection> {
        let graph = package.graph();
        let fault =
            |invariant| ValueCheckSelection::Fault(InternalFault::new("value-check", invariant));
        let callable = graph
            .callable(function)
            .ok_or(ValueCheckSelection::NoForm)?;
        let name = QualifiedName::unqualified(function)
            .map_err(|_| fault("function-name-is-an-identifier"))?;
        let semantic = graph.semantic_graph();
        let parameters = semantic
            .node(callable.identity.clone())
            .and_then(|node| node.function_parameters())
            .ok_or_else(|| fault("callable-identity-is-a-function-node"))?;
        if parameters.len() != callable.parameters.len() {
            return Err(fault("function-node-parameters-match-signature"));
        }
        // FR-484 "Forms" and FSpec FR-290: a clause is a Boolean `expression`
        // node at occurrence role `claim` or `declaration`; for a `Boolean`
        // function that node is its body. Either role selects the one clause.
        let is_clause_key = semantic
            .node(callable.identity.clone())
            .and_then(|node| node.function_body())
            .is_some_and(|body| {
                *claim.node() == body
                    && ["declaration", "claim"].contains(&claim.origin().role().as_str())
                    && graph.occurrence(body, claim.origin()).is_some()
            });
        let form = if is_clause_key {
            if *callable.result != ValueType::Boolean {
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
                .occurrence(claim.node().clone(), claim.origin())
                .ok_or(ValueCheckSelection::MissingNode)?;
            ClaimForm::ScalarOperation
        };
        let types = graph.scope().types();
        let parameters = parameters
            .into_iter()
            .zip(callable.parameters)
            .map(|(node, (_, value_type))| TargetParameter {
                node,
                domain: parameter_domain(value_type, types),
            })
            .collect();
        let claim_location = graph
            .occurrence(claim.node().clone(), claim.origin())
            .cloned();
        let result_bound = graph
            .requirements()
            .get(claim)
            .filter(|_| form == ClaimForm::ScalarOperation)
            .map(|record| record.result_bound().value_type().clone());
        Ok(Self {
            evaluator: Evaluator::Source(package),
            loci: Loci::Source(package),
            name,
            form,
            claim: claim.clone(),
            claim_location,
            result_bound,
            extent: None,
            parameters,
            limits: AccountingLimits::default(),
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
    #[implements("FR-940-AC-71")]
    pub fn select_package(
        package: &'p BarePackage<'p>,
        function: &fsl_package::ValueFunction,
        claim: &OccurrenceKey,
    ) -> Result<Self, PackageSelection> {
        let fault = |invariant| {
            PackageSelection::Selection(ValueCheckSelection::Fault(InternalFault::new(
                "value-check",
                invariant,
            )))
        };
        let body = package
            .value_function_body(function)
            .map_err(PackageSelection::Unread)?
            .ok_or(PackageSelection::Selection(ValueCheckSelection::NoForm))?;
        let projection = package
            .project_value_function(function)
            .map_err(PackageSelection::Unread)?
            .ok_or(PackageSelection::Selection(ValueCheckSelection::NoForm))?;
        let selected = projection
            .selected_function()
            .ok_or_else(|| fault("projection-selects-its-function"))?;
        let name = QualifiedName::unqualified(&function.name)
            .map_err(|_| fault("function-name-is-an-identifier"))?;
        let is_clause_key = *claim.node() == body.node
            && ["declaration", "claim"].contains(&claim.origin().role().as_str())
            && body.occurrences.contains(claim);
        if !is_clause_key
            && package.requirement_items().iter().any(|row| {
                value_validity_record(row).is_some_and(|record| {
                    package.node_key(&record.owner).as_ref() == Some(selected.node)
                        && (package.node_key(&row.claim).is_none()
                            || package.node_key(&record.application).is_none()
                            || package.node_key(&record.result_bound).is_none()
                            || package
                                .package()
                                .path_condition(record)
                                .iter()
                                .any(|guard| package.node_key(guard.guard).is_none()))
                })
            })
        {
            return Err(PackageSelection::UnresolvedRequirementHolder);
        }
        let record = package.requirement_items().iter().find(|row| {
            package.node_key(&row.claim).as_ref() == Some(claim.node())
                && row.occurrence.role == filament_contract_model::CheckedOccurrenceRole::Expression
                && row.occurrence.ordinal == claim.origin().ordinal()
                && row.kind == filament_contract_model::CapabilityKind::ValueValidity
                && value_validity_record(row).is_some_and(|record| {
                    package.node_key(&record.owner).as_ref() == Some(selected.node)
                })
        });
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
        let world = package.world().map_err(|_| fault("package-world-reads"))?;
        let parameters = selected
            .parameters
            .iter()
            .map(|parameter| TargetParameter {
                node: parameter.node.clone(),
                domain: parameter_domain(&parameter.value_type, world.types()),
            })
            .collect();
        let roots: Vec<(NodeKey, &ValueType)> = selected
            .parameters
            .iter()
            .map(|parameter| (parameter.node.clone(), &parameter.value_type))
            .collect();
        let extent =
            fsl_semantics::family::requirements::classify_extent(&roots, world.types(), u64::MAX)
                .ok();
        let result_bound = record
            .and_then(value_validity_record)
            .map(|record| {
                package
                    .exact_type_projections()
                    .get(&record.result_bound)
                    .and_then(|projection| projection.as_ref().ok())
                    .map(|projection| projection.value_type().clone())
                    .ok_or_else(|| fault("record-result-bound-has-exact-type"))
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
        let expression = Role::new("expression");
        let loci = projection
            .located_applications()
            .filter(|(_, occurrence)| *occurrence.origin().role() == expression)
            .map(|(location, occurrence)| (location.clone(), occurrence.clone()))
            .collect();
        Ok(Self {
            evaluator: Evaluator::Package(package),
            loci: Loci::Package(loci),
            name,
            form,
            claim: claim.clone(),
            claim_location,
            result_bound,
            extent,
            parameters,
            limits: AccountingLimits::default(),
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
    /// changes nothing.
    #[must_use]
    #[implements("FSpec-FR-483-AC-2", "FSpec-FR-484-AC-8", "FR-1065-AC-6")]
    pub fn bounded(mut self, node: NodeKey, interval: &IntegerInterval) -> Self {
        let mut changed = false;
        for parameter in &mut self.parameters {
            if parameter.node != node {
                continue;
            }
            match &mut parameter.domain {
                ParameterDomain::Integers(declared) => {
                    *declared = declared
                        .take()
                        .and_then(|declared| intersect(&declared, interval));
                    changed = true;
                }
                ParameterDomain::Unbounded => {
                    parameter.domain = ParameterDomain::Integers(Some(interval.clone()));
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
        self
    }

    /// This target evaluating under `limits`, the call's accounting limits.
    #[must_use]
    pub fn with_limits(mut self, limits: AccountingLimits) -> Self {
        self.limits = limits;
        self
    }

    /// The claim's form.
    pub fn form(&self) -> ClaimForm {
        self.form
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
    /// Source targets defer to their checked scope at settlement.
    pub fn package_assignment_wire(
        &self,
        assignment: &[Value],
    ) -> Option<Result<serde_json::Value, crate::CounterexampleWireError>> {
        let Evaluator::Package(package) = self.evaluator else {
            return None;
        };
        Some((|| {
            let world = package
                .world()
                .map_err(|_| crate::CounterexampleWireError::Unspelled("value-check scope"))?;
            let values = self.parameters.iter().zip(assignment).map(|(parameter, value)| {
                Ok(serde_json::json!({
                    "parameter": fsl_foundation::node_wire::node_key_to_json(&parameter.node)
                        .map_err(|_| crate::CounterexampleWireError::Unspelled("parameter"))?,
                    "value": fsl_eval::simulation::model::package_value_json(value, world.types(), world.enum_members())
                        .ok_or(crate::CounterexampleWireError::Unspelled("assignment value"))?,
                }))
            }).collect::<Result<Vec<_>, crate::CounterexampleWireError>>()?;
            Ok(serde_json::json!({"type": "assignments", "values": values}))
        })())
    }

    /// Evaluate the claim at `assignment`.
    ///
    /// # Errors
    ///
    /// An [`InternalFault`] when the evaluator breaks one of its invariants
    /// or `assignment` does not fit the target's parameters.
    #[implements("FR-255-AC-47")]
    pub fn evaluate(
        &self,
        assignment: &[Value],
        cancel: &Cancel,
    ) -> Result<ValueCheckVerdict, InternalFault> {
        self.evaluate_with_case_budget(assignment, cancel, DEFAULT_MAX_CASES)
            .map(|(verdict, _)| verdict)
    }

    /// Evaluate `assignment` under a limit on value-function body
    /// evaluations. The returned count lets the check arm charge nested
    /// callees to the same `max_cases` budget as parameter assignments.
    #[deny(clippy::wildcard_enum_match_arm)]
    pub fn evaluate_with_case_budget(
        &self,
        assignment: &[Value],
        cancel: &Cancel,
        function_case_limit: u64,
    ) -> Result<(ValueCheckVerdict, u64), InternalFault> {
        if function_case_limit == 0 {
            return Ok((ValueCheckVerdict::CaseLimit, 0));
        }
        let mut meter = Meter::new(self.limits.0).with_cancel(cancel.clone());
        let objects = ObjectEnvironment::default().with_unresolved_references();
        let call = self.evaluator.call_observing_applications(
            &self.name,
            assignment.to_vec(),
            &objects,
            &mut meter,
            ApplicationObservationOptions {
                function_case_limit,
                // ValueValidity consumes completed applications, not an event
                // ledger. Zero capacities explicitly request no retained events.
                max_events: 0,
                max_size_requests: 0,
            },
        );
        let observed = call.observed;
        let unavailable_imported_call = call.unavailable_imported_call;
        let function_evaluations = call.function_evaluations;
        let function_case_limit_reached = call.function_case_limit_reached;
        let evaluation = match call.evaluation {
            Ok(evaluation) => evaluation,
            Err(CallFailure::Fault(_)) if function_case_limit_reached => {
                return Ok((ValueCheckVerdict::CaseLimit, function_evaluations));
            }
            Err(CallFailure::Fault(_)) if unavailable_imported_call => {
                return Ok((ValueCheckVerdict::CallNotEvaluable, function_evaluations));
            }
            Err(CallFailure::Cancelled(cause)) => {
                return Ok((
                    ValueCheckVerdict::Stopped(BudgetStop::Cancelled(cause)),
                    function_evaluations,
                ));
            }
            Err(CallFailure::Input(
                filament_semantic_value::call::InputRefusal::UnknownFunction(_),
            )) => return Ok((ValueCheckVerdict::CallNotEvaluable, function_evaluations)),
            Err(CallFailure::Fault(fault)) => return Err(fault),
            Err(_) => {
                return Err(InternalFault::new(
                    "value-check",
                    "assignment-is-admitted-by-the-call",
                ))
            }
        };
        if function_case_limit_reached {
            return Ok((ValueCheckVerdict::CaseLimit, function_evaluations));
        }
        if let Some(cause) = cancel.tripped() {
            return Ok((
                ValueCheckVerdict::Stopped(BudgetStop::Cancelled(cause)),
                function_evaluations,
            ));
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
        let out_of_bound = result_bound
            .zip(target_value)
            .is_some_and(|(bound, value)| !bound.admits(value));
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
        let verdict = match (evaluation.outcome, self.form) {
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
            (FamilyOutcome::Evaluated(Outcome::Undefined(reason)), form) => {
                let at = evaluation
                    .location
                    .as_ref()
                    .and_then(|location| self.locus_of(location));
                match (form, at) {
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
            (FamilyOutcome::Evaluated(Outcome::Refused(_)), ClaimForm::ScalarOperation)
                if reached =>
            {
                scalar_result()
            }
            (FamilyOutcome::Evaluated(Outcome::Refused(_)), _) => ValueCheckVerdict::Refused,
            (FamilyOutcome::Evaluated(Outcome::Incomplete(_)), ClaimForm::ScalarOperation)
                if reached =>
            {
                scalar_result()
            }
            (FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)), _) => {
                ValueCheckVerdict::Stopped(BudgetStop::Accounting(incomplete))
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
        cancel: &Cancel,
    ) -> Result<Option<ReproducedViolation>, InternalFault> {
        self.replay_with_case_budget(assignment, expected, cancel, DEFAULT_MAX_CASES)
            .map(|(reproduced, _, _)| reproduced)
    }

    /// Replay a candidate under a remaining function-body case budget.
    pub fn replay_with_case_budget(
        &self,
        assignment: &[Value],
        expected: &Violation,
        cancel: &Cancel,
        function_case_limit: u64,
    ) -> Result<(Option<ReproducedViolation>, u64, bool), InternalFault> {
        if !self.admits(assignment) {
            return Ok((None, 0, false));
        }
        let (verdict, function_evaluations) =
            self.evaluate_with_case_budget(assignment, cancel, function_case_limit)?;
        let case_limit = matches!(verdict, ValueCheckVerdict::CaseLimit);
        Ok((
            match verdict {
                ValueCheckVerdict::Violated(found) if found == *expected => {
                    Some(ReproducedViolation {
                        assignment: assignment.to_vec(),
                        violation: found,
                        package_wire: self.package_assignment_wire(assignment),
                    })
                }
                ValueCheckVerdict::Violated(_)
                | ValueCheckVerdict::Holds
                | ValueCheckVerdict::NotDecisive
                | ValueCheckVerdict::Stopped(_)
                | ValueCheckVerdict::CallNotEvaluable
                | ValueCheckVerdict::CaseLimit
                | ValueCheckVerdict::Refused
                | ValueCheckVerdict::Unlocated => None,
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

/// The enumerable domain for a claim parameter. Primitive numeric and union
/// payload domains stay lazy; enum domains retain their finite checked values.
fn parameter_domain(value_type: &ValueType, types: &TypeEnvironment) -> ParameterDomain {
    match value_type {
        ValueType::Boolean => ParameterDomain::Boolean,
        ValueType::Int(interval) => ParameterDomain::Integers(Some(interval.clone())),
        ValueType::Integer => ParameterDomain::Unbounded,
        ValueType::Enum(shape) => ParameterDomain::Values(
            shape
                .variants()
                .enumerate()
                .filter_map(|(rank, variant)| {
                    u32::try_from(rank).ok().map(|rank| {
                        Value::Enum(filament_exact::EnumMember::new(variant.clone(), rank))
                    })
                })
                .collect(),
        ),
        ValueType::Composite(declaration) => types
            .composite(declaration.clone())
            .and_then(|declaration| match declaration.shape() {
                CompositeShape::Union(members) => union_domains(members),
                _ => None,
            })
            .map(ParameterDomain::Union)
            .unwrap_or(ParameterDomain::Unsupported(
                UnsupportedDomain::ParameterType,
            )),
        _ => ParameterDomain::Unsupported(UnsupportedDomain::ParameterType),
    }
}

/// The lazy per-member domains of a closed union with Boolean or bounded
/// integer payloads. Refuse a declaration with an unsupported payload
/// instead of silently proving over a partial member domain.
fn union_domains(
    members: &[filament_semantic_value::declaration::UnionMemberDeclaration],
) -> Option<Vec<(filament_exact::UnionMember, Vec<ParameterDomain>)>> {
    let mut cases = Vec::new();
    let mut members: Vec<_> = members.iter().collect();
    members.sort_by(|left, right| {
        left.identifier()
            .as_bytes()
            .cmp(right.identifier().as_bytes())
    });
    for member in members {
        let identity = member.member()?.clone();
        let payload_domains: Vec<ParameterDomain> = member
            .positions()
            .iter()
            .map(|position| match position {
                ValueType::Boolean => Some(ParameterDomain::Boolean),
                ValueType::Int(interval) => Some(ParameterDomain::Integers(Some(interval.clone()))),
                _ => None,
            })
            .collect::<Option<_>>()?;
        cases.push((identity, payload_domains));
    }
    Some(cases)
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

fn undefined_reason(reason: Undefined) -> &'static str {
    kernel_undefined_reason(reason)
}

/// `a` restricted to `b`, or `None` when they share no value.
fn intersect(a: &IntegerInterval, b: &IntegerInterval) -> Option<IntegerInterval> {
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
    IntegerInterval::new(lower.clone(), upper.clone()).ok()
}

/// The integer values of `interval`, in ascending order.
pub fn integers(interval: &IntegerInterval) -> impl Iterator<Item = Integer> {
    let upper = interval.upper().clone();
    let mut next = Some(interval.lower().clone());
    std::iter::from_fn(move || {
        let current = next.take()?;
        if current > upper {
            return None;
        }
        next = Some(current.add(&Integer::one()));
        Some(current)
    })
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

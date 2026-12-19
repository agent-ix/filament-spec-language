// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored induction for a selected value clause. Roles are resolved by
//! declaration identity before any provider can supply evidence.

use super::{
    parameter_domain, ApplicationObservationOptions, Assignment, BarePackage, BudgetStop,
    CallFailure, Cancel, CheckedPackage, ClaimForm, Evaluator, FamilyOutcome, InternalFault,
    NodeKey, ObjectEnvironment, Outcome, PackageSelection, QualifiedName, ReproducedViolation,
    TargetParameter, Value, ValueCheckSelection, ValueTarget, ValueType, Violation,
};
use filament_checked::node::{CheckedLiteral, NodeKind};
use filament_exact::Stop;
use filament_contract_model::CheckedNodeId;
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::declaration::{CompositeShape, EqualityOperator, TypeEnvironment};
use filament_semantic_value::supplied_stop::{SuppliedFailure, SuppliedLimits, SuppliedRun};
use fsl_package::AnalysisView;
use fsl_foundation::exec::Exec;
use fsl_replay_base::witness::WitnessValue;
use fsl_replay_spine::route::{route_bounds, route_exec};
use ix_trace_rs::implements;

use crate::execute::{argument, checked_package_enum_declarations, ReplayRefusal};

type ReplayResult = (Result<Option<ReproducedViolation>, BudgetStop>, u64, bool);

#[derive(Clone, Debug, Eq, PartialEq)]
enum Body {
    Boolean(bool),
    Integer(filament_exact::Integer),
    ParameterEquality,
    Other,
}

impl Body {
    #[implements("FSpec-FR-347-AC-2")]
    fn read<C: Copy>(body: &NodeKind<C, CheckedLiteral>, parameter: impl Fn(C) -> bool) -> Self {
        match body {
            NodeKind::Literal(CheckedLiteral(Value::Boolean(value))) => Self::Boolean(*value),
            NodeKind::Literal(CheckedLiteral(Value::Integer(value))) => {
                Self::Integer(value.clone())
            }
            NodeKind::Equality(EqualityOperator::Equal, _, x, y)
                if parameter(*x) && parameter(*y) =>
            {
                Self::ParameterEquality
            }
            _ => Self::Other,
        }
    }
}

#[derive(Clone, Debug)]
struct Function {
    key: NodeKey,
    name: QualifiedName,
    parameters: Vec<TargetParameter>,
    body: Body,
}

impl PartialEq for Function {
    fn eq(&self, other: &Self) -> bool {
        // All parameter domains derive from the obligation's single checked type.
        self.key == other.key
            && self.name == other.name
            && self.body == other.body
            && self
                .parameters
                .iter()
                .map(|p| &p.node)
                .eq(other.parameters.iter().map(|p| &p.node))
    }
}
impl Eq for Function {}

/// A single checked obligation over the property's entire declared domain.
/// The base covers minimal elements. Each non-base element must have a
/// predecessor, with strict rank descent on every step and a lower bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InductionObligation {
    identity: NodeKey,
    domain: ValueType,
    property: Function,
    base: Function,
    step: Function,
    order: Function,
}

impl InductionObligation {
    /// The selected induction declaration.
    pub fn identity(&self) -> &NodeKey {
        &self.identity
    }
    /// The common checked parameter type, before any search bound.
    pub fn domain(&self) -> &ValueType {
        &self.domain
    }
    /// The selected unary property.
    pub fn property(&self) -> &NodeKey {
        &self.property.key
    }
    /// The base predicate.
    pub fn base(&self) -> &NodeKey {
        &self.base.key
    }
    /// The predecessor relation.
    pub fn step(&self) -> &NodeKey {
        &self.step.key
    }
    /// The integer rank function.
    pub fn order(&self) -> &NodeKey {
        &self.order.key
    }
    /// The only parameter permitted in a base counterexample.
    pub fn base_parameters(&self) -> &[TargetParameter] {
        &self.base.parameters
    }
    /// The smaller and next parameters, in declaration order.
    pub fn step_parameters(&self) -> &[TargetParameter] {
        &self.step.parameters
    }
}

#[implements("FSpec-FR-347-AC-1", "FSpec-FR-347-AC-2")]
pub(super) fn source(
    package: &CheckedPackage,
    form: ClaimForm,
    property: &NodeKey,
) -> Result<Option<Box<InductionObligation>>, ValueCheckSelection> {
    if form != ClaimForm::Clause {
        return Ok(None);
    }
    let graph = package.checker_record();
    let Some(declaration) = graph.inductions().iter().find(|i| i.property() == property) else {
        return Ok(None);
    };
    let missing = ValueCheckSelection::MissingNode;
    let functions = graph.checked().functions();
    let read = |key: &NodeKey| {
        let function = functions.function_by_identity(key)?;
        let parameters = graph
            .semantic_graph()
            .node(key.clone())?
            .function_parameters()?;
        if parameters.len() != function.parameters().len() {
            return None;
        }
        Some(Function {
            key: key.clone(),
            name: QualifiedName::unqualified(function.name()).ok()?,
            body: Body::read(function.body().kind(), |id| {
                let operand = function.body().at(id);
                matches!(operand.kind(), NodeKind::Local(0))
                    && matches!(parameters.as_slice(), [only] if graph.checked().node_key(operand) == Some(only))
            }),
            parameters: parameters
                .into_iter()
                .zip(function.parameters())
                .map(|(node, (_, ty))| TargetParameter {
                    node,
                    domain: parameter_domain(ty, graph.scope().types()),
                })
                .collect(),
        })
    };
    let domain = functions
        .function_by_identity(property)
        .and_then(|f| f.parameters().first())
        .ok_or(missing.clone())?
        .1
        .clone();
    Ok(Some(Box::new(InductionObligation {
        identity: graph
            .induction_identity(declaration)
            .map_err(|_| missing.clone())?,
        domain,
        property: read(property).ok_or(missing.clone())?,
        base: read(declaration.base()).ok_or(missing.clone())?,
        step: read(declaration.step()).ok_or(missing.clone())?,
        order: read(declaration.order()).ok_or(missing)?,
    })))
}

fn missing() -> PackageSelection {
    PackageSelection::Selection(ValueCheckSelection::MissingNode)
}

#[implements("FSpec-FR-347-AC-1", "FSpec-FR-347-AC-2")]
pub(super) fn admitted(
    view: &BarePackage<'_>,
    form: ClaimForm,
    property: &CheckedNodeId,
) -> Result<Option<Box<InductionObligation>>, PackageSelection> {
    if form != ClaimForm::Clause {
        return Ok(None);
    }
    let nodes = &view.package().resolved_graph().nodes;
    let Some((identity, body)) = unique_declaration(view, property)? else {
        return Ok(None);
    };
    let world = view.world().map_err(|_| missing())?;
    let read = |key: &CheckedNodeId| {
        let declaration = nodes
            .iter()
            .find(|n| &n.node_id == key)
            .and_then(|node| node.declaration.as_ref())
            .ok_or_else(missing)?;
        let [name] = declaration.qualified_name.as_slice() else {
            return Err(missing());
        };
        let function = view
            .value_function(name)
            .filter(|f| &f.node == key)
            .ok_or_else(missing)?;
        let projection = view
            .project_value_function(&function)
            .map_err(PackageSelection::Unread)?
            .ok_or_else(missing)?;
        let selected = projection.selected_function().ok_or_else(missing)?;
        let domain = selected
            .parameters
            .first()
            .ok_or_else(missing)?
            .value_type
            .clone();
        let function = Function {
            key: selected.node.clone(),
            name: QualifiedName::unqualified(selected.name).map_err(|_| missing())?,
            parameters: selected
                .parameters
                .iter()
                .map(|parameter| TargetParameter {
                    node: parameter.node.clone(),
                    domain: parameter_domain(&parameter.value_type, world.types()),
                })
                .collect(),
            body: Body::read(
                &projection
                    .nodes
                    .get(selected.body)
                    .ok_or_else(missing)?
                    .kind,
                // Direct operands of the body root have no enclosing local
                // binder. In this unary function slot zero is the admitted
                // parameter, resolved by the reader from its declaration id.
                |index| {
                    selected.parameters.len() == 1
                        && projection
                            .nodes
                            .get(index)
                            .is_some_and(|node| matches!(node.kind, NodeKind::Local(0)))
                },
            ),
        };
        Ok((function, domain))
    };
    // The V2 reader has checked all four signatures against this domain.
    let (property, domain) = read(property)?;
    Ok(Some(Box::new(InductionObligation {
        identity: view.node_key(identity).ok_or_else(missing)?,
        domain,
        property,
        base: read(body.base())?.0,
        step: read(body.step())?.0,
        order: read(body.order())?.0,
    })))
}

#[implements("FSpec-FR-347-AC-2")]
fn unique_declaration<'p>(
    view: &BarePackage<'p>,
    property: &CheckedNodeId,
) -> Result<
    Option<(
        &'p CheckedNodeId,
        filament_contract_model::CheckedInduction<'p>,
    )>,
    PackageSelection,
> {
    let package = view.package();
    let mut matches = package
        .resolved_graph()
        .nodes
        .iter()
        .filter(|node| node.semantic_form.as_ref() == "induction")
        .filter_map(|node| Some((&node.node_id, package.induction_body(&node.node_id)?)))
        .filter(|(_, body)| body.property() == property);
    let first = matches.next();
    if matches.next().is_some() {
        return Err(PackageSelection::Selection(ValueCheckSelection::NoForm));
    }
    Ok(first)
}

impl ValueTarget<'_> {
    /// Declaration keys that the run-value reader can resolve in this
    /// target's checked world. A union uses its sealed key on the wire.
    ///
    /// # Errors
    /// Returns a refusal if the checked type environment is unavailable.
    #[implements("FSpec-FR-833-AC-11", "FSpec-FR-347-AC-3")]
    pub fn induction_declarations(&self) -> Result<Vec<NodeKey>, ReplayRefusal> {
        self.with_induction_types(|types, enums| {
            let declarations =
                types
                    .composites()
                    .filter_map(|declaration| match declaration.shape() {
                        CompositeShape::Union(_) => types.union_key(declaration.key()),
                        _ => Some(declaration.key()),
                    });
            Ok(declarations
                .chain(enums.into_iter().map(|e| e.key))
                .collect())
        })
    }

    /// Decode an ordered base or step witness against the entire declared
    /// domain. Both step operands spend one supplied-value conversion budget.
    ///
    /// # Errors
    /// Preserves typed conversion, cancellation and accounting refusals.
    #[implements("FSpec-FR-833-AC-11", "FSpec-FR-347-AC-3")]
    pub fn induction_values(
        &self,
        values: &[WitnessValue],
        cancel: &Cancel,
    ) -> Result<Vec<Value>, ReplayRefusal> {
        let bounds = route_bounds(self.limits.0, cancel);
        let exec = route_exec(&bounds);
        exec.poll().map_err(ReplayRefusal::Stopped)?;
        let invalid = || ReplayRefusal::Input(InputRefusal::WrongValueKind { parameter: 0 });
        let induction = self.induction().ok_or_else(invalid)?;
        if !matches!(values, [_] | [_, _]) {
            return Err(invalid());
        }
        let domains = vec![induction.domain().clone(); values.len()];
        let mut run = SuppliedRun::new(
            SuppliedLimits::default(),
            exec.bounds().clone(),
            exec.storage().budget().clone(),
        )
            .map_err(ReplayRefusal::Supplied)?;
        self.with_induction_types(|types, enums| {
            // An authored value induction carries no model instance or
            // reference universe. Never infer one from a witness.
            argument::convert_arguments_from_projection(
                types,
                enums,
                &domains,
                values,
                &exec,
                &mut run,
                &argument::ReferenceModel::unselected(),
            )
            .map(|converted| converted.values)
            .map_err(|stopped| match stopped {
                argument::Stopped::Refusal(refusal) => *refusal,
                argument::Stopped::Supplied(SuppliedFailure::Stop(stop)) => {
                    ReplayRefusal::Supplied(stop)
                }
                argument::Stopped::Supplied(SuppliedFailure::Unsupported(stop)) => {
                    ReplayRefusal::UnsupportedHelper(stop)
                }
                argument::Stopped::Supplied(SuppliedFailure::Fault(fault)) => {
                    ReplayRefusal::Fault(fault)
                }
            })
        })
    }

    #[implements("FSpec-FR-833-AC-11", "FSpec-FR-347-AC-3")]
    fn with_induction_types<T>(
        &self,
        read: impl FnOnce(&TypeEnvironment, Vec<argument::EnumDeclaration>) -> Result<T, ReplayRefusal>,
    ) -> Result<T, ReplayRefusal> {
        match self.evaluator {
            Evaluator::Source(package) => read(
                package.checked().scope().types(),
                argument::enum_declarations(package),
            ),
            Evaluator::Package(view) => {
                let fault = || {
                    ReplayRefusal::Fault(InternalFault::new(
                        "induction",
                        "selected-package-has-type-supply",
                    ))
                };
                let world = view.world().map_err(|_| fault())?;
                let mut enums = Vec::new();
                for package in std::iter::once(view).chain(view.dependency_views()) {
                    let rows = package.supply().ok_or_else(fault)?.identities;
                    enums.extend(checked_package_enum_declarations(rows, &[]));
                }
                read(world.types(), enums)
            }
        }
    }

    /// The authored induction of this exact clause, if any.
    #[implements("FSpec-FR-347-AC-2")]
    pub fn induction(&self) -> Option<&InductionObligation> {
        self.induction.as_deref()
    }

    /// Reconstruct from the admitted graph independently of a provider's selection.
    #[implements("FSpec-FR-347-AC-2")]
    pub fn matches_admitted_induction(&self, view: &BarePackage<'_>) -> bool {
        let (Evaluator::Source(package), Some(expected)) = (self.evaluator, self.induction())
        else {
            return false;
        };
        let Some(function) = view.value_function(&self.name.render_dotted()) else {
            return false;
        };
        let Ok(Some((id, body))) = unique_declaration(view, &function.node) else {
            return false;
        };
        if view.node_key(id).as_ref() != Some(expected.identity())
            || !view
                .value_function_clause(&function)
                .is_some_and(|c| c.occurrences.contains(&self.claim))
        {
            return false;
        }
        // The source-side read has no evaluator supply. Bind every role
        // and every parameter domain directly to the admitted graph.
        let graph = package.checker_record().semantic_graph();
        [
            (body.property(), &expected.property),
            (body.base(), &expected.base),
            (body.step(), &expected.step),
            (body.order(), &expected.order),
        ]
        .into_iter()
        .all(|(id, role)| {
            let Some(function) = view.value_function(&role.name.render_dotted()) else {
                return false;
            };
            if &function.node != id || view.node_key(id).as_ref() != Some(&role.key) {
                return false;
            }
            let Some(parameters) = view.value_parameter_nodes(&function) else {
                return false;
            };
            parameters.len() == role.parameters.len()
                && parameters
                    .iter()
                    .zip(&role.parameters)
                    .all(|((node, domain), parameter)| {
                        node == &parameter.node
                            && graph
                                .node(node.clone())
                                .and_then(|p| p.semantic_type())
                                .as_ref()
                                == Some(domain)
                    })
        })
    }

    /// Recheck the original package when the selected target owns its read.
    #[implements("FSpec-FR-347-AC-2")]
    pub fn matches_package_induction(&self) -> bool {
        let (Evaluator::Package(view), Some(expected)) = (self.evaluator, self.induction()) else {
            return false;
        };
        let Some(function) = view.value_function(&self.name.render_dotted()) else {
            return false;
        };
        ValueTarget::select_package(view, &function, &self.claim)
            .is_ok_and(|selected| selected.induction() == Some(expected))
    }

    /// A structural proof closed without sampling. The base covers the
    /// entire domain, the property holds everywhere, and the empty step
    /// relation decreases vacuously with the constant rank as lower bound.
    #[implements("FSpec-FR-347-AC-2")]
    pub fn check_induction_proof(&self) -> bool {
        self.induction().is_some_and(|i| {
            (i.property.body == Body::Boolean(true)
                || (i.domain == ValueType::Integer && i.property.body == Body::ParameterEquality))
                && i.base.body == Body::Boolean(true)
                && i.step.body == Body::Boolean(false)
                && matches!(i.order.body, Body::Integer(_))
        })
    }

    /// Replay a provider's exact assignments in declaration order. The
    /// result carries consumed function cases and the case-limit flag,
    /// including on a failed reproduction or an accounting stop.
    ///
    /// # Errors
    /// Returns an internal fault if the evaluator violates its checked invariants.
    #[implements("FSpec-FR-347-AC-3")]
    pub fn replay_induction(
        &self,
        bindings: &[(NodeKey, Value)],
        cancel: &Cancel,
        function_case_limit: u64,
    ) -> Result<ReplayResult, InternalFault> {
        if let Some(cause) = cancel.tripped() {
            return Ok((Err(BudgetStop::Cancelled(cause)), 0, false));
        }
        let Some(obligation) = self.induction() else {
            return Ok((Ok(None), 0, false));
        };
        let Some((parameters, assignment)) = obligation.assignment(bindings) else {
            return Ok((Ok(None), 0, false));
        };
        let mut replay = Replay {
            evaluator: self.evaluator,
            cancel,
            remaining: function_case_limit,
        };
        let bounds = route_bounds(self.limits.0, cancel);
        let exec = route_exec(&bounds);
        let result = replay.reproduce(obligation, &assignment, &exec);
        let used = function_case_limit - replay.remaining;
        match result {
            Ok(true) => Ok((
                Ok(Some(ReproducedViolation {
                    package_wire: self.assignment_wire(parameters, &assignment),
                    assignment,
                    violation: Violation { undefined: None },
                })),
                used,
                false,
            )),
            Ok(false) | Err(Halt::Unreproduced) => Ok((Ok(None), used, false)),
            Err(Halt::CaseLimit) => Ok((Ok(None), used, true)),
            Err(Halt::Stop(stop)) => Ok((Err(stop), used, false)),
            Err(Halt::Fault(fault)) => Err(fault),
        }
    }
}

impl InductionObligation {
    #[implements("FSpec-FR-347-AC-3")]
    fn assignment(
        &self,
        bindings: &[(NodeKey, Value)],
    ) -> Option<(&[TargetParameter], Assignment)> {
        let parameters = match bindings {
            [_] => self.base_parameters(),
            [_, _] => self.step_parameters(),
            _ => return None,
        };
        // Equal cardinality plus a unique binding for each declared node
        // excludes mixed, duplicate and extra keys without overwriting any.
        let assignment = parameters
            .iter()
            .map(|parameter| {
                let mut found = bindings.iter().filter(|(node, _)| node == &parameter.node);
                let (_, value) = found.next()?;
                (found.next().is_none() && self.domain.admits(value)).then(|| value.clone())
            })
            .collect::<Option<Vec<_>>>()?;
        Some((parameters, assignment))
    }
}

enum Halt {
    CaseLimit,
    Stop(BudgetStop),
    Fault(InternalFault),
    Unreproduced,
}

struct Replay<'p, 'c> {
    evaluator: Evaluator<'p>,
    cancel: &'c Cancel,
    remaining: u64,
}

impl Replay<'_, '_> {
    #[implements("FSpec-FR-347-AC-3")]
    fn reproduce(
        &mut self,
        i: &InductionObligation,
        args: &[Value],
        exec: &Exec,
    ) -> Result<bool, Halt> {
        let predicate =
            |value: Value, expected| matches!(value, Value::Boolean(b) if b == expected);
        match args {
            [_] => Ok(predicate(self.call(&i.base, args, exec)?, true)
                && predicate(self.call(&i.property, args, exec)?, false)),
            [x, y] => {
                let smaller = std::slice::from_ref(x);
                let next = std::slice::from_ref(y);
                if !predicate(self.call(&i.step, args, exec)?, true)
                    || !predicate(self.call(&i.property, smaller, exec)?, true)
                    || !predicate(self.call(&i.property, next, exec)?, false)
                {
                    return Ok(false);
                }
                Ok(matches!(
                    (self.call(&i.order, smaller, exec)?, self.call(&i.order, next, exec)?),
                    (Value::Integer(a), Value::Integer(b)) if a < b
                ))
            }
            _ => Ok(false),
        }
    }

    fn call(
        &mut self,
        function: &Function,
        arguments: &[Value],
        exec: &Exec,
    ) -> Result<Value, Halt> {
        self.poll()?;
        if self.remaining == 0 {
            return Err(Halt::CaseLimit);
        }
        let call = self.evaluator.call_observing_applications(
            &function.name,
            arguments.to_vec(),
            &ObjectEnvironment::default().with_unresolved_references(),
            exec,
            ApplicationObservationOptions {
                function_case_limit: self.remaining,
                max_events: 0,
                max_size_requests: 0,
            },
        );
        self.remaining = self.remaining.saturating_sub(call.function_evaluations);
        self.poll()?;
        if call.function_case_limit_reached {
            return Err(Halt::CaseLimit);
        }
        let evaluation = match call.evaluation {
            Ok(evaluation) => evaluation,
            Err(CallFailure::Cancelled(cause)) => {
                return Err(Halt::Stop(BudgetStop::Cancelled(cause)))
            }
            Err(CallFailure::Fault(fault)) if !call.unavailable_imported_call => {
                return Err(Halt::Fault(fault))
            }
            Err(_) => return Err(Halt::Unreproduced),
        };
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => Ok(value),
            FamilyOutcome::Evaluated(Outcome::Stopped(
                stop @ (Stop::ValueLimit { .. } | Stop::Cancelled { .. } | Stop::Physical(_)),
            )) => {
                Err(Halt::Stop(BudgetStop::from(stop)))
            }
            _ => Err(Halt::Unreproduced),
        }
    }

    fn poll(&self) -> Result<(), Halt> {
        match self.cancel.tripped() {
            Some(cause) => Err(Halt::Stop(BudgetStop::Cancelled(cause))),
            None => Ok(()),
        }
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored induction for a selected value clause. Roles are resolved by
//! declaration identity before any provider can supply evidence.

use super::{
    carried, copy_values, label, parameter_domain, unread, ApplicationObservationOptions,
    Assignment, BarePackage, Bounds, CallFailure, CheckedPackage, ClaimForm, EvalContext,
    Evaluator, FamilyOutcome, InternalFault, NodeKey, ObjectEnvironment, Outcome, PackageSelection,
    QualifiedName, QualifiedNameError, ReproducedViolation, Stop, StorageBudget, TargetParameter,
    Value, ValueCheckSelection, ValueTarget, ValueType, Violation,
};
use filament_checked::node::{CheckedLiteral, NodeKind};
use filament_contract_model::CheckedNodeId;
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::declaration::{CompositeShape, EqualityOperator, TypeEnvironment};
use filament_semantic_value::supplied_stop::{SuppliedFailure, SuppliedLimits, SuppliedRun};
use fsl_package::AnalysisView;
use fsl_replay_base::witness::WitnessValue;
use ix_trace_rs::implements;

use crate::execute::{argument, checked_package_enum_declarations, stop_refusal, ReplayRefusal};

#[cfg(feature = "test-support")]
#[path = "induction/qualification.rs"]
mod qualification;
#[cfg(feature = "test-support")]
pub use qualification::{
    NativeInductionCheck, NativeInductionFinding, NativeInductionQualification,
    NativeInductionQualificationRefusal,
};

type ReplayResult = (Result<Option<ReproducedViolation>, label::Stop>, u64, bool);

#[derive(Debug, Eq, PartialEq)]
enum Body {
    Boolean(bool),
    /// An integer literal; only its kind is read, so its value is not kept.
    Integer,
    ParameterEquality,
    Other,
}

impl Body {
    #[implements("FSpec-FR-347-AC-2")]
    fn read<C: Copy>(body: &NodeKind<C, CheckedLiteral>, parameter: impl Fn(C) -> bool) -> Self {
        match body {
            NodeKind::Literal(CheckedLiteral(Value::Boolean(value))) => Self::Boolean(*value),
            NodeKind::Literal(CheckedLiteral(Value::Integer(_))) => Self::Integer,
            NodeKind::Equality(EqualityOperator::Equal, _, x, y)
                if parameter(*x) && parameter(*y) =>
            {
                Self::ParameterEquality
            }
            _ => Self::Other,
        }
    }
}

#[derive(Debug)]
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
#[derive(Debug, Eq, PartialEq)]
pub struct InductionObligation {
    identity: NodeKey,
    domain: ValueType,
    property: Function,
    base: Function,
    step: Function,
    order: Function,
}

pub(crate) enum InductionBody<'p> {
    Source(filament_checked::CheckedNode<'p>),
    Package {
        projection: fsl_package::ReaderProtocolProjection,
        root: usize,
    },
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
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Box<InductionObligation>>, ValueCheckSelection> {
    if form != ClaimForm::Clause {
        return Ok(None);
    }
    let graph = package.checker_record();
    let Some(declaration) = graph.inductions().iter().find(|i| i.property() == property) else {
        return Ok(None);
    };
    let missing = || ValueCheckSelection::MissingNode;
    let functions = graph.checked().functions();
    // A role that does not read is missing; a stop of the caller's bounds
    // while it is read is carried.
    let read = |key: &NodeKey| -> Result<Function, ValueCheckSelection> {
        let function = functions.function_by_identity(key).ok_or_else(missing)?;
        let parameters = graph
            .semantic_graph()
            .node(key.clone())
            .and_then(|node| node.function_parameters())
            .ok_or_else(missing)?;
        if parameters.len() != function.parameters().len() {
            return Err(missing());
        }
        let name =
            QualifiedName::unqualified(function.name(), bounds, storage).map_err(|error| {
                match error {
                    QualifiedNameError::Stopped(stop) => super::selected_stop(stop),
                    QualifiedNameError::Invalid(_) => missing(),
                }
            })?;
        let body = Body::read(function.body().kind(), |id| {
            let operand = function.body().at(id);
            matches!(operand.kind(), NodeKind::Local(0))
                && matches!(parameters.as_slice(), [only] if graph.checked().node_key(operand) == Some(only))
        });
        let parameters = parameters
            .into_iter()
            .zip(function.parameters())
            .map(|(node, (_, ty))| {
                Ok(TargetParameter {
                    node,
                    domain: parameter_domain(ty, graph.scope().types(), bounds, storage)?,
                    integer_set: None,
                })
            })
            .collect::<Result<_, Stop>>()
            .map_err(super::selected_stop)?;
        Ok(Function {
            key: key.clone(),
            name,
            body,
            parameters,
        })
    };
    let domain = functions
        .function_by_identity(property)
        .and_then(|f| f.parameters().first())
        .ok_or_else(missing)?
        .1
        .checked_copy(bounds, storage)
        .map_err(super::selected_stop)?;
    Ok(Some(Box::new(InductionObligation {
        identity: graph
            .induction_identity(declaration, bounds, storage)
            .map_err(super::selected_stop)?,
        domain,
        property: read(property)?,
        base: read(declaration.base())?,
        step: read(declaration.step())?,
        order: read(declaration.order())?,
    })))
}

fn missing() -> PackageSelection {
    PackageSelection::Selection(ValueCheckSelection::MissingNode)
}

fn stopped(stop: Stop) -> PackageSelection {
    PackageSelection::Selection(super::selected_stop(stop))
}

#[implements("FSpec-FR-347-AC-1", "FSpec-FR-347-AC-2")]
pub(super) fn admitted(
    view: &BarePackage<'_>,
    form: ClaimForm,
    property: &CheckedNodeId,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Box<InductionObligation>>, PackageSelection> {
    if form != ClaimForm::Clause {
        return Ok(None);
    }
    let nodes = &view.package().resolved_graph().nodes;
    let Some((identity, body)) = unique_declaration(view, property)? else {
        return Ok(None);
    };
    let world = view
        .world(bounds, storage)
        .map_err(|failure| match unread(failure) {
            PackageSelection::Selection(ValueCheckSelection::Stopped(stop)) => {
                PackageSelection::Selection(ValueCheckSelection::Stopped(stop))
            }
            _ => missing(),
        })?;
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
            .project_value_function(&function, bounds, storage)
            .map_err(unread)?
            .ok_or_else(missing)?;
        let selected = projection.selected_function().ok_or_else(missing)?;
        let domain = selected
            .parameters
            .first()
            .ok_or_else(missing)?
            .value_type
            .checked_copy(bounds, storage)
            .map_err(stopped)?;
        let name =
            QualifiedName::unqualified(selected.name, bounds, storage).map_err(
                |error| match error {
                    QualifiedNameError::Stopped(stop) => stopped(stop),
                    QualifiedNameError::Invalid(_) => missing(),
                },
            )?;
        let parameters = selected
            .parameters
            .iter()
            .map(|parameter| {
                Ok(TargetParameter {
                    node: parameter.node.clone(),
                    domain: parameter_domain(
                        &parameter.value_type,
                        world.types(),
                        bounds,
                        storage,
                    )?,
                    integer_set: None,
                })
            })
            .collect::<Result<_, Stop>>()
            .map_err(stopped)?;
        let function = Function {
            key: selected.node.clone(),
            name,
            parameters,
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
        identity: view
            .node_key(identity, bounds, storage)
            .map_err(stopped)?
            .ok_or_else(missing)?,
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
    pub(crate) fn induction_bodies(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<[InductionBody<'_>; 4]>, Stop> {
        let Some(induction) = self.induction() else {
            return Ok(None);
        };
        let roles = [
            &induction.property,
            &induction.base,
            &induction.step,
            &induction.order,
        ];
        let mut bodies = Vec::with_capacity(roles.len());
        for role in roles {
            bounds.poll()?;
            let body = match self.evaluator {
                Evaluator::Source(package) => {
                    let graph = package.checker_record().checked();
                    let Some(function) = graph.functions().function_by_identity(&role.key) else {
                        return Ok(None);
                    };
                    if function.parameters().len() != role.parameters.len()
                        || function
                            .parameters()
                            .iter()
                            .any(|(_, ty)| ty != induction.domain())
                    {
                        return Ok(None);
                    }
                    InductionBody::Source(function.body())
                }
                Evaluator::Package(package) => {
                    let Some(function) = package.value_function(&role.name.render_dotted()) else {
                        return Ok(None);
                    };
                    let projection =
                        match package.project_value_function(&function, bounds, storage) {
                            Ok(Some(projection)) => projection,
                            Err(error) => {
                                return match error.stop().cloned().or_else(|| match error {
                                    fsl_package::BareSelectionFailure::Slot(
                                        fsl_package::SlotSelectionFailure::Stopped(stop),
                                    ) => Some(stop),
                                    _ => None,
                                }) {
                                    Some(stop) => Err(stop),
                                    None => Ok(None),
                                }
                            }
                            Ok(None) => return Ok(None),
                        };
                    let Some(selected) = projection.selected_function() else {
                        return Ok(None);
                    };
                    if selected.node != &role.key
                        || selected.parameters.len() != role.parameters.len()
                        || selected.parameters.iter().zip(&role.parameters).any(
                            |(selected, parameter)| {
                                selected.node != parameter.node
                                    || &selected.value_type != induction.domain()
                            },
                        )
                    {
                        return Ok(None);
                    }
                    let root = selected.body;
                    InductionBody::Package { projection, root }
                }
            };
            bodies.push(body);
        }
        Ok(bodies.try_into().ok())
    }

    /// Declaration keys that the run-value reader can resolve in this
    /// target's checked world. A union uses its sealed key on the wire.
    ///
    /// # Errors
    /// Returns a refusal if the checked type environment is unavailable, or
    /// the route's stop while it is read.
    #[implements("FSpec-FR-833-AC-11", "FSpec-FR-347-AC-3")]
    pub fn induction_declarations(
        &self,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<NodeKey>, ReplayRefusal> {
        self.with_induction_types(ctx, |types, enums| {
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
    /// Preserves typed conversion refusals; a stop of the route is carried.
    #[implements("FSpec-FR-833-AC-11", "FSpec-FR-347-AC-3")]
    pub fn induction_values(
        &self,
        values: &[WitnessValue],
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<Value>, ReplayRefusal> {
        ctx.poll().map_err(ReplayRefusal::Stopped)?;
        let invalid = || ReplayRefusal::Input(InputRefusal::WrongValueKind { parameter: 0 });
        let induction = self.induction().ok_or_else(invalid)?;
        if !matches!(values, [_] | [_, _]) {
            return Err(invalid());
        }
        let mut domains = Vec::with_capacity(values.len());
        for _ in values {
            domains.push(
                induction
                    .domain()
                    .checked_copy(ctx.bounds(), ctx.builder())
                    .map_err(|stop| stop_refusal(ctx, stop))?,
            );
        }
        let mut run = SuppliedRun::new(
            SuppliedLimits::default(),
            ctx.bounds().clone(),
            ctx.builder().clone(),
        )
        .map_err(ReplayRefusal::Supplied)?;
        self.with_induction_types(ctx, |types, enums| {
            // An authored value induction carries no model instance or
            // reference universe. Never infer one from a witness.
            argument::convert_arguments_from_projection(
                types,
                enums,
                &domains,
                values,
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
                argument::Stopped::Kernel(stop) => ReplayRefusal::Stopped(Box::new(stop)),
            })
        })
    }

    #[implements("FSpec-FR-833-AC-11", "FSpec-FR-347-AC-3")]
    pub(crate) fn with_induction_types<T>(
        &self,
        ctx: &EvalContext<'_>,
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
                let world =
                    view.world(ctx.bounds(), ctx.builder()).map_err(|failure| {
                        match unread(failure) {
                            PackageSelection::Selection(ValueCheckSelection::Stopped(stop)) => {
                                ReplayRefusal::Stopped(Box::new(stop))
                            }
                            _ => fault(),
                        }
                    })?;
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

    /// Reconstruct from the admitted graph independently of a provider's
    /// selection, reading the admitted package under the caller's bounds.
    ///
    /// # Errors
    /// The kernel stop a bounded read raised; it decides no match.
    #[implements("FSpec-FR-347-AC-2")]
    pub fn matches_admitted_induction(
        &self,
        view: &BarePackage<'_>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, fsl_eval::simulation::ExpansionFailure> {
        let (Evaluator::Source(package), Some(expected)) = (self.evaluator, self.induction())
        else {
            return Ok(false);
        };
        let Some(function) = view.value_function(&self.name.render_dotted()) else {
            return Ok(false);
        };
        let Ok(Some((id, body))) = unique_declaration(view, &function.node) else {
            return Ok(false);
        };
        if view
            .node_key(id, bounds, storage)
            .map_err(fsl_eval::simulation::ExpansionFailure::from_stop)?
            .as_ref()
            != Some(expected.identity())
            || !view
                .value_function_clause(&function, bounds, storage)
                .map_err(fsl_eval::simulation::ExpansionFailure::from_stop)?
                .is_some_and(|c| c.occurrences.contains(&self.claim))
        {
            return Ok(false);
        }
        // The source-side read has no evaluator supply. Bind every role
        // and every parameter domain directly to the admitted graph.
        let graph = package.checker_record().semantic_graph();
        for (id, role) in [
            (body.property(), &expected.property),
            (body.base(), &expected.base),
            (body.step(), &expected.step),
            (body.order(), &expected.order),
        ] {
            let Some(function) = view.value_function(&role.name.render_dotted()) else {
                return Ok(false);
            };
            if &function.node != id
                || view
                    .node_key(id, bounds, storage)
                    .map_err(fsl_eval::simulation::ExpansionFailure::from_stop)?
                    .as_ref()
                    != Some(&role.key)
            {
                return Ok(false);
            }
            let Some(parameters) = view
                .value_parameter_nodes(&function, bounds, storage)
                .map_err(fsl_eval::simulation::ExpansionFailure::from_stop)?
            else {
                return Ok(false);
            };
            let matched = parameters.len() == role.parameters.len()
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
                    });
            if !matched {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Recheck the original package when the selected target owns its read.
    ///
    /// # Errors
    /// The kernel stop the re-selection raised; it decides no match.
    #[implements("FSpec-FR-347-AC-2")]
    pub fn matches_package_induction(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, fsl_eval::simulation::ExpansionFailure> {
        let (Evaluator::Package(view), Some(expected)) = (self.evaluator, self.induction()) else {
            return Ok(false);
        };
        let Some(function) = view.value_function(&self.name.render_dotted()) else {
            return Ok(false);
        };
        match ValueTarget::select_package(view, &function, &self.claim, bounds, storage) {
            Ok(selected) => Ok(selected.induction() == Some(expected)),
            Err(PackageSelection::Selection(ValueCheckSelection::Stopped(stop))) => {
                Err(fsl_eval::simulation::ExpansionFailure::Stopped(stop))
            }
            Err(_) => Ok(false),
        }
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
                && matches!(i.order.body, Body::Integer)
        })
    }

    /// Replay a provider's exact assignments in declaration order. The
    /// result carries consumed function cases and the case-limit flag,
    /// including on a failed reproduction or a stop of the route, which is
    /// carried as the stop it is.
    ///
    /// # Errors
    /// Returns an internal fault if the evaluator violates its checked invariants.
    #[implements("FSpec-FR-347-AC-3")]
    pub fn replay_induction(
        &self,
        bindings: &[(NodeKey, Value)],
        ctx: &mut EvalContext<'_>,
        function_case_limit: u64,
    ) -> Result<ReplayResult, InternalFault> {
        if let Some(cause) = ctx.bounds().cancel().tripped() {
            return Ok((Err(label::Stop::Cancelled(cause)), 0, false));
        }
        let Some(obligation) = self.induction() else {
            return Ok((Ok(None), 0, false));
        };
        let (parameters, assignment) =
            match obligation.assignment(bindings, ctx.bounds(), ctx.builder()) {
                Ok(Some(found)) => found,
                Ok(None) => return Ok((Ok(None), 0, false)),
                Err(stop) => return Ok((Err(carried(ctx, stop, None)?), 0, false)),
            };
        let mut replay = Replay {
            evaluator: self.evaluator,
            ctx: &mut *ctx,
            remaining: function_case_limit,
        };
        let result = replay.reproduce(obligation, &assignment);
        let used = function_case_limit - replay.remaining;
        match result {
            Ok(true) => Ok((
                Ok(Some(ReproducedViolation {
                    package_wire: self.assignment_wire(
                        parameters,
                        &assignment,
                        ctx.bounds(),
                        ctx.builder(),
                    ),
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
    /// The assignment `bindings` give the base or step parameters, each value
    /// admitted by the domain and copied under the caller's bounds.
    #[implements("FSpec-FR-347-AC-3")]
    fn assignment(
        &self,
        bindings: &[(NodeKey, Value)],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<(&[TargetParameter], Assignment)>, Stop> {
        let parameters = match bindings {
            [_] => self.base_parameters(),
            [_, _] => self.step_parameters(),
            _ => return Ok(None),
        };
        // Equal cardinality plus a unique binding for each declared node
        // excludes mixed, duplicate and extra keys without overwriting any.
        let mut assignment = Vec::with_capacity(parameters.len());
        for parameter in parameters {
            let mut found = bindings.iter().filter(|(node, _)| node == &parameter.node);
            let Some((_, value)) = found.next() else {
                return Ok(None);
            };
            if found.next().is_some() || !self.domain.admits(value, bounds, storage)? {
                return Ok(None);
            }
            assignment.push(value.checked_copy(bounds, storage)?);
        }
        Ok(Some((parameters, assignment)))
    }
}

enum Halt {
    CaseLimit,
    Stop(label::Stop),
    Fault(InternalFault),
    Unreproduced,
}

impl From<InternalFault> for Halt {
    fn from(fault: InternalFault) -> Self {
        Self::Fault(fault)
    }
}

struct Replay<'p, 'c, 'e> {
    evaluator: Evaluator<'p>,
    ctx: &'c mut EvalContext<'e>,
    remaining: u64,
}

impl Replay<'_, '_, '_> {
    #[implements("FSpec-FR-347-AC-3")]
    fn reproduce(&mut self, i: &InductionObligation, args: &[Value]) -> Result<bool, Halt> {
        let predicate =
            |value: Value, expected| matches!(value, Value::Boolean(b) if b == expected);
        match args {
            [_] => Ok(predicate(self.call(&i.base, args)?, true)
                && predicate(self.call(&i.property, args)?, false)),
            [x, y] => {
                let smaller = std::slice::from_ref(x);
                let next = std::slice::from_ref(y);
                if !predicate(self.call(&i.step, args)?, true)
                    || !predicate(self.call(&i.property, smaller)?, true)
                    || !predicate(self.call(&i.property, next)?, false)
                {
                    return Ok(false);
                }
                Ok(matches!(
                    (self.call(&i.order, smaller)?, self.call(&i.order, next)?),
                    (Value::Integer(a), Value::Integer(b)) if a < b
                ))
            }
            _ => Ok(false),
        }
    }

    fn call(&mut self, function: &Function, arguments: &[Value]) -> Result<Value, Halt> {
        self.poll()?;
        if self.remaining == 0 {
            return Err(Halt::CaseLimit);
        }
        let arguments = match copy_values(arguments, self.ctx.bounds(), self.ctx.builder()) {
            Ok(arguments) => arguments,
            Err(stop) => return Err(Halt::Stop(carried(self.ctx, stop, None)?)),
        };
        let call = self.evaluator.call_observing_applications(
            &function.name,
            arguments,
            &ObjectEnvironment::default().with_unresolved_references(),
            self.ctx,
            ApplicationObservationOptions {
                function_case_limit: self.remaining,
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
                return Err(Halt::Stop(label::Stop::Cancelled(cause)))
            }
            Err(CallFailure::Storage { stop, .. }) => {
                return Err(Halt::Stop(carried(self.ctx, stop, None)?))
            }
            Err(CallFailure::Fault(fault)) if !call.unavailable_imported_call => {
                return Err(Halt::Fault(fault))
            }
            Err(_) => return Err(Halt::Unreproduced),
        };
        match evaluation.outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => Ok(value),
            // A semantic stop is the function's own answer: not a
            // reproduction. Every other stop is the route's and is carried.
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(_))) => {
                Err(Halt::Unreproduced)
            }
            FamilyOutcome::Evaluated(Outcome::Stopped(stop)) => Err(Halt::Stop(carried(
                self.ctx,
                stop,
                evaluation.stop.as_deref(),
            )?)),
            _ => Err(Halt::Unreproduced),
        }
    }

    fn poll(&self) -> Result<(), Halt> {
        match self.ctx.bounds().cancel().tripped() {
            Some(cause) => Err(Halt::Stop(label::Stop::Cancelled(cause))),
            None => Ok(()),
        }
    }
}

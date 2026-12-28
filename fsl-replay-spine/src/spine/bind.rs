// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-367: [`bind_scalar_operands`], the join of one admitted [`Call`]'s
//! named values to the operands of one scalar application occurrence.
//!
//! A driver that runs a generated scalar oracle needs the occurrence's
//! operands as an ordered `&[i64]` and the argument that fed each. The call
//! is admitted as [`super::run`] admits it (FR-100); the occurrence is
//! checked as FR-357's operator entry checks a claim's scalar node; the
//! operand structure comes from Contract IR's `scalar_application_operands`
//! and `parameter_declaration` on the caller's one admission of the emitted
//! bytes; nothing here reads or admits those bytes. Nothing here evaluates
//! the function.

use crate::spine::lifecycle::AdmittedModelsExt as _;
use filament_contract_model::{
    CheckedNodeId, CheckedPackageEvidence,
    CheckedPackageV2, CheckedParameterDeclarationError,
    CheckedScalarOperand, CheckedScalarOperandChild, CheckedScalarOperandError,
    CheckedScalarOperandRange,
};
use filament_exact::NodeKey;
use filament_exact::{Integer, Value, ValueType};
use fsl_foundation::exec::Exec;
use filament_semantic_value::location::ExpressionOwner as BodyOrigin;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::diagnostic::Code;
use fsl_package_base::CheckedPackage;
use fsl_package_base::wire_id::WireGraph;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use fsl_semantics::model::state::CompositeBounds;
use ix_trace_rs::implements;

use super::call::{
    admit_model_arguments, admit_unit_bounds, bind_arguments, convert_call_failure, copy_arguments,
    select, stop_refusal,
};
use super::{AdmittedModels, Call, CheckedUnit, EmittedUnit, RunRefusal};
use crate::spine::call_site::value_identity::callable_parameter_keys;
use crate::execute::scalar_site::walk::{applies, in_body};
use crate::scalar::operator::ScalarOperator;

/// The scalar claim's location (FR-357 Inputs, operator level).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScalarOccurrence {
    /// The enclosing function's declared name; it must equal
    /// [`Call::function`].
    pub function: String,
    /// The scalar application node.
    pub application: NodeKey,
    /// The occurrence key of that node.
    pub occurrence: OccurrenceKey,
}

/// The evidence Contract IR's reader needs to admit `emitted`'s bytes: the
/// emitter's own evidence, every domain package document the unit's `model`
/// declarations selected, and the admitted packages of the dependency
/// closure the unit's `import`s reached.
///
/// It reads no byte of `emitted`'s package. The caller admits those bytes
/// once with `filament_contract_model::read_checked_package` under this
/// evidence and passes the admitted [`CheckedPackageV2`] to
/// [`bind_scalar_operands`]. `imports` is the I2 reader's ceilings for the
/// dependency closure ([`super::SpineLimits::imports`]) and `emit` the
/// ceiling its emissions run under ([`super::SpineLimits::package`]). `cancel`
/// is the request's handle.
///
/// # Errors
///
/// What stopped the closure's reads: the limit a denied charge of
/// `i2.read_storage_bytes` reached, or the request's cancellation. Any other
/// refusal is an internal failure: the documents were admitted at I1 and the
/// closure was linked at S4.
pub fn admission_evidence<W: super::SourceWriter>(
    models: &AdmittedModels,
    checked: &CheckedUnit,
    emitted: &EmittedUnit,
    imports: fsl_package_base::V2ReadLimits,
    emit: fsl_package_base::EmitLimits,
    cancel: &filament_exact::Cancel,
) -> Result<CheckedPackageEvidence, Box<RunRefusal>> {
    let mut evidence = emitted.evidence().clone();
    supply_model_admission_documents(models.packages(), &mut evidence)
        .map_err(|_| fault("domain-package-documents-do-not-conflict"))?;
    let emissions = W::dependencies(checked.package(), emit, None)
        .map_err(|_| fault("dependency-closure-reads-back"))?;
    fsl_package_read::source_read::supply_closure(
        checked.package(),
        models.packages(),
        imports,
        &emissions,
        &mut evidence,
        cancel,
    )
    .map_err(|refusal| match refusal.stop() {
        Some(stop) => read_stop(stop.clone()),
        None => fault("dependency-closure-reads-back"),
    })?;
    Ok(evidence)
}

/// Supply the domain documents retained by the original model admission.
#[doc(hidden)]
pub fn supply_model_admission_documents(
    models: &fsl_semantics::model::intake::ModelPackageInput,
    evidence: &mut CheckedPackageEvidence,
) -> Result<(), filament_contract_model::CheckedPackageEvidenceInsertionError> {
    for (identity, document) in models.iter() {
        evidence.insert_domain_package_document(identity.as_str(), document.to_json_bytes())?;
    }
    Ok(())
}

/// The run refusal for what stopped a strict read on its own storage owner.
#[implements("FR-255-AC-16")]
fn read_stop(stop: filament_exact::Stop) -> Box<RunRefusal> {
    use fsl_foundation::{diagnostic::LimitExceeded, Setting};
    if let Some(limit) = LimitExceeded::of_storage_stop(Setting::I2ReadStorageBytes, &stop) {
        return Box::new(RunRefusal::Compile(Box::new(super::CompileRefusal::Limit(limit))));
    }
    Box::new(match stop {
        filament_exact::Stop::Cancelled { cause } => RunRefusal::Cancelled(cause),
        stop => RunRefusal::KernelStop(stop),
    })
}

/// What [`bind_scalar_operands`] settled.
#[derive(Debug)]
pub enum BindOutcome {
    /// Every operand bound.
    Bound(BoundScalarOperands),
    /// The occurrence or an operand refused; no operand list.
    Refused(BindRefusal),
}

/// The operands of one scalar application occurrence, bound to a call.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BoundScalarOperands {
    occurrence: ScalarOccurrence,
    operands: Vec<BoundOperand>,
}

impl BoundScalarOperands {
    /// The occurrence as supplied.
    pub fn occurrence(&self) -> &ScalarOccurrence {
        &self.occurrence
    }

    /// One operand per application argument, in the application's wire
    /// argument order.
    pub fn operands(&self) -> &[BoundOperand] {
        &self.operands
    }

    /// Each operand's value in operand order: the generated oracle's
    /// argument order.
    pub fn values(&self) -> Vec<i64> {
        self.operands.iter().map(|operand| operand.value).collect()
    }
}

/// One bound operand.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BoundOperand {
    /// Zero-based position in the application's arguments.
    pub ordinal: u64,
    /// The operand's concrete value.
    pub value: i64,
    /// The operand's inclusive range as Contract IR returns it.
    pub range: CheckedScalarOperandRange,
    /// What supplied the value.
    pub source: OperandSource,
}

/// What supplied a bound operand's value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum OperandSource {
    /// A parameter of the called function, supplied by a [`Call`] argument.
    Argument {
        /// The index of the supplying argument in [`Call::arguments`].
        argument: usize,
        /// The parameter's declared name.
        parameter: String,
        /// The parameter node the operand references.
        node: NodeKey,
        /// The parameter node's declared level, as decimal text.
        level: String,
    },
    /// An integer literal term of the application; no argument fed the
    /// operand.
    InlineLiteral,
}

/// Why the occurrence is not the claim's scalar application (FR-357's
/// causes, and the function name this requirement adds).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum BindIdentityCause {
    /// [`ScalarOccurrence::function`] differs from [`Call::function`].
    Function {
        /// The occurrence's function name.
        claimed: String,
        /// The call's function name.
        called: String,
    },
    /// The application is no node of the package, or lies outside the
    /// called function's body.
    Node {
        /// The claimed application node.
        node: NodeKey,
    },
    /// The node is no application of `add`, `sub`, `mul` or `negate`.
    Operator {
        /// The claimed application node.
        node: NodeKey,
    },
    /// The occurrence is not one of the node's occurrences in the called
    /// function's body.
    Occurrence {
        /// The claimed occurrence.
        occurrence: OccurrenceKey,
    },
}

/// Why an occurrence or an operand did not bind.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum BindRefusal {
    /// The occurrence is not the claim's scalar application.
    #[error("the occurrence does not name a scalar application of the called function: {0:?}")]
    ScalarIdentity(BindIdentityCause),
    /// Contract IR cannot read the application's operands.
    #[error("the application's operands cannot be read: {0}")]
    Operands(CheckedScalarOperandError),
    /// Operand `ordinal` is neither a literal nor a parameter.
    #[error("operand {ordinal} is neither a literal nor a parameter")]
    OperandNotParameter {
        /// The operand's position.
        ordinal: u64,
    },
    /// Operand `ordinal` references a parameter node that is no parameter of
    /// the called function, such as a `let` or quantifier binder.
    #[error(
        "operand {ordinal} references {parameter} at level {level}, which no argument supplies"
    )]
    OperandNotArgument {
        /// The operand's position.
        ordinal: u64,
        /// The parameter node's declared name.
        parameter: String,
        /// The parameter node's declared level, as decimal text.
        level: String,
    },
    /// Operand `ordinal`'s value is not representable as `i64`.
    #[error("operand {ordinal} has the value {value}, which is not an i64")]
    OperandNotNative {
        /// The operand's position.
        ordinal: u64,
        /// The value's decimal text.
        value: String,
    },
}

impl BindRefusal {
    /// The catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::ScalarIdentity(_) => Code::StaleDependency,
            Self::Operands(_)
            | Self::OperandNotParameter { .. }
            | Self::OperandNotArgument { .. } => Code::UnsupportedConstruct,
            Self::OperandNotNative { .. } => Code::InvalidRuntimeInput,
        }
    }

    /// The catalog cause, where the code has one here.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::ScalarIdentity(_) => Some("content-mismatch"),
            Self::Operands(_)
            | Self::OperandNotParameter { .. }
            | Self::OperandNotArgument { .. } => Some("expression-form"),
            Self::OperandNotNative { .. } => None,
        }
    }
}

test_support_public!(pub(crate),
/// Everything that stops a binding short of `Bound`.
#[derive(Debug)]
enum Halt {
    /// The original runtime or resource refusal.
    Run(Box<RunRefusal>),
    /// The original argument-binding refusal.
    Refused(BindRefusal),
}
);

impl From<Box<RunRefusal>> for Halt {
    fn from(refusal: Box<RunRefusal>) -> Self {
        Self::Run(refusal)
    }
}

impl From<BindRefusal> for Halt {
    fn from(refusal: BindRefusal) -> Self {
        Self::Refused(refusal)
    }
}

use super::call::call_run as fault;

/// Bind `call`'s named values to the operands of `occurrence` (FR-367).
///
/// `admitted` is Contract IR's admission of the unit's emitted bytes, made
/// once by the caller under [`admission_evidence`]; `models` and `checked`
/// are the I1 and S4 products those bytes were emitted from. The entry takes
/// no bytes and admits nothing: the operands are read from `admitted` as
/// given.
///
/// `Err` is [`super::run`]'s own refusal for the call's admission, and its
/// internal failure. It runs under the caller's route context `exec`, as
/// [`super::run`] does.
#[implements("FR-367-AC-5")]
pub fn bind_scalar_operands<W: super::SourceWriter>(
    admitted: &CheckedPackageV2,
    models: &AdmittedModels,
    checked: &CheckedUnit,
    call: &Call,
    occurrence: &ScalarOccurrence,
    environment: &ObjectEnvironment,
    exec: &Exec,
) -> Result<BindOutcome, Box<RunRefusal>> {
    let graph = WireGraph::new(
        admitted
            .resolved_graph()
            .nodes
            .iter()
            .map(|node| &node.node_id),
        exec.bounds(),
        exec.storage().budget(),
    )
    .map_err(|error| match error {
        fsl_package_base::wire_id::WireIdError::Stopped(stop) => stop_refusal(exec, stop),
        _ => fault("admitted-node-ids-rebuild-structural-keys"),
    })?;
    let package = Package {
        admitted,
        graph: &graph,
        models,
        checked: checked.package(),
    };
    match bind::<W>(&package, call, occurrence, environment, exec) {
        Ok(bound) => Ok(BindOutcome::Bound(bound)),
        Err(Halt::Refused(refusal)) => Ok(BindOutcome::Refused(refusal)),
        Err(Halt::Run(refusal)) => Err(refusal),
    }
}

test_support_public!(pub(crate),
/// The entry's inputs that describe the package.
#[derive(Clone, Copy)]
struct Package<'a> {
    /// The original admitted checked-package tables.
    pub admitted: &'a CheckedPackageV2,
    /// `admitted`'s graph, against which its ids' index segments resolve.
    pub graph: &'a WireGraph,
    /// The original admitted model packages available to the call.
    pub models: &'a AdmittedModels,
    /// The checked source package that owns the selected callable.
    pub checked: &'a CheckedPackage,
}
);

#[implements("FR-650-AC-24")]
fn bind<W: super::SourceWriter>(
    package: &Package<'_>,
    call: &Call,
    occurrence: &ScalarOccurrence,
    objects: &ObjectEnvironment,
    exec: &Exec,
) -> Result<BoundScalarOperands, Halt> {
    let checked = package.checked;
    let selected = select(checked, &call.function, exec)?;
    let arguments = bind_arguments(selected.parameters, copy_arguments(&call.arguments, exec)?)?;
    let types = checked.checked().scope().types();
    admit_model_arguments(
        package.models.models(),
        types,
        selected.parameters,
        &arguments,
        objects,
        exec,
    )?;
    let composite = CompositeBounds::of(
        package.models.models().iter().map(|model| &model.view),
        exec.bounds(),
        exec.storage().budget(),
    )
    .map_err(|stop| stop_refusal(exec, stop))?;
    admit_unit_bounds(&composite, types, selected.parameters, &arguments, None, exec)?;
    admit_values(selected.parameters, &arguments, call, objects, types, exec)?;
    let (application, origin) = locate::<W>(checked, package.graph, call, occurrence)?;
    let operands = package
        .admitted
        .scalar_application_operands(&application, &origin)
        .map_err(BindRefusal::Operands)?;
    let resolver = Resolver::new(package, call, selected.parameters, &arguments, exec)?;
    let operands = resolver.bind(&operands)?;
    Ok(BoundScalarOperands {
        occurrence: occurrence.clone(),
        operands,
    })
}

/// The admission [`super::run`]'s S6a call makes before it evaluates.
fn admit_values(
    parameters: &[(String, ValueType)],
    arguments: &[Value],
    call: &Call,
    objects: &ObjectEnvironment,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    exec: &Exec,
) -> Result<(), Box<RunRefusal>> {
    let cancel = exec.bounds().cancel();
    let cancelled = |cause| Box::new(RunRefusal::Cancelled(cause));
    if let Some(cause) = cancel.cause() {
        return Err(cancelled(cause));
    }
    let (bounds, storage) = (exec.bounds(), exec.storage().budget());
    let mut run = filament_semantic_value::supplied_stop::SuppliedRun::new(
        call.supplied,
        bounds.clone(),
        storage.clone(),
    )
    .map_err(|stop| Box::new(RunRefusal::Supplied(stop)))?;
    fsl_eval::value::admit_arguments(parameters, arguments, objects, types, &mut run, bounds, storage)
        .map_err(|failure| convert_call_failure(failure, exec))?;
    match cancel.tripped() {
        Some(cause) => Err(cancelled(cause)),
        None => Ok(()),
    }
}

/// For each declared parameter, the index of its argument in
/// [`Call::arguments`]. The join was admitted, so each parameter has one.
fn supplied_positions(
    parameters: &[(String, ValueType)],
    call: &Call,
    exec: &Exec,
) -> Result<Vec<usize>, Box<RunRefusal>> {
    let mut positions = Vec::new();
    for (name, _) in parameters {
        exec.bounds()
            .poll()
            .map_err(|stop| stop_refusal(exec, stop))?;
        for (index, argument) in call.arguments.iter().enumerate() {
            exec.bounds()
                .poll()
                .map_err(|stop| stop_refusal(exec, stop))?;
            if argument.parameter == *name {
                positions.push(index);
                break;
            }
        }
    }
    Ok(positions)
}

/// Check `occurrence` as FR-357's operator entry checks a claim's scalar
/// node, in the order FR-367 Behavior 2 states.
#[ix_trace_rs::string_edge]
#[implements("FR-367-AC-5")]
fn locate<W: super::SourceWriter>(
    checked: &CheckedPackage,
    wire: &WireGraph,
    call: &Call,
    occurrence: &ScalarOccurrence,
) -> Result<(CheckedNodeId, filament_contract_model::CheckedOccurrence), BindRefusal> {
    let identity = |cause| BindRefusal::ScalarIdentity(cause);
    if occurrence.function != call.function {
        return Err(identity(BindIdentityCause::Function {
            claimed: occurrence.function.clone(),
            called: call.function.clone(),
        }));
    }
    let node = occurrence.application.clone();
    let not_a_node = || identity(BindIdentityCause::Node { node: node.clone() });
    let graph = checked.checker_record().semantic_graph();
    let semantic = graph.node(node.clone()).ok_or_else(not_a_node)?;
    let callable = checked
        .checked()
        .functions()
        .callable(&call.function)
        .ok_or_else(not_a_node)?;
    if !in_body(graph, callable.identity(), semantic.key()) {
        return Err(not_a_node());
    }
    if ![
        ScalarOperator::Add,
        ScalarOperator::Subtract,
        ScalarOperator::Multiply,
        ScalarOperator::Negate,
    ]
    .into_iter()
    .any(|operator| applies(semantic, operator))
    {
        return Err(identity(BindIdentityCause::Operator { node }));
    }
    let absent = || {
        identity(BindIdentityCause::Occurrence {
            occurrence: occurrence.occurrence.clone(),
        })
    };
    if *occurrence.occurrence.node() != node {
        return Err(absent());
    }
    let origin = occurrence.occurrence.origin();
    checked
        .checked()
        .occurrences()
        .resolve(&semantic.key(), origin)
        .filter(|location| {
            matches!(&location.origin, BodyOrigin::Body { function, .. }
                if *function == call.function)
        })
        .ok_or_else(absent)?;
    let checked_origin = W::checked_occurrence(origin).ok_or_else(absent)?;
    let application = wire.wire_id(&node).map_err(|_| not_a_node())?;
    Ok((application, checked_origin))
}

/// A bound operand's value: an inline literal, or the admitted argument
/// it reads, borrowed rather than copied.
enum OperandValue<'a> {
    Literal(i128),
    Argument(&'a Integer),
}

/// A bound operand before the `i64` check.
struct Resolved<'a> {
    ordinal: u64,
    value: OperandValue<'a>,
    range: CheckedScalarOperandRange,
    source: OperandSource,
}

test_support_public!(pub(crate),
/// Decides each operand's source and value (FR-367 Behavior 4 and 5).
struct Resolver<'a> {
    ir: &'a CheckedPackageV2,
    /// `ir`'s graph.
    graph: &'a WireGraph,
    /// The called function's parameters in declared order.
    parameters: &'a [(String, ValueType)],
    /// Their node ids, in the same order.
    parameter_nodes: Vec<NodeKey>,
    /// The admitted argument values, in declared parameter order.
    arguments: &'a [Value],
    /// Their indices in `Call.arguments`, in declared parameter order.
    supplied_at: Vec<usize>,
    /// The route context an argument operand is spelled under.
    exec: &'a Exec<'a>,
}
);

impl<'a> Resolver<'a> {
    test_support_public!(pub(crate),
    /// Resolve the original callable and supplied arguments against this package.
    fn new(
        package: &Package<'a>,
        call: &Call,
        parameters: &'a [(String, ValueType)],
        arguments: &'a [Value],
        exec: &'a Exec<'a>,
    ) -> Result<Self, Box<RunRefusal>> {
        let checked = package.checked;
        let callable = checked
            .checked()
            .functions()
            .callable(&call.function)
            .ok_or_else(|| fault("selected-function-is-callable"))?;
        let parameter_nodes = callable_parameter_keys(checked, &callable)
            .map_err(|fault| Box::new(RunRefusal::Fault(fault)))?;
        Ok(Self {
            ir: package.admitted,
            graph: package.graph,
            parameters,
            parameter_nodes,
            arguments,
            supplied_at: supplied_positions(parameters, call, exec)?,
            exec,
        })
    }
    );

    test_support_public!(pub(crate),
    /// Resolve every operand's source in ordinal order, then check each
    /// value for `i64`, lowest ordinal first.
    fn bind(&self, operands: &[CheckedScalarOperand]) -> Result<Vec<BoundOperand>, Halt> {
        let mut resolved = Vec::new();
        for operand in operands {
            self.exec
                .bounds()
                .poll()
                .map_err(|stop| Halt::Run(stop_refusal(self.exec, stop)))?;
            resolved.push(self.resolve(operand)?);
        }
        let mut bound = Vec::new();
        for operand in resolved {
            self.exec
                .bounds()
                .poll()
                .map_err(|stop| Halt::Run(stop_refusal(self.exec, stop)))?;
            let value = match operand.value {
                OperandValue::Literal(value) => {
                    i64::try_from(value).map_err(|_| BindRefusal::OperandNotNative {
                        ordinal: operand.ordinal,
                        value: value.to_string(),
                    })?
                }
                OperandValue::Argument(value) => {
                    let text = value
                        .to_decimal_text(self.exec.bounds(), self.exec.storage().budget())
                        .map_err(|stop| Halt::Run(stop_refusal(self.exec, stop)))?;
                    text.parse::<i64>().map_err(|_| BindRefusal::OperandNotNative {
                        ordinal: operand.ordinal,
                        value: text.as_str().to_owned(),
                    })?
                }
            };
            bound.push(BoundOperand {
                ordinal: operand.ordinal,
                value,
                range: operand.range,
                source: operand.source,
            });
        }
        Ok(bound)
    }
    );

    fn resolve(&self, operand: &CheckedScalarOperand) -> Result<Resolved<'a>, Halt> {
        let ordinal = operand.ordinal;
        let resolved = |value, source| Resolved {
            ordinal,
            value,
            range: operand.range,
            source,
        };
        let id = match &operand.child {
            CheckedScalarOperandChild::InlineLiteral { .. } => {
                return Ok(resolved(
                    OperandValue::Literal(operand.range.lower),
                    OperandSource::InlineLiteral,
                ));
            }
            CheckedScalarOperandChild::GraphChild(id) => id,
        };
        let node = self
            .graph
            .key(id, self.exec.bounds(), self.exec.storage().budget())
            .map_err(|error| match error {
                fsl_package_base::wire_id::WireIdError::Stopped(stop) => {
                    Halt::Run(stop_refusal(self.exec, stop))
                }
                _ => Halt::Run(fault("operand-child-id-is-a-wire-node-id")),
            })?;
        let declaration = self
            .ir
            .parameter_declaration(id)
            .map_err(|error| match error {
                CheckedParameterDeclarationError::NotParameter => {
                    Halt::Refused(BindRefusal::OperandNotParameter { ordinal })
                }
                CheckedParameterDeclarationError::UnknownNode
                | CheckedParameterDeclarationError::MalformedBody => {
                    Halt::Run(fault("operand-parameter-node-is-well-formed"))
                }
            })?;
        let level = declaration.level.to_string();
        let mut position = None;
        for (index, node_id) in self.parameter_nodes.iter().enumerate() {
            self.exec
                .bounds()
                .poll()
                .map_err(|stop| Halt::Run(stop_refusal(self.exec, stop)))?;
            if *node_id == node {
                position = Some(index);
                break;
            }
        }
        let Some(position) = position else {
            return Err(Halt::Refused(BindRefusal::OperandNotArgument {
                ordinal,
                parameter: declaration.name.to_string(),
                level,
            }));
        };
        let (name, _) = self
            .parameters
            .get(position)
            .ok_or_else(|| Halt::Run(fault("parameter-node-has-a-declared-parameter")))?;
        if **name != *declaration.name {
            return Err(Halt::Run(fault("parameter-node-name-is-the-declared-name")));
        }
        let (Some(Value::Integer(value)), Some(argument)) =
            (self.arguments.get(position), self.supplied_at.get(position))
        else {
            return Err(Halt::Run(fault("integer-operand-has-an-integer-argument")));
        };
        Ok(resolved(
            OperandValue::Argument(value),
            OperandSource::Argument {
                argument: *argument,
                parameter: name.clone(),
                node,
                level,
            },
        ))
    }
}

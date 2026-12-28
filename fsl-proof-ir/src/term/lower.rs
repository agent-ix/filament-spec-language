// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered lowering of original package terms into the shared Program.

use filament_contract_model::{
    CheckedApplicationOperation, CheckedLiteralValue, CheckedNodeId, CheckedTerm,
    ExactTypeProjection, ExactTypeProjectionBoundedError,
};
use filament_exact::{Bounds, IeeeValue, Stop, StorageBudget, StorageLease};
use ix_trace_rs::implements;

use crate::law::{CatalogLaw, ExactApplication, Law, OperationId};
use crate::shape::{Declarations, ReferenceDomain, Shape};

use super::control::{self, Conditional, Demand};
use super::storage as memory;
use super::{
    BlockId, Child, Constant, Diagnostic, DiagnosticCode, Instruction, InstructionInput,
    Occurrence, Op, ProgramBuilder, ProofRefusal, ReadBinding, ReadSite, ShapeId, SiteId, Slot,
    TypedSlot, Value, ValueType,
};

static BOOLEAN_DOMAIN: ValueType = ValueType::Boolean;
static INTEGER_DOMAIN: ValueType = ValueType::Integer;
static STRING_DOMAIN: ValueType = ValueType::String;
static UUID_DOMAIN: ValueType = ValueType::Uuid;
static TIMESTAMP_DOMAIN: ValueType = ValueType::Timestamp;

pub(super) const fn canonical_scalar_domain(domain: &ValueType) -> Option<&'static ValueType> {
    match domain {
        ValueType::Boolean => Some(&BOOLEAN_DOMAIN),
        ValueType::Integer => Some(&INTEGER_DOMAIN),
        ValueType::String => Some(&STRING_DOMAIN),
        ValueType::Uuid => Some(&UUID_DOMAIN),
        ValueType::Timestamp => Some(&TIMESTAMP_DOMAIN),
        _ => None,
    }
}

mod branch;
mod case;
mod construct;
mod query;
mod scoped;

#[derive(Clone, Copy)]
pub(super) struct Input<'a> {
    pub(super) read: ReadSite<'a>,
    pub(super) slot: Slot,
}

#[derive(Clone, Copy)]
struct Operand<'a> {
    slot: Slot,
    domain: &'a ValueType,
}

type Target<'a> = (SiteId, ShapeId, &'a ValueType);

enum InstructionSource<'a> {
    Application(&'a CheckedTerm),
    DecisiveValue(&'a CheckedApplicationOperation),
    Union(crate::shape::Tag, &'a [CheckedTerm]),
}

#[derive(Clone, Copy)]
enum Placement<'a> {
    Root,
    Inferred,
    Arm(Target<'a>),
}

struct Arm<'a> {
    block: BlockId,
    params: Box<[TypedSlot]>,
    body: Vec<Instruction<'a>>,
    body_storage: StorageLease,
    first: usize,
    result: Target<'a>,
}

enum Step<'a> {
    Visit {
        term: &'a CheckedTerm,
        placement: Placement<'a>,
    },
    Apply {
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: Target<'a>,
        first: usize,
    },
    Upcast {
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        path: &'a CheckedTerm,
        result_type: &'a CheckedNodeId,
        placement: Placement<'a>,
        first: usize,
    },
    ConstructUnion {
        source: &'a CheckedTerm,
        tag: crate::shape::Tag,
        payload: &'a [CheckedTerm],
        target: Target<'a>,
        first: usize,
    },
    BindLocal {
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: Target<'a>,
        first: usize,
    },
    EndBinding {
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: Target<'a>,
        first: usize,
        child: Child,
    },
    BeginQuery {
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: Target<'a>,
        first: usize,
    },
    EndQuery {
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: Target<'a>,
        first: usize,
        child: Child,
        locals: usize,
    },
    SelectCase {
        term: &'a CheckedTerm,
        target: Target<'a>,
        first: usize,
    },
    BeginCaseArm {
        shape: ShapeId,
        tag: crate::shape::Tag,
        argument: &'a CheckedTerm,
        block: BlockId,
        target: Target<'a>,
    },
    EndCaseArm(usize),
    JoinCase {
        term: &'a CheckedTerm,
        target: Target<'a>,
        selector: Slot,
        tags: Box<[crate::shape::Tag]>,
        children: Box<[Child]>,
    },
    Choose {
        term: &'a CheckedTerm,
        demand: Conditional,
        target: Target<'a>,
        first: usize,
    },
    BeginArm {
        block: BlockId,
        checked: &'a CheckedTerm,
        demand: Demand,
        target: Target<'a>,
    },
    EndArm,
    Join {
        term: &'a CheckedTerm,
        target: Target<'a>,
        selector: Slot,
        children: [Child; 2],
    },
}

/// Compile the exact selected term after its original parameter reads.
#[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
pub(super) fn condition<'a, J, S, A>(
    builder: &mut ProgramBuilder<'a, J, S, A>,
    declarations: &impl Declarations<'a>,
    (bounds, storage, retained): (&Bounds, &StorageBudget, &mut StorageLease),
    original: ReadSite<'a>,
    target: (SiteId, ShapeId),
    inputs: &[Input<'a>],
    body: &mut Vec<Instruction<'a>>,
) -> Result<Slot, ProofRefusal<'a>> {
    let location = original.occurrence();
    let mut compiler = Compiler {
        builder,
        declarations,
        bounds,
        storage,
        retained,
        original,
        target,
        inputs,
        body,
        pending: Vec::new(),
        operands: Vec::new(),
        arms: Vec::new(),
        locals: Vec::new(),
        scratch: storage.reserve(0)?,
    };
    compiler.enqueue(Step::Visit {
        term: original.path(),
        placement: Placement::Root,
    })?;
    while let Some(step) = compiler.pending.pop() {
        bounds.poll()?;
        match step {
            Step::Visit { term, placement } => compiler.visit(term, placement)?,
            Step::Apply {
                term,
                law,
                target,
                first,
            } => compiler.apply(term, law, target, first)?,
            Step::Upcast {
                term,
                law,
                path,
                result_type,
                placement,
                first,
            } => {
                compiler.upcast(term, law, (path, result_type, placement), first)?;
            }
            Step::ConstructUnion {
                tag,
                payload,
                target,
                first,
                ..
            } => {
                compiler.construct_union(tag, payload, target, first)?;
            }
            Step::BindLocal {
                term,
                law,
                target,
                first,
            } => {
                compiler.bind_local(term, law, target, first)?;
            }
            Step::EndBinding {
                term,
                law,
                target,
                first,
                child,
            } => {
                compiler.end_binding(term, law, target, first, child)?;
            }
            Step::BeginQuery {
                term,
                law,
                target,
                first,
            } => {
                compiler.begin_query(term, law, target, first)?;
            }
            Step::EndQuery {
                term,
                law,
                target,
                first,
                child,
                locals,
            } => {
                compiler.end_query(term, law, target, first, child, locals)?;
            }
            Step::SelectCase {
                term,
                target,
                first,
            } => compiler.select_case(term, target, first)?,
            Step::BeginCaseArm {
                shape,
                tag,
                argument,
                block,
                target,
            } => {
                compiler.begin_case_arm((shape, tag), argument, block, target)?;
            }
            Step::EndCaseArm(locals) => compiler.locals.truncate(locals),
            Step::JoinCase {
                term,
                target,
                selector,
                tags,
                children,
            } => {
                compiler.join_case(term, target, selector, (tags, children))?;
            }
            Step::Choose {
                term,
                demand,
                target,
                first,
            } => {
                compiler.choose(term, demand, target, first)?;
            }
            Step::BeginArm {
                block,
                checked,
                demand,
                target,
            } => {
                compiler.begin_arm(block, checked, demand, target)?;
            }
            Step::EndArm => compiler.end_arm()?,
            Step::Join {
                term,
                target,
                selector,
                children,
            } => {
                compiler.join(term, target, selector, children)?;
            }
        }
    }
    match compiler.operands.as_slice() {
        [operand] => Ok(operand.slot),
        _ => Err(Diagnostic::at(DiagnosticCode::InvalidProgram, location).into()),
    }
}

struct Compiler<'a, 'work, J, S, A, D> {
    builder: &'work mut ProgramBuilder<'a, J, S, A>,
    declarations: &'work D,
    bounds: &'work Bounds,
    storage: &'work StorageBudget,
    retained: &'work mut StorageLease,
    original: ReadSite<'a>,
    target: (SiteId, ShapeId),
    inputs: &'work [Input<'a>],
    body: &'work mut Vec<Instruction<'a>>,
    pending: Vec<Step<'a>>,
    operands: Vec<Operand<'a>>,
    arms: Vec<Arm<'a>>,
    locals: Vec<(Option<&'a CheckedNodeId>, Operand<'a>)>,
    scratch: StorageLease,
}

impl<'a, J, S, A, D: Declarations<'a>> Compiler<'a, '_, J, S, A, D> {
    fn enqueue(&mut self, step: Step<'a>) -> Result<(), Stop> {
        memory::push(&mut self.pending, step, &mut self.scratch, self.storage)
    }

    fn visit(
        &mut self,
        path: &'a CheckedTerm,
        placement: Placement<'a>,
    ) -> Result<(), ProofRefusal<'a>> {
        let location = self.original.occurrence();
        let package = location.package();
        let mut term = path;
        let mut subject = None;
        let mut references = 0;
        while let CheckedTerm::Reference { target } = term {
            self.bounds.poll()?;
            if let Some(operand) = self.parameter(location, target)? {
                let required = match placement {
                    Placement::Root => Some(self.original.domain()),
                    Placement::Arm((_, _, domain)) => Some(domain),
                    Placement::Inferred => None,
                };
                if let Some(domain) = required {
                    if !domain.try_eq_bounded(operand.domain, self.bounds, self.storage)? {
                        return Err(self.invalid());
                    }
                }
                return Ok(memory::push(
                    &mut self.operands,
                    operand,
                    &mut self.scratch,
                    self.storage,
                )?);
            }
            // A path following only graph references cannot visit more
            // distinct nodes than this admission owns.
            if references == package.structural_keys().len() {
                return Err(self.missing());
            }
            references += 1;
            if package.node_kind(target)
                == Some(filament_contract_model::CheckedNodeKind::Value(
                    filament_contract_model::ValueForm::UnionValue,
                ))
            {
                let node = super::producer::original_node(package, target, self.bounds)?
                    .ok_or_else(|| self.missing())?;
                return self.begin_union(path, node, placement);
            }
            subject = Some(target);
            term = package.term(target).ok_or_else(|| self.missing())?;
        }
        match term {
            CheckedTerm::Literal { type_id, .. } => {
                self.literal(path, term, (type_id, subject.unwrap_or(type_id)), placement)
            }
            CheckedTerm::Application {
                operation,
                arguments,
                result_type,
                ..
            } => {
                for step in &self.pending {
                    self.bounds.poll()?;
                    if matches!(
                        step,
                        Step::Apply { term: active, .. }
                        | Step::Upcast { term: active, .. }
                        | Step::BindLocal { term: active, .. }
                        | Step::EndBinding { term: active, .. }
                        | Step::BeginQuery { term: active, .. }
                        | Step::EndQuery { term: active, .. }
                        | Step::SelectCase { term: active, .. }
                        | Step::JoinCase { term: active, .. }
                        | Step::Choose { term: active, .. }
                        | Step::Join { term: active, .. } if std::ptr::eq(*active, term)
                    ) {
                        return Err(self.missing());
                    }
                }
                let first = self.operands.len();
                let identity = operation
                    .read()
                    .ok()
                    .and_then(|operation| OperationId::from_identity(operation.identity));
                if identity == Some(OperationId::ReferenceUpcast) {
                    let law = CatalogLaw::exact(operation).ok_or_else(|| self.missing())?;
                    let [operand] = arguments.as_slice() else {
                        return Err(self.invalid());
                    };
                    self.enqueue(Step::Upcast {
                        term,
                        law,
                        path,
                        result_type,
                        placement,
                        first,
                    })?;
                    self.enqueue(Step::Visit {
                        term: operand,
                        placement: Placement::Inferred,
                    })?;
                    return Ok(());
                }
                let target = self.result_site_with_reference(
                    path,
                    (result_type, subject.unwrap_or(result_type)),
                    placement,
                    None,
                )?;
                if identity == Some(OperationId::ControlCase) {
                    let [scrutinee, ..] = arguments.as_slice() else {
                        return Err(self.invalid());
                    };
                    self.enqueue(Step::SelectCase {
                        term,
                        target,
                        first,
                    })?;
                    self.enqueue(Step::Visit {
                        term: scrutinee,
                        placement: Placement::Inferred,
                    })?;
                    return Ok(());
                }
                if let Some(law) = CatalogLaw::scoped_binding(operation) {
                    return self.begin_binding(term, law, target, first);
                }
                if let Some(law) = CatalogLaw::collection_query(operation) {
                    return self.queue_query(term, law, target, first);
                }
                if let Some(demand) = control::conditional(operation) {
                    if arguments.len() != demand.arity {
                        return Err(self.invalid());
                    }
                    self.enqueue(Step::Choose {
                        term,
                        demand,
                        target,
                        first,
                    })?;
                    self.enqueue(Step::Visit {
                        term: &arguments[0],
                        placement: Placement::Inferred,
                    })?;
                    return Ok(());
                }
                let law = CatalogLaw::exact(operation).ok_or_else(|| self.missing())?;
                let signature = law.operation().signature();
                if arguments.len() < signature.operands.len()
                    || (signature.rest.is_none() && arguments.len() != signature.operands.len())
                {
                    return Err(self.invalid());
                }
                self.enqueue(Step::Apply {
                    term,
                    law,
                    target,
                    first,
                })?;
                for argument in arguments.iter().rev() {
                    self.enqueue(Step::Visit {
                        term: argument,
                        placement: Placement::Inferred,
                    })?;
                }
                Ok(())
            }
            // These forms need their own admitted evidence or an ordered
            // demand recipe. They cannot become external observations.
            CheckedTerm::DependencyReference { .. }
            | CheckedTerm::Aggregate { .. }
            | CheckedTerm::Binding { .. }
            | CheckedTerm::Frame { .. }
            | CheckedTerm::AbstractionRelation { .. }
            | CheckedTerm::ModelCorrespondence { .. }
            | CheckedTerm::StepRead { .. }
            | CheckedTerm::StepIdentityType { .. }
            | CheckedTerm::ImplementationGuarantee { .. }
            | CheckedTerm::ComponentComposition { .. }
            | CheckedTerm::Refinement { .. }
            | CheckedTerm::ExtensionForm { .. }
            | CheckedTerm::NominalBody(_)
            | CheckedTerm::OperationAnchorBody(_)
            | CheckedTerm::Reference { .. } => Err(self.missing()),
        }
    }

    fn parameter(
        &self,
        location: Occurrence<'a>,
        target: &CheckedNodeId,
    ) -> Result<Option<Operand<'a>>, ProofRefusal<'a>> {
        let Some(key) = location.package().structural_key(target) else {
            return Err(self.missing());
        };
        for (position, (binder, operand)) in self.locals.iter().enumerate().rev() {
            self.bounds.poll()?;
            if binder
                .and_then(|binder| location.package().structural_key(binder))
                .is_some_and(|binder| std::ptr::eq(binder, key))
            {
                return Ok(Some(Operand {
                    slot: self.captured(self.inputs.len() + position, operand.slot),
                    domain: operand.domain,
                }));
            }
        }
        for (position, input) in self.inputs.iter().enumerate() {
            self.bounds.poll()?;
            let original = input
                .read
                .binding()
                .map(ReadBinding::target)
                .or_else(|| {
                    input
                        .read
                        .call_result()
                        .and_then(super::CallResult::binding)
                })
                .unwrap_or(input.read.occurrence().node());
            let input_key = location.package().structural_key(original);
            if input_key.is_some_and(|input_key| std::ptr::eq(input_key, key)) {
                return Ok(Some(Operand {
                    slot: self.captured(position, input.slot),
                    domain: input.read.domain(),
                }));
            }
        }
        Ok(None)
    }

    fn literal(
        &mut self,
        path: &'a CheckedTerm,
        term: &'a CheckedTerm,
        types: (&CheckedNodeId, &CheckedNodeId),
        placement: Placement<'a>,
    ) -> Result<(), ProofRefusal<'a>> {
        let literal = term
            .literal_read(self.bounds, self.storage)?
            .ok_or_else(|| self.invalid())?;
        let value = match literal.value {
            CheckedLiteralValue::Boolean(value) => Value::Boolean(value),
            CheckedLiteralValue::Integer(value) => Value::Integer(value),
            CheckedLiteralValue::Rational {
                numerator,
                denominator,
            } => Value::Rational(filament_exact::Rational::from_parts(
                &numerator,
                &denominator,
                self.bounds,
                self.storage,
            )?),
            CheckedLiteralValue::Float32Bits(bits) => Value::Float(IeeeValue::binary32(bits)),
            CheckedLiteralValue::Float64Bits(bits) => Value::Float(IeeeValue::binary64(bits)),
            CheckedLiteralValue::Decimal { coefficient, scale } => {
                let scale = u32::try_from(scale).map_err(|_| self.invalid())?;
                Value::Decimal(filament_exact::Decimal::from_coefficient(
                    coefficient,
                    scale,
                    self.bounds,
                    self.storage,
                )?)
            }
            CheckedLiteralValue::Text(_)
            | CheckedLiteralValue::String(_)
            | CheckedLiteralValue::Bytes(_)
            | CheckedLiteralValue::JsonObject(_)
            | CheckedLiteralValue::Uuid(_)
            | CheckedLiteralValue::Timestamp(_)
            | CheckedLiteralValue::Enum(_)
            | CheckedLiteralValue::None
            | CheckedLiteralValue::Reference(_) => return Err(self.missing()),
        };
        let target = self.result_site_with_reference(path, types, placement, None)?;
        self.constant(value, target, None)
    }

    fn constant(
        &mut self,
        value: Value,
        target: Target<'a>,
        synthesis: Option<&'a CheckedApplicationOperation>,
    ) -> Result<(), ProofRefusal<'a>> {
        if !target.2.admits(&value, self.bounds, self.storage)? {
            return Err(self.invalid());
        }
        memory::reserve(&mut self.builder.constants, 1, self.retained, self.storage)?;
        let constant = self.builder.retain_constant(Constant::Owned(value))?;
        self.emit(
            Op::Const(constant),
            target,
            Box::new([]),
            Box::new([]),
            synthesis.map(InstructionSource::DecisiveValue),
        )
    }

    fn result_site(
        &mut self,
        path: &'a CheckedTerm,
        type_id: &CheckedNodeId,
        placement: Placement<'a>,
    ) -> Result<Target<'a>, ProofRefusal<'a>> {
        self.result_site_with_reference(path, (type_id, type_id), placement, None)
    }

    fn result_site_with_reference(
        &mut self,
        path: &'a CheckedTerm,
        (type_id, subject): (&CheckedNodeId, &CheckedNodeId),
        placement: Placement<'a>,
        reference_source: Option<ReferenceDomain<'a>>,
    ) -> Result<Target<'a>, ProofRefusal<'a>> {
        // Project the original expression or value when it owns the result.
        // In isolation, a declared type node can project only its carrier.
        let projected = self.project_type(subject)?;
        let expected = match placement {
            Placement::Root => Some((self.target.0, self.target.1, self.original.domain())),
            Placement::Arm(target) => Some(target),
            Placement::Inferred => None,
        };
        if let Some(target) = expected {
            if !projected
                .value_type()
                .try_eq_bounded(target.2, self.bounds, self.storage)?
            {
                return Err(self.invalid());
            }
            return Ok(target);
        }
        let projected = projected.value_type();
        let original = self.original.occurrence();
        let domain =
            if projected.try_eq_bounded(self.original.domain(), self.bounds, self.storage)? {
                self.original.domain()
            } else if let Some(domain) = canonical_scalar_domain(projected) {
                domain
            } else if let Some(domain) = self
                .declarations
                .inferred_type(original.package(), subject)
                .or_else(|| self.declarations.inferred_type(original.package(), type_id))
            {
                if !domain.try_eq_bounded(projected, self.bounds, self.storage)? {
                    return Err(self.invalid());
                }
                domain
            } else if matches!(projected, ValueType::Decimal(_)) {
                self.decimal_input_domain(projected)?
            } else {
                return Err(self.missing());
            };
        let read = ReadSite::project(
            self.original.occurrence(),
            self.original.phase(),
            self.original.lane(),
            path,
            domain,
        );
        let shape = self.builder.project_shape_with_reference(
            read,
            self.declarations,
            self.bounds,
            self.storage,
            reference_source,
        )?;
        memory::reserve(&mut self.builder.sites, 1, self.retained, self.storage)?;
        let site = self.builder.site(read, shape)?;
        Ok((site, shape, domain))
    }

    // Decimal literals may share the declared domain of an original operand.
    // Reuse that retained domain only after checking the full projection.
    fn decimal_input_domain(
        &self,
        projected: &ValueType,
    ) -> Result<&'a ValueType, ProofRefusal<'a>> {
        for input in self.inputs {
            let domain = input.read.domain();
            if domain.try_eq_bounded(projected, self.bounds, self.storage)? {
                return Ok(domain);
            }
        }
        Err(self.missing())
    }

    fn project_type(
        &self,
        subject: &CheckedNodeId,
    ) -> Result<ExactTypeProjection, ProofRefusal<'a>> {
        self.original
            .occurrence()
            .package()
            .project_exact_type_bounded(
                subject,
                self.declarations.exact_identities(),
                self.bounds,
                self.storage,
            )
            .map_err(|error| match error {
                ExactTypeProjectionBoundedError::Refused(_) => self.missing(),
                ExactTypeProjectionBoundedError::Stopped(stop) => ProofRefusal::Stopped(stop),
            })
    }

    fn site_at(
        &mut self,
        path: &'a CheckedTerm,
        shape: ShapeId,
        domain: &'a ValueType,
    ) -> Result<SiteId, ProofRefusal<'a>> {
        let original = self.original;
        let read = ReadSite::project(
            original.occurrence(),
            original.phase(),
            original.lane(),
            path,
            domain,
        );
        memory::reserve(&mut self.builder.sites, 1, self.retained, self.storage)?;
        Ok(self.builder.site(read, shape)?)
    }

    fn upcast(
        &mut self,
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        (path, result_type, placement): (&'a CheckedTerm, &'a CheckedNodeId, Placement<'a>),
        first: usize,
    ) -> Result<(), ProofRefusal<'a>> {
        let [operand] = &self.operands[first..] else {
            return Err(self.invalid());
        };
        let shape = self.builder.slots[operand.slot.ordinal() as usize];
        let Some(Shape::Ref(source)) = self.builder.shapes[shape.ordinal() as usize].as_ref()
        else {
            return Err(self.invalid());
        };
        let target = self.result_site_with_reference(
            path,
            (result_type, result_type),
            placement,
            Some(*source),
        )?;
        self.apply(term, law, target, first)
    }

    fn apply(
        &mut self,
        term: &'a CheckedTerm,
        mut law: CatalogLaw<'a>,
        target: (SiteId, ShapeId, &'a ValueType),
        first: usize,
    ) -> Result<(), ProofRefusal<'a>> {
        let operands = &self.operands[first..];
        let exact = law.exact_application().ok_or_else(|| self.missing())?;
        if !exact.admits_domains(
            operands.iter().map(|operand| operand.domain),
            target.2,
            self.bounds,
            self.storage,
        )? {
            return Err(self.invalid());
        }
        if matches!(exact, ExactApplication::ReferenceUpcast) {
            let [operand] = operands else {
                return Err(self.invalid());
            };
            let source = self.builder.slots[operand.slot.ordinal() as usize];
            let (Some(Shape::Ref(source)), Some(Shape::Ref(destination))) = (
                &self.builder.shapes[source.ordinal() as usize],
                &self.builder.shapes[target.1.ordinal() as usize],
            ) else {
                return Err(self.invalid());
            };
            match source.admits_upcast(destination, self.bounds, self.storage)? {
                Some(true) => {}
                Some(false) => return Err(self.invalid()),
                None => return Err(self.missing()),
            }
        }
        if matches!(exact, ExactApplication::QuantityConvert(_))
            || matches!(exact, ExactApplication::Text(conversion) if conversion.needs_unit_scope())
        {
            let operand = operands.first().ok_or_else(|| self.invalid())?;
            let scope = self
                .declarations
                .quantity_scope(self.original.occurrence().package())
                .ok_or_else(|| self.missing())?;
            if !scope.belongs_to(self.original.occurrence().package()) {
                return Err(Diagnostic::at(
                    DiagnosticCode::ForeignOwner,
                    self.original.occurrence(),
                )
                .into());
            }
            law.bind_quantity(operand.domain, scope);
        }
        let CheckedTerm::Application {
            operation,
            arguments,
            ..
        } = term
        else {
            return Err(self.invalid());
        };
        if !std::ptr::eq(law.checked(), operation) || operands.len() != arguments.len() {
            return Err(self.invalid());
        }
        let inputs = memory::boxed(
            operands.iter().map(|operand| operand.slot),
            self.retained,
            self.storage,
        )?;
        self.operands.truncate(first);
        memory::reserve(&mut self.builder.laws, 1, self.retained, self.storage)?;
        let law = self.builder.law(Law::Catalog(law))?;
        self.emit(
            Op::Apply(law),
            target,
            inputs,
            Box::new([]),
            Some(InstructionSource::Application(term)),
        )
    }

    fn emit(
        &mut self,
        operation: Op,
        (site, shape, domain): (SiteId, ShapeId, &'a ValueType),
        inputs: Box<[Slot]>,
        children: Box<[Child]>,
        source: Option<InstructionSource<'a>>,
    ) -> Result<(), ProofRefusal<'a>> {
        memory::reserve(&mut self.builder.slots, 1, self.retained, self.storage)?;
        let slot = self.builder.slot_at(shape, site)?;
        let outputs = memory::boxed(std::iter::once((slot, shape)), self.retained, self.storage)?;
        let constructor_tag = match &source {
            Some(InstructionSource::Union(tag, _)) => Some(*tag),
            _ => None,
        };
        let mut instruction = self.builder.instruction_with_constructor(
            InstructionInput {
                operation,
                inputs,
                outputs,
                children,
                site,
                origin: self.original.occurrence(),
            },
            constructor_tag,
        )?;
        match source {
            Some(InstructionSource::Application(CheckedTerm::Application {
                operation,
                arguments,
                ..
            })) => {
                instruction.checked_application = Some(operation);
                instruction.checked_operands = Some(arguments);
            }
            Some(InstructionSource::DecisiveValue(operation)) => {
                instruction.synthesized_control = Some(operation);
            }
            Some(InstructionSource::Union(_, payload)) => {
                instruction.checked_operands = Some(payload);
            }
            Some(InstructionSource::Application(_)) => return Err(self.invalid()),
            None => {}
        }
        if let Some(arm) = self.arms.last_mut() {
            memory::push(
                &mut arm.body,
                instruction,
                &mut arm.body_storage,
                self.storage,
            )?;
        } else {
            memory::push(self.body, instruction, self.retained, self.storage)?;
        }
        Ok(memory::push(
            &mut self.operands,
            Operand { slot, domain },
            &mut self.scratch,
            self.storage,
        )?)
    }

    fn invalid(&self) -> ProofRefusal<'a> {
        Diagnostic::at(DiagnosticCode::InvalidProgram, self.original.occurrence()).into()
    }

    fn missing(&self) -> ProofRefusal<'a> {
        Diagnostic::at(DiagnosticCode::MissingMember, self.original.occurrence()).into()
    }
}

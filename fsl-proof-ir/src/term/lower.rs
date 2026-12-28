// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered lowering of original package terms into the shared Program.

use filament_contract_model::{
    CheckedLiteralValue, CheckedNodeId, CheckedTerm, ExactTypeProjectionBoundedError,
};
use filament_exact::{Bounds, Stop, StorageBudget, StorageLease};
use ix_trace_rs::implements;

use crate::law::{CatalogLaw, Law};
use crate::shape::Declarations;

use super::storage as memory;
use super::{
    Constant, Diagnostic, DiagnosticCode, Instruction, InstructionInput, Occurrence, Op,
    ProgramBuilder, ProofRefusal, ReadSite, ShapeId, SiteId, Slot, Value, ValueType,
};

static BOOLEAN_DOMAIN: ValueType = ValueType::Boolean;
static INTEGER_DOMAIN: ValueType = ValueType::Integer;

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

enum Step<'a> {
    Visit {
        term: &'a CheckedTerm,
        root: bool,
    },
    Apply {
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: (SiteId, ShapeId, &'a ValueType),
        first: usize,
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
        scratch: storage.reserve(0)?,
    };
    compiler.enqueue(Step::Visit {
        term: original.path(),
        root: true,
    })?;
    while let Some(step) = compiler.pending.pop() {
        bounds.poll()?;
        match step {
            Step::Visit { term, root } => compiler.visit(term, root)?,
            Step::Apply {
                term,
                law,
                target,
                first,
            } => compiler.apply(term, law, target, first)?,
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
    scratch: StorageLease,
}

impl<'a, J, S, A, D: Declarations<'a>> Compiler<'a, '_, J, S, A, D> {
    fn enqueue(&mut self, step: Step<'a>) -> Result<(), Stop> {
        memory::push(&mut self.pending, step, &mut self.scratch, self.storage)
    }

    fn visit(&mut self, path: &'a CheckedTerm, root: bool) -> Result<(), ProofRefusal<'a>> {
        let location = self.original.occurrence();
        let package = location.package();
        let mut term = path;
        let mut references = 0;
        while let CheckedTerm::Reference { target } = term {
            self.bounds.poll()?;
            if let Some(operand) = self.parameter(location, target)? {
                if root && operand.domain != self.original.domain() {
                    return Err(self.invalid());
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
            term = package.term(target).ok_or_else(|| self.missing())?;
        }
        match term {
            CheckedTerm::Literal { type_id, .. } => self.literal(path, term, type_id, root),
            CheckedTerm::Application {
                operation,
                arguments,
                result_type,
                ..
            } => {
                for step in &self.pending {
                    self.bounds.poll()?;
                    if matches!(step, Step::Apply { term: active, .. } if std::ptr::eq(*active, term))
                    {
                        return Err(self.missing());
                    }
                }
                let law = CatalogLaw::exact(operation).ok_or_else(|| self.missing())?;
                let signature = law.operation().signature();
                if signature.rest.is_some() || arguments.len() != signature.operands.len() {
                    return Err(self.invalid());
                }
                let target = self.result_site(path, result_type, root)?;
                self.enqueue(Step::Apply {
                    term,
                    law,
                    target,
                    first: self.operands.len(),
                })?;
                for argument in arguments.iter().rev() {
                    self.enqueue(Step::Visit {
                        term: argument,
                        root: false,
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
        for input in self.inputs {
            self.bounds.poll()?;
            let original = input.read.binding().map_or(
                input.read.occurrence().node(), |binding| binding.target(),
            );
            let input_key = location
                .package()
                .structural_key(original);
            if input_key.is_some_and(|input_key| std::ptr::eq(input_key, key)) {
                return Ok(Some(Operand {
                    slot: input.slot,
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
        type_id: &CheckedNodeId,
        root: bool,
    ) -> Result<(), ProofRefusal<'a>> {
        let literal = term
            .literal_read(self.bounds, self.storage)?
            .ok_or_else(|| self.invalid())?;
        let value = match literal.value {
            CheckedLiteralValue::Boolean(value) => Value::Boolean(value),
            CheckedLiteralValue::Integer(value) => Value::Integer(value),
            CheckedLiteralValue::Rational { .. }
            | CheckedLiteralValue::Decimal { .. }
            | CheckedLiteralValue::Float32Bits(_)
            | CheckedLiteralValue::Float64Bits(_)
            | CheckedLiteralValue::Text(_)
            | CheckedLiteralValue::String(_)
            | CheckedLiteralValue::Bytes(_)
            | CheckedLiteralValue::JsonObject(_)
            | CheckedLiteralValue::Uuid(_)
            | CheckedLiteralValue::Timestamp(_)
            | CheckedLiteralValue::Enum(_)
            | CheckedLiteralValue::None
            | CheckedLiteralValue::Reference(_) => return Err(self.missing()),
        };
        let target = self.result_site(path, type_id, root)?;
        if !target.2.admits(&value, self.bounds, self.storage)? {
            return Err(self.invalid());
        }
        memory::reserve(&mut self.builder.constants, 1, self.retained, self.storage)?;
        let constant = self.builder.retain_constant(Constant::Owned(value))?;
        self.emit(Op::Const(constant), target, Box::new([]), None)
    }

    fn result_site(
        &mut self,
        path: &'a CheckedTerm,
        type_id: &CheckedNodeId,
        root: bool,
    ) -> Result<(SiteId, ShapeId, &'a ValueType), ProofRefusal<'a>> {
        let package = self.original.occurrence().package();
        let projected = package
            .project_exact_type_bounded(
                type_id,
                self.declarations.exact_identities(),
                self.bounds,
                self.storage,
            )
            .map_err(|error| match error {
                ExactTypeProjectionBoundedError::Refused(_) => self.missing(),
                ExactTypeProjectionBoundedError::Stopped(stop) => ProofRefusal::Stopped(stop),
            })?;
        if root {
            if projected.value_type() != self.original.domain() {
                return Err(self.invalid());
            }
            return Ok((self.target.0, self.target.1, self.original.domain()));
        }
        let domain = match projected.value_type() {
            domain if domain == self.original.domain() => self.original.domain(),
            ValueType::Boolean => &BOOLEAN_DOMAIN,
            ValueType::Integer => &INTEGER_DOMAIN,
            _ => return Err(self.missing()),
        };
        let read = ReadSite::project(
            self.original.occurrence(),
            self.original.phase(),
            self.original.lane(),
            path,
            domain,
        );
        let shape =
            self.builder
                .project_shape(read, self.declarations, self.bounds, self.storage)?;
        memory::reserve(&mut self.builder.sites, 1, self.retained, self.storage)?;
        let site = self.builder.site(read, shape)?;
        Ok((site, shape, domain))
    }

    fn apply(
        &mut self,
        term: &'a CheckedTerm,
        law: CatalogLaw<'a>,
        target: (SiteId, ShapeId, &'a ValueType),
        first: usize,
    ) -> Result<(), ProofRefusal<'a>> {
        let operands = &self.operands[first..];
        let exact = law.exact_application().ok_or_else(|| self.missing())?;
        if !exact.admits_domains(operands.iter().map(|operand| operand.domain), target.2) {
            return Err(self.invalid());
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
        self.emit(Op::Apply(law), target, inputs, Some(arguments))
    }

    fn emit(
        &mut self,
        operation: Op,
        (site, shape, domain): (SiteId, ShapeId, &'a ValueType),
        inputs: Box<[Slot]>,
        checked_operands: Option<&'a [CheckedTerm]>,
    ) -> Result<(), ProofRefusal<'a>> {
        memory::reserve(&mut self.builder.slots, 1, self.retained, self.storage)?;
        let slot = self.builder.slot_at(shape, site)?;
        let outputs = memory::boxed(std::iter::once((slot, shape)), self.retained, self.storage)?;
        let mut instruction = self.builder.instruction(InstructionInput {
            operation,
            inputs,
            outputs,
            children: Box::new([]),
            site,
            origin: self.original.occurrence(),
        })?;
        instruction.checked_operands = checked_operands;
        memory::push(self.body, instruction, self.retained, self.storage)?;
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

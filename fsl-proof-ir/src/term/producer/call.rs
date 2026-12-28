// SPDX-License-Identifier: AGPL-3.0-or-later
//! Retain a linked invocation and its original result independently of the goal.

use super::*;
use crate::term::{CallId, SiteEntry, TypedSlot};

/// The checked action site of the selected invocation.
#[derive(Clone, Copy, Debug)]
pub struct CallSite<'a> {
    original: Occurrence<'a>,
    operation: CheckedOperation<'a>,
}

impl<'a> CallSite<'a> {
    /// The original selected invocation occurrence.
    pub const fn original(self) -> Occurrence<'a> {
        self.original
    }

    /// The exact checked operation, frame and resolved abstraction.
    pub const fn operation(self) -> CheckedOperation<'a> {
        self.operation
    }

    /// Invocation executes between entry acquisition and result observation.
    pub const fn phase(self) -> Phase {
        Phase::Current
    }

    /// The original execution lane for this linked call.
    pub const fn lane(self) -> u32 {
        0
    }

    /// The authored effect allowlist, preserving omitted and explicit empty.
    pub fn authored_effects(self) -> Option<&'a [Box<str>]> {
        self.operation.binding()?.effects.as_deref()
    }

    /// The operation's original checked frame term.
    pub fn frame(self) -> Option<&'a CheckedTerm> {
        self.original.package().term(self.operation.frame())
    }

    fn same(self, other: Self) -> bool {
        self.original.same(other.original) && self.operation.same(other.operation)
    }
}

/// The original checked result view of a selected linked call.
#[derive(Clone, Copy, Debug)]
pub struct CallResult<'a> {
    call: CallSite<'a>,
    frame: &'a CheckedAbstractionFrame,
    type_subject: &'a CheckedNodeId,
    binding: Option<&'a CheckedNodeId>,
    path: &'a CheckedTerm,
}

impl<'a> CallResult<'a> {
    /// The original selected invocation occurrence.
    pub const fn original(self) -> Occurrence<'a> {
        self.call.original()
    }

    /// The exact action that owns this typed result.
    pub const fn call(self) -> CallSite<'a> {
        self.call
    }

    /// The admitted frame that owns the original result view.
    pub const fn frame(self) -> &'a CheckedAbstractionFrame {
        self.frame
    }

    /// Exact type subject of the operation result, independent of its uses.
    pub const fn type_subject(self) -> &'a CheckedNodeId {
        self.type_subject
    }

    /// The exact result binder used by the selected postcondition, if present.
    pub const fn binding(self) -> Option<&'a CheckedNodeId> {
        self.binding
    }

    /// The original checked result binding path or its admitted type term.
    pub const fn path(self) -> &'a CheckedTerm {
        self.path
    }

    pub(in crate::term) fn same(self, other: Self) -> bool {
        self.call.same(other.call)
            && std::ptr::eq(self.frame, other.frame)
            && std::ptr::eq(self.type_subject, other.type_subject)
            && std::ptr::eq(self.path, other.path)
    }
}

impl<'a, J, S, A> ProgramBuilder<'a, J, S, A> {
    pub(in crate::term) fn check_call(
        &self,
        id: CallId,
        entry: &SiteEntry<'a>,
        input: &InstructionInput<'a>,
    ) -> Result<(), Diagnostic<'a>> {
        self.require(id.arena, id.index, self.calls.len())?;
        let invalid = || self.diagnostic(DiagnosticCode::InvalidProgram);
        let action = entry.call().ok_or_else(invalid)?;
        if !self.calls[id.index as usize].same(action.original())
            || !self
                .operation
                .is_some_and(|operation| operation.same(action.operation()))
            || !matches!(action.frame(), Some(CheckedTerm::Frame { .. }))
            || !input.children.is_empty()
        {
            return Err(invalid());
        }
        let binding = action.operation().binding().ok_or_else(invalid)?;
        match (binding.result_view.as_ref(), input.outputs.as_ref()) {
            (None, []) => Ok(()),
            (Some(view), [(slot, _)]) => {
                let output = slot
                    .site()
                    .and_then(|site| self.sites.get(site.index as usize))
                    .and_then(SiteEntry::value)
                    .and_then(|site| site.read().call_result())
                    .ok_or_else(invalid)?;
                if !output.call().same(action)
                    || !std::ptr::eq(output.frame(), binding)
                    || !std::ptr::eq(output.type_subject(), &view.type_id)
                {
                    return Err(invalid());
                }
                Ok(())
            }
            _ => Err(invalid()),
        }
    }
}

pub(super) fn result<'a>(
    original: Occurrence<'a>,
    operation: CheckedOperation<'a>,
    kind: RuleKind,
) -> Result<Option<CallResult<'a>>, Diagnostic<'a>> {
    let missing = || Diagnostic::at(DiagnosticCode::MissingMember, original);
    let frame = operation.binding().ok_or_else(missing)?;
    let Some(view) = frame.result_view.as_ref() else {
        return Ok(None);
    };
    let (binding, path) = if kind == RuleKind::Postcondition {
        let CheckedTerm::Application { arguments, .. } = &original.original().body else {
            return Err(missing());
        };
        let Some(CheckedTerm::Aggregate { members, .. }) = arguments.first() else {
            return Err(missing());
        };
        // The checked clause binder group is receiver, result, then arguments.
        // The operation result is resolved independently of any use in the goal.
        let path = members.get(1).ok_or_else(missing)?;
        (Some(term_reference(path).ok_or_else(missing)?), path)
    } else {
        (
            None,
            original.package().term(&view.type_id).ok_or_else(missing)?,
        )
    };
    Ok(Some(CallResult {
        call: CallSite {
            original,
            operation,
        },
        frame,
        type_subject: &view.type_id,
        binding,
        path,
    }))
}

#[implements("FSpec-FR-840-AC-5", "FSpec-FR-840-AC-6")]
pub(super) fn record<'a, Job: MemberSource<'a, S, A>, S, A>(
    original: &'a Job,
    builder: &mut ProgramBuilder<'a, Job, S, A>,
    operation: CheckedOperation<'a>,
    result: Option<CallResult<'a>>,
    arguments: &[lower::Input<'a>],
    body: &mut Vec<Instruction<'a>>,
    (bounds, storage, retained): (&ExecutionBounds, &StorageBudget, &mut StorageLease),
) -> Result<Option<lower::Input<'a>>, ProofRefusal<'a>> {
    let origin = builder.original;
    memory::reserve(&mut builder.sites, 1, retained, storage)?;
    let action = CallSite {
        original: origin,
        operation,
    };
    let index = builder.next(builder.sites.len())?;
    let site = SiteId {
        arena: builder.arena,
        index,
    };
    builder.sites.push(SiteEntry::Call(action));
    memory::reserve(&mut builder.calls, 1, retained, storage)?;
    let id = builder.call(origin)?;
    let inputs = memory::boxed(
        arguments.iter().map(|argument| argument.slot),
        retained,
        storage,
    )?;
    let (value, outputs) = if let Some(result) = result {
        let (value, output) =
            record_result(original, builder, result, (bounds, storage, retained))?;
        let outputs = memory::boxed(std::iter::once(output), retained, storage)?;
        (Some(value), outputs)
    } else {
        (None, Box::new([]) as Box<[TypedSlot]>)
    };
    let call = builder.instruction(InstructionInput {
        operation: Op::Call(id),
        inputs,
        outputs,
        children: Box::new([]),
        site,
        origin,
    })?;
    memory::push(body, call, retained, storage)?;
    Ok(value)
}

fn record_result<'a, Job: MemberSource<'a, S, A>, S, A>(
    original: &'a Job,
    builder: &mut ProgramBuilder<'a, Job, S, A>,
    result: CallResult<'a>,
    (bounds, storage, retained): (&ExecutionBounds, &StorageBudget, &mut StorageLease),
) -> Result<(lower::Input<'a>, TypedSlot), ProofRefusal<'a>> {
    let origin = result.original();
    let missing = || Diagnostic::at(DiagnosticCode::MissingMember, origin);
    let invalid = || Diagnostic::at(DiagnosticCode::InvalidProgram, origin);
    let declarations = original.declarations();
    let project = |subject| {
        origin
            .package()
            .project_exact_type_bounded(subject, declarations.exact_identities(), bounds, storage)
            .map_err(|error| match error {
                ExactTypeProjectionBoundedError::Refused(_) => ProofRefusal::Admission(missing()),
                ExactTypeProjectionBoundedError::Stopped(stop) => ProofRefusal::Stopped(stop),
            })
    };
    let projected = project(result.type_subject())?;
    if let Some(binding) = result.binding() {
        if !project(binding)?.value_type().try_eq_bounded(
            projected.value_type(),
            bounds,
            storage,
        )? {
            return Err(invalid().into());
        }
    }
    let domain = original
        .call_result_domain(result)
        .or_else(|| lower::canonical_scalar_domain(projected.value_type()))
        .ok_or_else(missing)?;
    if !domain.try_eq_bounded(projected.value_type(), bounds, storage)? {
        return Err(invalid().into());
    }
    let read = ReadSite::for_call_result(result, domain);
    let shape = builder.project_shape(read, declarations, bounds, storage)?;
    memory::reserve(&mut builder.sites, 1, retained, storage)?;
    let site = builder.site(read, shape)?;
    memory::reserve(&mut builder.slots, 1, retained, storage)?;
    let slot = builder.slot_at(shape, site)?;
    Ok((lower::Input { read, slot }, (slot, shape)))
}

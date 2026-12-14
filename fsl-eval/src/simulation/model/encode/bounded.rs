// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admission-aware storage for the shared borrowed model projection.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::sync::Arc;

use filament_canonical::{CanonicalValue, Encode, Error, Limits, NodeRef, Sink, Writer};
use filament_checked::key::DeclarationKey;
#[cfg(test)]
use filament_exact::Reservation;
use filament_exact::{
    Cancel, Integer, IntegerDecimalBudget, IntegerDecimalBudgetError, NodeKey, ReservationDenied,
    Value, VariantId,
};
use filament_semantic_value::declaration::{CompositeDeclaration, TypeEnvironment};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_foundation::Setting;
use fsl_semantics::model::state::{ModelState, StateField, StateModel, StateObject};
use ix_trace_rs::implements;

use super::super::{ModelKeyBudget, ModelKeyError, ModelKeyPurpose, ModelKeyResultBudget};
use super::projection::{self, ArrayOrder, Scalar, StructuralSink, ValueSink};
use super::Typing;
use fsl_foundation::diagnostic::EncodingRefusal;

mod prepared;
pub use prepared::ModelKeyEncoder;
use prepared::{FragmentKey, Fragments};

#[derive(Clone, Copy)]
enum OutputPurpose {
    Temporary,
    Final,
}

struct Scope<'a> {
    admission: Option<Admission<'a>>,
    identity: IdentityLimits,
    refused: RefCell<Option<ModelKeyError>>,
}

struct Admission<'a> {
    budget: RefCell<AdmittedBudget<'a>>,
    cancel: &'a Cancel,
}

enum AdmittedBudget<'a> {
    Existing(&'a mut dyn ModelKeyBudget),
    Run(&'a mut dyn super::RunValueBudget),
    Emitted(&'a mut dyn ModelKeyResultBudget),
}

impl filament_exact::Reservation for AdmittedBudget<'_> {
    #[implements("FR-120-AC-42")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        match self {
            Self::Existing(budget) => budget.reserve(bytes),
            Self::Run(budget) => budget.reserve(bytes),
            Self::Emitted(budget) => budget.reserve(bytes),
        }
    }
}
impl IntegerDecimalBudget for AdmittedBudget<'_> {
    #[implements("FR-120-AC-42")]
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        match self {
            Self::Existing(budget) => budget.work(units),
            Self::Run(budget) => budget.work(units),
            Self::Emitted(budget) => budget.work(units),
        }
    }
}
impl ModelKeyBudget for AdmittedBudget<'_> {
    #[implements("FR-226-AC-13")]
    fn preserve_key_failure(&mut self, original: ModelKeyError) -> ModelKeyError {
        match self {
            Self::Existing(budget) => budget.preserve_key_failure(original),
            Self::Run(budget) => budget.preserve_key_failure(original),
            Self::Emitted(budget) => budget.preserve_key_failure(original),
        }
    }

    #[implements("FR-226-AC-13")]
    fn permit_key_allocation(&mut self, requested: usize) -> Result<(), ReservationDenied> {
        match self {
            Self::Existing(budget) => budget.permit_key_allocation(requested),
            Self::Run(budget) => budget.permit_key_allocation(requested),
            Self::Emitted(budget) => budget.permit_key_allocation(requested),
        }
    }

    #[implements("FR-226-AC-13")]
    fn initialize_key_storage(
        &mut self,
        initialized_bytes: usize,
    ) -> Result<(), ReservationDenied> {
        match self {
            Self::Existing(budget) => budget.initialize_key_storage(initialized_bytes),
            Self::Run(budget) => budget.initialize_key_storage(initialized_bytes),
            Self::Emitted(budget) => budget.initialize_key_storage(initialized_bytes),
        }
    }

    #[implements("FR-120-AC-42")]
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        match self {
            Self::Existing(budget) => budget.integer(value),
            Self::Run(budget) => budget.integer(value),
            Self::Emitted(budget) => budget.integer(value),
        }
    }
}

impl<'a> Scope<'a> {
    fn admitted(identity: IdentityLimits, budget: AdmittedBudget<'a>, cancel: &'a Cancel) -> Self {
        Self {
            admission: Some(Admission {
                budget: RefCell::new(budget),
                cancel,
            }),
            identity,
            refused: RefCell::new(None),
        }
    }

    fn poll(&self) -> Result<(), ModelKeyError> {
        let Some(admission) = &self.admission else {
            return Ok(());
        };
        admission.cancel.poll();
        match admission.cancel.tripped() {
            Some(cause) => Err(ModelKeyError::Cancelled(cause)),
            None => Ok(()),
        }
    }

    fn work(&self, units: u64) -> Result<(), ModelKeyError> {
        let Some(admission) = &self.admission else {
            return Ok(());
        };
        self.poll()?;
        admission
            .budget
            .borrow_mut()
            .work(units)
            .map_err(|_| ModelKeyError::Denied)?;
        self.poll()
    }

    #[implements("FR-226-AC-13")]
    fn reserve<T>(&self, values: &mut Vec<T>, extra: usize) -> Result<(), ModelKeyError> {
        let needed = values
            .len()
            .checked_add(extra)
            .ok_or(ModelKeyError::SizeOverflow)?;
        let initialized = extra
            .checked_mul(size_of::<T>())
            .ok_or(ModelKeyError::SizeOverflow)?;
        self.initialize(initialized)?;
        if needed > values.capacity() {
            let target = values
                .capacity()
                .checked_mul(2)
                .map_or(needed, |doubled| needed.max(doubled));
            let bytes = target
                .checked_mul(size_of::<T>())
                .ok_or(ModelKeyError::SizeOverflow)?;
            self.admit(bytes)?;
            values
                .try_reserve_exact(target - values.len())
                .map_err(|_| EncodingRefusal::Allocation { requested: bytes })?;
        }
        Ok(())
    }

    #[implements("FR-226-AC-13")]
    fn admit(&self, bytes: usize) -> Result<(), ModelKeyError> {
        let Some(admission) = &self.admission else {
            return Ok(());
        };
        self.poll()?;
        admission
            .budget
            .borrow_mut()
            .permit_key_allocation(bytes)
            .map_err(|_| ModelKeyError::Denied)?;
        self.poll()
    }

    fn admit_integer(&self, value: &Integer) -> Result<(), ModelKeyError> {
        let Some(admission) = &self.admission else {
            return Ok(());
        };
        admission
            .budget
            .borrow_mut()
            .integer(value)
            .map_err(|_| ModelKeyError::Denied)
    }

    #[implements("FR-226-AC-13")]
    fn initialize(&self, bytes: usize) -> Result<(), ModelKeyError> {
        if bytes == 0 {
            return Ok(());
        }
        // The default ordinary hook is deliberately free of extra polls.
        // A real diagnostic owner checks its own grant/cancellation here and
        // retains the first original cause before returning this marker.
        let Some(admission) = &self.admission else {
            return Ok(());
        };
        admission
            .budget
            .borrow_mut()
            .initialize_key_storage(bytes)
            .map_err(|_| ModelKeyError::Denied)
    }

    fn bytes(&self, size: usize) -> Result<(), ModelKeyError> {
        if size as u128 > u128::from(self.identity.input_bytes) {
            return Err(
                EncodingRefusal::Limit(fsl_foundation::diagnostic::LimitExceeded::new(
                    Setting::IdentityInputBytes,
                    self.identity.input_bytes,
                    size as u128,
                ))
                .into(),
            );
        }
        Ok(())
    }

    #[implements("FR-120-AC-42")]
    #[implements("FR-226-AC-13")]
    fn append(&self, output: &mut Vec<u8>, bytes: &[u8]) -> Result<(), ModelKeyError> {
        self.append_using(output, bytes, OutputPurpose::Temporary)
    }

    #[implements("FR-120-AC-42")]
    fn append_using(
        &self,
        output: &mut Vec<u8>,
        bytes: &[u8],
        purpose: OutputPurpose,
    ) -> Result<(), ModelKeyError> {
        self.bytes(
            output
                .len()
                .checked_add(bytes.len())
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        self.work(bytes.len() as u64)?;
        if matches!(purpose, OutputPurpose::Final) && !bytes.is_empty() {
            if let Some(admission) = &self.admission {
                let mut budget = admission.budget.borrow_mut();
                if let AdmittedBudget::Emitted(budget) = &mut *budget {
                    budget
                        .emitted_key_bytes(bytes.len())
                        .map_err(|_| ModelKeyError::Denied)?;
                }
            }
        }
        self.reserve(output, bytes.len())?;
        output.extend_from_slice(bytes);
        Ok(())
    }

    #[implements("FR-120-AC-42")]
    #[implements("FR-226-AC-13")]
    fn canonical(
        &self,
        encode: impl FnOnce(&mut Writer<'_, Output<'_, '_>>) -> Result<(), Error>,
    ) -> Result<Vec<u8>, ModelKeyError> {
        self.canonical_using(OutputPurpose::Temporary, false, encode)
    }

    #[implements("FR-120-AC-42", "FR-226-AC-13")]
    fn canonical_using(
        &self,
        purpose: OutputPurpose,
        ordered: bool,
        encode: impl FnOnce(&mut Writer<'_, Output<'_, '_>>) -> Result<(), Error>,
    ) -> Result<Vec<u8>, ModelKeyError> {
        let mut output = Output {
            scope: self,
            bytes: Vec::new(),
            purpose,
        };
        let mut reservation = Provision(self);
        let mut writer = if ordered {
            Writer::in_order_with_reservation(
                &mut output,
                Limits::new(self.identity.input_bytes),
                &mut reservation,
            )
        } else {
            Writer::with_reservation(
                &mut output,
                Limits::new(self.identity.input_bytes),
                &mut reservation,
            )
        };
        let result = encode(&mut writer).and_then(|()| writer.finish().map(|_| ()));
        self.encoding_result(result, ordered)?;
        Ok(output.bytes)
    }

    #[implements("FR-120-AC-42")]
    fn encoding_result<T>(
        &self,
        result: Result<T, Error>,
        ordered: bool,
    ) -> Result<T, ModelKeyError> {
        let native_allocation =
            self.refused.borrow().is_none() && matches!(&result, Err(Error::Allocation { .. }));
        let result = result.map_err(|error| {
            let original = match error {
                Error::Limit(_) | Error::Allocation { .. } => {
                    ModelKeyError::Encoding(EncodingRefusal::of(&error, self.identity))
                }
                Error::ReservationDenied { .. } => ModelKeyError::Denied,
                _ => ModelKeyError::Unsupported("canonical value"),
            };
            self.preserve_key_failure(original)
        });
        if ordered {
            // The diagnostic envelope keeps its original first failed operation.
            if let Some(error) = self.refused.borrow_mut().take() {
                return Err(error);
            }
        }
        // Admission and physical failures retain precedence over later polling.
        // Ordinary semantic refusals retain their post-action cancellation order.
        if !self.has_admission_or_allocation_refusal() && !native_allocation {
            self.poll()?;
        }
        if let Some(error) = self.refused.borrow_mut().take() {
            return Err(error);
        }
        result
    }

    fn canonical_preordered_using(
        &self,
        purpose: OutputPurpose,
        encode: impl FnOnce(&mut Writer<'_, Output<'_, '_>>) -> Result<(), Error>,
    ) -> Result<Vec<u8>, ModelKeyError> {
        let mut output = Output { scope: self, bytes: Vec::new(), purpose };
        let mut reservation = Provision(self);
        let mut writer = Writer::in_order_with_reservation(
            &mut output,
            Limits::new(self.identity.input_bytes),
            &mut reservation,
        );
        let result = encode(&mut writer).and_then(|()| writer.finish().map(|_| ()));
        // Ordering is a native writer choice; these remain ordinary key
        // failures, with their original post-action cancellation precedence.
        self.encoding_result(result, false)?;
        Ok(output.bytes)
    }

    fn decimal(
        &self,
        value: &Integer,
        max_bytes: usize,
        offset: usize,
    ) -> Result<String, ModelKeyError> {
        self.poll()?;
        self.admit_integer(value)?;
        let mut budget = DecimalProvision(self);
        let text = value
            .try_to_decimal_string_with_budget(max_bytes, &mut budget)
            .map_err(|error| match error {
                IntegerDecimalBudgetError::Denied => self
                    .refused
                    .borrow_mut()
                    .take()
                    .unwrap_or(ModelKeyError::Denied),
                IntegerDecimalBudgetError::Decimal(
                    filament_exact::IntegerDecimalError::ByteLimit { required, .. },
                ) => {
                    let actual = required as u128 + offset as u128;
                    if actual > u128::from(self.identity.input_bytes) {
                        ModelKeyError::Encoding(EncodingRefusal::Limit(
                            fsl_foundation::diagnostic::LimitExceeded::new(
                                Setting::IdentityInputBytes,
                                self.identity.input_bytes,
                                actual,
                            ),
                        ))
                    } else {
                        ModelKeyError::SizeOverflow
                    }
                }
                IntegerDecimalBudgetError::Decimal(
                    filament_exact::IntegerDecimalError::Allocation { requested },
                ) => ModelKeyError::Encoding(EncodingRefusal::Allocation { requested }),
                IntegerDecimalBudgetError::Decimal(
                    filament_exact::IntegerDecimalError::OutputSizeOverflow,
                ) => ModelKeyError::SizeOverflow,
            })?;
        Ok(text)
    }

    fn string_length(&self, source: &str) -> Result<usize, ModelKeyError> {
        struct Count<'s, 'a> {
            scope: &'s Scope<'a>,
            bytes: usize,
        }
        impl Sink for Count<'_, '_> {
            fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
                self.scope
                    .work(1)
                    .map_err(|error| self.scope.refuse(error))?;
                self.bytes = self
                    .bytes
                    .checked_add(bytes.len())
                    .ok_or_else(|| self.scope.refuse(ModelKeyError::SizeOverflow))?;
                Ok(())
            }
        }
        self.work(source.len() as u64)?;
        let mut count = Count {
            scope: self,
            bytes: 0,
        };
        let mut reservation = Provision(self);
        let mut writer = Writer::with_reservation(
            &mut count,
            Limits::new(self.identity.input_bytes),
            &mut reservation,
        );
        let result = writer
            .string(source)
            .and_then(|()| writer.finish().map(|_| ()));
        self.poll()?;
        if let Some(error) = self.refused.borrow_mut().take() {
            return Err(error);
        }
        result.map_err(|error| match error {
            Error::Limit(_) | Error::Allocation { .. } => {
                ModelKeyError::Encoding(EncodingRefusal::of(&error, self.identity))
            }
            _ => ModelKeyError::Unsupported("canonical string measurement"),
        })?;
        Ok(count.bytes)
    }

    #[implements("FR-120-AC-42")]
    fn text_equal(&self, left: &str, right: &str) -> Result<bool, ModelKeyError> {
        if self.admission.is_none() {
            return Ok(left == right);
        }
        self.work(1)?;
        if left.len() != right.len() {
            return Ok(false);
        }
        let (mut left, mut right) = (left.bytes(), right.bytes());
        loop {
            self.work(1)?;
            match (left.next(), right.next()) {
                (Some(left), Some(right)) if left == right => {}
                (None, None) => return Ok(true),
                _ => return Ok(false),
            }
        }
    }

    #[implements("FR-226-AC-13")]
    fn node_equal(&self, left: &NodeKey, right: &NodeKey) -> Result<bool, ModelKeyError> {
        use filament_exact::{NodeKeyView, PathSegmentView};
        let head = |left: NodeKeyView<'_>, right: NodeKeyView<'_>| -> Result<bool, ModelKeyError> {
            self.work(1)?;
            Ok(left.ordinal() == right.ordinal()
                && self.text_equal(left.package(), right.package())?)
        };
        let (left, right) = (left.view(), right.view());
        if !head(left, right)? {
            return Ok(false);
        }
        let mut stack = Vec::new();
        self.reserve(&mut stack, 1)?;
        stack.push((left.path(), right.path()));
        while let Some((left, right)) = stack.last_mut() {
            self.work(1)?;
            match (left.next(), right.next()) {
                (Some(PathSegmentView::Text(left)), Some(PathSegmentView::Text(right))) => {
                    if !self.text_equal(left, right)? {
                        return Ok(false);
                    }
                }
                (Some(PathSegmentView::Node(left)), Some(PathSegmentView::Node(right))) => {
                    if !head(left, right)? {
                        return Ok(false);
                    }
                    self.reserve(&mut stack, 1)?;
                    stack.push((left.path(), right.path()));
                }
                (None, None) => {
                    stack.pop();
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    fn declaration_equal(
        &self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, ModelKeyError> {
        Ok(self.text_equal(&left.package, &right.package)?
            && self.text_equal(&left.node, &right.node)?)
    }

    #[implements("FR-120-AC-42")]
    fn has_admission_or_allocation_refusal(&self) -> bool {
        matches!(
            self.refused.borrow().as_ref(),
            Some(
                ModelKeyError::Denied
                    | ModelKeyError::Cancelled(_)
                    | ModelKeyError::Encoding(EncodingRefusal::Allocation { .. })
            )
        )
    }

    #[implements("FR-226-AC-13")]
    fn preserve_key_failure(&self, error: ModelKeyError) -> ModelKeyError {
        match &self.admission {
            Some(admission) => admission.budget.borrow_mut().preserve_key_failure(error),
            None => error,
        }
    }

    #[implements("FR-226-AC-13")]
    fn refuse(&self, error: ModelKeyError) -> Error {
        let error = self.preserve_key_failure(error);
        self.refused.borrow_mut().get_or_insert(error);
        Error::ReservationDenied { requested: 0 }
    }
}

struct Provision<'s, 'a>(&'s Scope<'a>);
impl filament_canonical::Reservation for Provision<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.0.admit(bytes).map_err(|error| {
            self.0.refuse(error);
            filament_canonical::ReservationDenied
        })
    }
}
struct DecimalProvision<'s, 'a>(&'s Scope<'a>);
impl filament_exact::Reservation for DecimalProvision<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0.admit(bytes).map_err(|error| {
            self.0.refuse(error);
            ReservationDenied
        })
    }
}
impl IntegerDecimalBudget for DecimalProvision<'_, '_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.0.work(units).map_err(|error| {
            self.0.refuse(error);
            ReservationDenied
        })
    }
}
struct Output<'s, 'a> {
    scope: &'s Scope<'a>,
    bytes: Vec<u8>,
    purpose: OutputPurpose,
}
impl Sink for Output<'_, '_> {
    #[implements("FR-120-AC-42")]
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.scope
            .append_using(&mut self.bytes, bytes, self.purpose)
            .map_err(|error| self.scope.refuse(error))
    }
}

enum Emit {
    Node(usize),
    Name(&'static str),
    EndObject(u64),
    EndArray,
}

#[implements("FR-226-AC-13")]
#[implements("FR-120-AC-42")]
fn write_arena<S: Sink + ?Sized>(
    scope: &Scope<'_>,
    nodes: &[ArenaNode],
    root: usize,
    writer: &mut Writer<'_, S>,
) -> Result<(), Error> {
    write_arena_using(scope, nodes, root, writer, false)
}

#[implements("FR-226-AC-13")]
#[implements("FR-120-AC-42")]
fn write_arena_using<S: Sink + ?Sized>(
    scope: &Scope<'_>,
    nodes: &[ArenaNode],
    root: usize,
    writer: &mut Writer<'_, S>,
    ordered: bool,
) -> Result<(), Error> {
    let mut pending = Vec::new();
    scope
        .reserve(&mut pending, 1)
        .map_err(|error| scope.refuse(error))?;
    pending.push(Emit::Node(root));
    while !pending.is_empty() {
        scope.work(1).map_err(|error| scope.refuse(error))?;
        let Some(event) = pending.pop() else { break };
        match event {
            Emit::Name(name) => {
                if ordered {
                    scope
                        .work(
                            u64::try_from(name.len())
                                .map_err(|_| scope.refuse(ModelKeyError::SizeOverflow))?,
                        )
                        .map_err(|error| scope.refuse(error))?;
                }
                writer.name(name)?;
            }
            Emit::EndArray => writer.end_array()?,
            Emit::EndObject(work) => {
                scope.work(work).map_err(|error| scope.refuse(error))?;
                writer.end_object()?;
                scope.poll().map_err(|error| scope.refuse(error))?;
            }
            Emit::Node(index) => {
                let node = nodes
                    .get(index)
                    .ok_or_else(|| scope.refuse(ModelKeyError::Unsupported("arena node")))?;
                match node {
                    ArenaNode::Null => writer.null()?,
                    ArenaNode::Boolean(value) => writer.bool(*value)?,
                    ArenaNode::Text(text) => {
                        scope
                            .work(text.len() as u64)
                            .map_err(|error| scope.refuse(error))?;
                        writer.string(text)?;
                        scope.poll().map_err(|error| scope.refuse(error))?;
                    }
                    ArenaNode::Prepared(value) => {
                        writer.canonical_value(value)?;
                        scope.poll().map_err(|error| scope.refuse(error))?;
                    }
                    ArenaNode::Ordinal { value, digits } => {
                        scope
                            .work(*digits as u64)
                            .map_err(|error| scope.refuse(error))?;
                        writer.integer(i128::from(*value))?;
                    }
                    ArenaNode::Object(members) => {
                        writer.begin_object()?;
                        let extra = members
                            .len()
                            .checked_mul(2)
                            .and_then(|count| count.checked_add(1))
                            .ok_or_else(|| scope.refuse(ModelKeyError::SizeOverflow))?;
                        scope
                            .reserve(&mut pending, extra)
                            .map_err(|error| scope.refuse(error))?;
                        if ordered {
                            let mut ordered_members: Vec<&ArenaMember> = Vec::new();
                            scope
                                .reserve(&mut ordered_members, members.len())
                                .map_err(|error| scope.refuse(error))?;
                            for member in members {
                                scope.work(1).map_err(|error| scope.refuse(error))?;
                                ordered_members.push(member);
                            }
                            // Only original static projection member names are
                            // ordered here. UTF-16 iteration is allocation free.
                            // Every comparison and move is admitted first.
                            for at in 1..ordered_members.len() {
                                let mut next = at;
                                while next > 0 {
                                    let left = ordered_members[next - 1].name.ok_or_else(|| {
                                        scope.refuse(ModelKeyError::Unsupported("object member"))
                                    })?;
                                    let right = ordered_members[next].name.ok_or_else(|| {
                                        scope.refuse(ModelKeyError::Unsupported("object member"))
                                    })?;
                                    let comparison = left
                                        .len()
                                        .checked_add(right.len())
                                        .and_then(|n| n.checked_add(2))
                                        .ok_or_else(|| scope.refuse(ModelKeyError::SizeOverflow))?;
                                    scope
                                        .work(u64::try_from(comparison).map_err(|_| {
                                            scope.refuse(ModelKeyError::SizeOverflow)
                                        })?)
                                        .map_err(|error| scope.refuse(error))?;
                                    if !left.encode_utf16().cmp(right.encode_utf16()).is_gt() {
                                        break;
                                    }
                                    scope.work(1).map_err(|error| scope.refuse(error))?;
                                    ordered_members.swap(next - 1, next);
                                    next -= 1;
                                }
                            }
                            // The native in-order writer compares adjacent
                            // names once more. Admit those exact actual pairs
                            // before any of this object's member events run.
                            for pair in ordered_members.windows(2) {
                                let left = pair[0].name.ok_or_else(|| {
                                    scope.refuse(ModelKeyError::Unsupported("object member"))
                                })?;
                                let right = pair[1].name.ok_or_else(|| {
                                    scope.refuse(ModelKeyError::Unsupported("object member"))
                                })?;
                                let comparison = left
                                    .len()
                                    .checked_add(right.len())
                                    .and_then(|n| n.checked_add(2))
                                    .ok_or_else(|| scope.refuse(ModelKeyError::SizeOverflow))?;
                                scope
                                    .work(
                                        u64::try_from(comparison).map_err(|_| {
                                            scope.refuse(ModelKeyError::SizeOverflow)
                                        })?,
                                    )
                                    .map_err(|error| scope.refuse(error))?;
                            }
                            pending.push(Emit::EndObject(0));
                            for member in ordered_members.into_iter().rev() {
                                pending.push(Emit::Node(member.node));
                                pending.push(Emit::Name(member.name.ok_or_else(|| {
                                    scope.refuse(ModelKeyError::Unsupported("object member"))
                                })?));
                            }
                        } else {
                            // These closed schema records have at most eight ASCII
                            // names. The pinned Rust writer's small-slice insertion
                            // sort plus duplicate scan performs fewer than n*n name
                            // comparisons; each visits both names and their closing quotes.
                            let mut longest = 0;
                            for member in members {
                                scope.work(1).map_err(|error| scope.refuse(error))?;
                                longest = longest.max(member.name.unwrap_or_default().len());
                            }
                            let work = members
                                .len()
                                .checked_mul(members.len())
                                .and_then(|count| {
                                    longest
                                        .checked_add(1)
                                        .and_then(|width| count.checked_mul(width))
                                })
                                .and_then(|count| count.checked_mul(2))
                                .and_then(|count| u64::try_from(count).ok())
                                .ok_or_else(|| scope.refuse(ModelKeyError::SizeOverflow))?;
                            pending.push(Emit::EndObject(work));
                            for member in members.iter().rev() {
                                scope.work(1).map_err(|error| scope.refuse(error))?;
                                pending.push(Emit::Node(member.node));
                                pending.push(Emit::Name(member.name.ok_or_else(|| {
                                    scope.refuse(ModelKeyError::Unsupported("object member"))
                                })?));
                            }
                        }
                    }
                    ArenaNode::Array(members) => {
                        writer.begin_array()?;
                        let extra = members
                            .len()
                            .checked_add(1)
                            .ok_or_else(|| scope.refuse(ModelKeyError::SizeOverflow))?;
                        scope
                            .reserve(&mut pending, extra)
                            .map_err(|error| scope.refuse(error))?;
                        pending.push(Emit::EndArray);
                        for member in members.iter().rev() {
                            scope.work(1).map_err(|error| scope.refuse(error))?;
                            pending.push(Emit::Node(member.node));
                        }
                    }
                }
            }
        }
    }
    Ok(())
}

enum ArenaNode {
    Null,
    Boolean(bool),
    Text(String),
    Prepared(Arc<CanonicalValue>),
    Ordinal { value: u64, digits: usize },
    Object(Vec<ArenaMember>),
    Array(Vec<ArenaMember>),
}
struct ArenaMember {
    name: Option<&'static str>,
    node: usize,
    order_bytes: Option<OrderBytes>,
}
enum OrderBytes {
    Owned(Vec<u8>),
    Prepared(Arc<CanonicalValue>),
}
impl std::ops::Deref for OrderBytes {
    type Target = [u8];
    fn deref(&self) -> &Self::Target {
        match self {
            Self::Owned(bytes) => bytes,
            Self::Prepared(value) => value.as_bytes(),
        }
    }
}
struct Frame {
    members: Vec<ArenaMember>,
    object: bool,
    order: ArrayOrder,
    name: Option<&'static str>,
}
struct Bounded<'s, 'a> {
    scope: &'s Scope<'a>,
    fragments: Option<&'s RefCell<Fragments>>,
    stack: Vec<Frame>,
    nodes: Vec<ArenaNode>,
    root: Option<usize>,
    produced: usize,
}
impl<'s, 'a> Bounded<'s, 'a> {
    fn new(scope: &'s Scope<'a>) -> Self {
        Self {
            scope,
            fragments: None,
            stack: Vec::new(),
            nodes: Vec::new(),
            root: None,
            produced: 0,
        }
    }
    #[implements("FR-120-AC-42")]
    fn with_fragments(scope: &'s Scope<'a>, fragments: &'s RefCell<Fragments>) -> Self {
        Self {
            fragments: Some(fragments),
            ..Self::new(scope)
        }
    }
    fn encode_node(&self, node: usize) -> Result<Vec<u8>, ModelKeyError> {
        self.scope
            .canonical(|writer| write_arena(self.scope, &self.nodes, node, writer))
    }
    #[implements("FR-120-AC-42")]
    fn order_bytes(&self, node: usize) -> Result<OrderBytes, ModelKeyError> {
        if let Some(ArenaNode::Prepared(value)) = self.nodes.get(node) {
            // Its opaque native owner already certifies the exact canonical
            // bytes used by ordering. Borrow that immutable projection;
            // comparisons below still charge every examined byte.
            self.scope.work(1)?;
            return Ok(OrderBytes::Prepared(Arc::clone(value)));
        }
        self.encode_node(node).map(OrderBytes::Owned)
    }
    #[implements("FR-120-AC-42")]
    fn finish_bytes(&self) -> Result<Vec<u8>, ModelKeyError> {
        self.finish_bytes_using(OutputPurpose::Temporary)
    }
    #[implements("FR-120-AC-42")]
    fn finish_bytes_using(&self, purpose: OutputPurpose) -> Result<Vec<u8>, ModelKeyError> {
        let root = self
            .root
            .ok_or(ModelKeyError::Unsupported("identity root"))?;
        self.scope.canonical_using(purpose, false, |writer| {
            write_arena(self.scope, &self.nodes, root, writer)
        })
    }
    fn finish_preordered_bytes_using(&self, purpose: OutputPurpose) -> Result<Vec<u8>, ModelKeyError> {
        let root = self.root.ok_or(ModelKeyError::Unsupported("identity root"))?;
        self.scope.canonical_preordered_using(purpose, |writer| {
            write_arena_using(self.scope, &self.nodes, root, writer, true)
        })
    }
    #[implements("FR-226-AC-13")]
    fn store(&mut self, node: ArenaNode) -> Result<(), ModelKeyError> {
        self.scope.reserve(&mut self.nodes, 1)?;
        let identity = self.nodes.len();
        self.nodes.push(node);
        self.push(identity)
    }
    #[implements("FR-226-AC-13")]
    #[implements("FR-120-AC-42")]
    fn push(&mut self, node: usize) -> Result<(), ModelKeyError> {
        let order_bytes = match self.stack.last().map(|frame| frame.order) {
            Some(ArrayOrder::CanonicalBytes) => Some(self.order_bytes(node)?),
            Some(ArrayOrder::MapKeys) => {
                let Some(ArenaNode::Object(members)) = self.nodes.get(node) else {
                    return Err(ModelKeyError::Unsupported("map entry shape"));
                };
                let mut key = None;
                for member in members {
                    self.scope.work(1)?;
                    if member.name == Some("key") {
                        key = Some(member.node);
                        break;
                    }
                }
                Some(self.order_bytes(key.ok_or(ModelKeyError::Unsupported("map entry key"))?)?)
            }
            _ => None,
        };
        if let Some(frame) = self.stack.last_mut() {
            self.scope.reserve(&mut frame.members, 1)?;
            frame.members.push(ArenaMember {
                name: frame.name.take(),
                node,
                order_bytes,
            });
        } else {
            self.root = Some(node)
        }
        Ok(())
    }
    fn charge(&mut self, bytes: usize) -> Result<(), ModelKeyError> {
        let next = self
            .produced
            .checked_add(bytes)
            .ok_or(ModelKeyError::SizeOverflow)?;
        self.scope.bytes(next)?;
        self.produced = next;
        Ok(())
    }
    fn separator(&mut self) -> Result<(), ModelKeyError> {
        if self
            .stack
            .last()
            .is_some_and(|frame| !frame.object && !frame.members.is_empty())
        {
            self.charge(1)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn begin(&mut self, object: bool, order: ArrayOrder) -> Result<(), ModelKeyError> {
        self.separator()?;
        self.charge(2)?;
        self.scope.work(1)?;
        self.scope.reserve(&mut self.stack, 1)?;
        self.stack.push(Frame {
            members: Vec::new(),
            object,
            order,
            name: None,
        });
        Ok(())
    }
    fn end(&mut self) -> Result<(), ModelKeyError> {
        let mut frame = self
            .stack
            .pop()
            .ok_or(ModelKeyError::Unsupported("container protocol"))?;
        // Only FR-181 semantic array ordering is owned here. Every JSON
        // container and member ordering is emitted by the shared writer.
        if !frame.object && !matches!(frame.order, ArrayOrder::Retained) {
            for at in 1..frame.members.len() {
                let mut next = at;
                while next > 0 {
                    let left = frame.members[next - 1]
                        .order_bytes
                        .as_deref()
                        .ok_or(ModelKeyError::Unsupported("array order key"))?;
                    let right = frame.members[next]
                        .order_bytes
                        .as_deref()
                        .ok_or(ModelKeyError::Unsupported("array order key"))?;
                    self.scope.work((left.len().min(right.len()) + 1) as u64)?;
                    if !left.cmp(right).is_gt() {
                        break;
                    }
                    self.scope.work(1)?;
                    frame.members.swap(next - 1, next);
                    next -= 1;
                }
            }
        }
        self.store(if frame.object {
            ArenaNode::Object(frame.members)
        } else {
            ArenaNode::Array(frame.members)
        })
    }
    fn available(&self) -> Result<(usize, usize), ModelKeyError> {
        let separator = usize::from(
            self.stack
                .last()
                .is_some_and(|frame| !frame.object && !frame.members.is_empty()),
        );
        let offset = self
            .produced
            .checked_add(separator)
            .ok_or(ModelKeyError::SizeOverflow)?;
        self.scope.bytes(offset)?;
        Ok((
            usize::try_from(self.scope.identity.input_bytes)
                .unwrap_or(usize::MAX)
                .saturating_sub(offset),
            offset,
        ))
    }
    fn integer(&mut self, value: &Integer) -> Result<(), ModelKeyError> {
        let (available, offset) = self.available()?;
        if available < 2 {
            self.scope
                .bytes(offset.checked_add(2).ok_or(ModelKeyError::SizeOverflow)?)?;
        }
        let text = self
            .scope
            .decimal(value, available.saturating_sub(2), offset + 2)?;
        self.text(&text)
    }

    fn formatted(&mut self, source: impl std::fmt::Display) -> Result<(), ModelKeyError> {
        use std::fmt::Write;
        struct Count<'s, 'a> {
            scope: &'s Scope<'a>,
            bytes: usize,
            error: Option<ModelKeyError>,
        }
        impl std::fmt::Write for Count<'_, '_> {
            fn write_str(&mut self, text: &str) -> std::fmt::Result {
                self.scope.work(text.len() as u64).map_err(|error| {
                    self.error = Some(error);
                    std::fmt::Error
                })?;
                self.bytes = self.bytes.checked_add(text.len()).ok_or_else(|| {
                    self.error = Some(ModelKeyError::SizeOverflow);
                    std::fmt::Error
                })?;
                Ok(())
            }
        }
        let mut count = Count {
            scope: self.scope,
            bytes: 0,
            error: None,
        };
        if write!(count, "{source}").is_err() {
            return Err(count
                .error
                .unwrap_or(ModelKeyError::Unsupported("scalar measurement")));
        }
        let (_, offset) = self.available()?;
        self.scope.bytes(
            offset
                .checked_add(count.bytes)
                .and_then(|bytes| bytes.checked_add(2))
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        struct Text<'s, 'a> {
            scope: &'s Scope<'a>,
            bytes: Vec<u8>,
            error: Option<ModelKeyError>,
        }
        impl std::fmt::Write for Text<'_, '_> {
            fn write_str(&mut self, text: &str) -> std::fmt::Result {
                self.scope
                    .append(&mut self.bytes, text.as_bytes())
                    .map_err(|error| {
                        self.error = Some(error);
                        std::fmt::Error
                    })
            }
        }
        let mut text = Text {
            scope: self.scope,
            bytes: Vec::new(),
            error: None,
        };
        if write!(text, "{source}").is_err() {
            return Err(text
                .error
                .unwrap_or(ModelKeyError::Unsupported("scalar formatting")));
        }
        let text = std::str::from_utf8(&text.bytes)
            .map_err(|_| ModelKeyError::Unsupported("scalar UTF-8"))?;
        self.text(text)
    }
}

impl StructuralSink for Bounded<'_, '_> {
    type Error = ModelKeyError;
    fn begin_object(&mut self) -> Result<(), Self::Error> {
        self.begin(true, ArrayOrder::Retained)
    }
    fn name(&mut self, name: &'static str) -> Result<(), Self::Error> {
        self.scope.work(1)?;
        let comma = usize::from(
            self.stack
                .last()
                .is_some_and(|frame| !frame.members.is_empty()),
        );
        self.charge(name.len() + 3 + comma)?;
        self.stack
            .last_mut()
            .ok_or(ModelKeyError::Unsupported("member protocol"))?
            .name = Some(name);
        Ok(())
    }
    fn end_object(&mut self) -> Result<(), Self::Error> {
        self.end()
    }
    fn text(&mut self, source: &str) -> Result<(), Self::Error> {
        let length = self.scope.string_length(source)?;
        self.separator()?;
        self.charge(length)?;
        self.scope.work(source.len() as u64)?;
        let mut text = String::new();
        self.scope.initialize(source.len())?;
        if !source.is_empty() {
            self.scope.admit(source.len())?;
            text.try_reserve_exact(source.len())
                .map_err(|_| EncodingRefusal::Allocation {
                    requested: source.len(),
                })?;
        }
        text.push_str(source);
        self.store(ArenaNode::Text(text))
    }
    fn node(&mut self, source: &NodeKey) -> Result<(), Self::Error> {
        fsl_foundation::node_wire::project_node_key(source, self)
    }
    fn effective(&mut self, source: &filament_exact::EffectiveId) -> Result<(), Self::Error> {
        projection::project_effective(self, source)
    }
    fn null(&mut self) -> Result<(), Self::Error> {
        self.scalar(Scalar::Null)
    }
}
impl fsl_foundation::node_wire::NodeIdentitySink for Bounded<'_, '_> {
    type Error = ModelKeyError;
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.scope.work(1)
    }
    fn begin_object(&mut self) -> Result<(), Self::Error> {
        StructuralSink::begin_object(self)
    }
    fn name(&mut self, name: &'static str) -> Result<(), Self::Error> {
        StructuralSink::name(self, name)
    }
    fn ordinal(&mut self, ordinal: u64) -> Result<(), Self::Error> {
        let (available, offset) = self.available()?;
        let text = self
            .scope
            .decimal(&Integer::from(ordinal), available, offset)?;
        self.separator()?;
        self.charge(text.len())?;
        self.store(ArenaNode::Ordinal {
            value: ordinal,
            digits: text.len(),
        })
    }
    fn text(&mut self, text: &str) -> Result<(), Self::Error> {
        StructuralSink::text(self, text)
    }
    fn begin_array(&mut self) -> Result<(), Self::Error> {
        self.begin(false, ArrayOrder::Retained)
    }
    fn end_array(&mut self) -> Result<(), Self::Error> {
        self.end()
    }
    fn end_object(&mut self) -> Result<(), Self::Error> {
        self.end()
    }
    #[implements("FR-226-AC-13")]
    fn push_path<'a>(
        &mut self,
        stack: &mut Vec<filament_exact::NodePathIter<'a>>,
        path: filament_exact::NodePathIter<'a>,
    ) -> Result<(), Self::Error> {
        self.scope.reserve(stack, 1)?;
        stack.push(path);
        Ok(())
    }
}

impl ValueSink for Bounded<'_, '_> {
    #[implements("FR-120-AC-4", "FR-120-AC-42")]
    fn empty_map(&mut self) -> Result<(), Self::Error> {
        if self.prepared(FragmentKey::EmptyMap, |nested| projection::project_empty_map(nested))? {
            return Ok(());
        }
        projection::project_empty_map(self)
    }
    #[implements("FR-120-AC-42")]
    fn reference(&mut self, value: &filament_exact::ObjectReference) -> Result<(), Self::Error> {
        let Some(admission) = &self.scope.admission else {
            return projection::project_reference(self, value);
        };
        let entered = match &mut *admission.budget.borrow_mut() {
            AdmittedBudget::Run(budget) => budget.begin_reference(value),
            AdmittedBudget::Existing(_) | AdmittedBudget::Emitted(_) => Ok(()),
        };
        if let Err(error) = entered {
            if let AdmittedBudget::Run(budget) = &mut *admission.budget.borrow_mut() {
                budget.end_reference();
            }
            return Err(error);
        }
        let result = self
            .scope
            .work(1)
            .and_then(|()| projection::project_reference(self, value));
        if let AdmittedBudget::Run(budget) = &mut *admission.budget.borrow_mut() {
            budget.end_reference();
        }
        result
    }
    #[implements("FR-226-AC-13")]
    fn pending<T>(&mut self, stack: &mut Vec<T>, task: T) -> Result<(), Self::Error> {
        self.scope.work(1)?;
        self.scope.reserve(stack, 1)?;
        stack.push(task);
        Ok(())
    }
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.scope.work(1)
    }
    #[implements("FR-120-AC-4", "FR-120-AC-42")]
    fn scalar(&mut self, source: Scalar<'_>) -> Result<(), Self::Error> {
        match source {
            Scalar::Null => {
                self.separator()?;
                self.charge(4)?;
                self.store(ArenaNode::Null)
            }
            Scalar::Boolean(value) => {
                self.separator()?;
                self.charge(if value { 4 } else { 5 })?;
                self.store(ArenaNode::Boolean(value))
            }
            Scalar::Text(value) => self.text(value),
            Scalar::Bytes(value) => {
                struct HexBytes<'a>(&'a [u8]);
                impl std::fmt::Display for HexBytes<'_> {
                    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                        for byte in self.0 {
                            write!(formatter, "{byte:02x}")?;
                        }
                        Ok(())
                    }
                }
                self.formatted(HexBytes(value))
            }
            Scalar::Integer(value) => self.integer(value),
            Scalar::Hex { bits, digits } => {
                struct Hex(u64, usize);
                impl std::fmt::Display for Hex {
                    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                        write!(f, "{:0width$x}", self.0, width = self.1)
                    }
                }
                self.scope.work(digits as u64)?;
                self.formatted(Hex(bits, digits))
            }
            Scalar::Scale(value) => self.integer(&Integer::from(u64::from(value))),
            Scalar::Uuid(value) => {
                self.scope.work(value.octets().len() as u64)?;
                self.formatted(value)
            }
            Scalar::Timestamp(value) => self.integer(&Integer::from(value.nanoseconds())),
            Scalar::Node(value) => self.node(value),
            Scalar::Effective(value) => self.effective(value),
            Scalar::Declaration(value) => {
                if self.prepared(FragmentKey::Declaration(value), |nested| {
                    let mut declaration = Bounded::new(nested.scope);
                    projection::project_declaration(&mut declaration, value)?;
                    let bytes = declaration.finish_bytes()?;
                    nested.text(
                        std::str::from_utf8(&bytes)
                            .map_err(|_| ModelKeyError::Unsupported("declaration UTF-8"))?,
                    )
                })? {
                    return Ok(());
                }
                let mut nested = Bounded::new(self.scope);
                projection::project_declaration(&mut nested, value)?;
                let bytes = nested.finish_bytes()?;
                self.text(
                    std::str::from_utf8(&bytes)
                        .map_err(|_| ModelKeyError::Unsupported("declaration UTF-8"))?,
                )
            }
            Scalar::DeclarationNode(value) => {
                let mut last = None;
                let mut path = value.view().path();
                loop {
                    self.scope.work(1)?;
                    match path.next() {
                        Some(segment) => last = Some(segment),
                        None => break,
                    }
                }
                match last {
                    Some(filament_exact::PathSegmentView::Text(node)) => {
                        self.scalar(Scalar::Declaration(super::DeclarationRecord {
                            package: value.view().package(),
                            node,
                        }))
                    }
                    _ => Err(ModelKeyError::Unsupported("a declaration identity")),
                }
            }
            Scalar::DeclarationKey(value) => {
                self.scalar(Scalar::Declaration(super::DeclarationRecord::of_key(value)))
            }
            Scalar::ModelReference {
                model,
                object_type,
                object,
                ..
            } => {
                let (effective, universe) = model
                    .reference_components_with_work(object_type, &mut |units| {
                        self.scope.work(units)
                    })?
                    .ok_or(ModelKeyError::Unsupported("unresolved object reference"))?;
                let universe = universe
                    .identity_view()
                    .map_err(|_| ModelKeyError::Unsupported("universe identity"))?;
                if self.prepared(FragmentKey::Reference(object_type, object), |nested| {
                    projection::project_reference_parts(
                        nested,
                        |sink| universe.project(sink),
                        effective,
                        object,
                    )
                })? {
                    return Ok(());
                }
                projection::project_reference_parts(
                    self,
                    |sink| universe.project(sink),
                    effective,
                    object,
                )
            }
            Scalar::PopulationName { population, .. } => {
                if self.prepared(FragmentKey::Population(population), |nested| {
                    projection::project_population(nested, population)
                })? {
                    return Ok(());
                }
                projection::project_population(self, population)
            }
            Scalar::UnitText(value) => {
                let mut nested = Bounded::new(self.scope);
                projection::project_unit(&mut nested, value)?;
                let bytes = nested.finish_bytes()?;
                self.text(
                    std::str::from_utf8(&bytes)
                        .map_err(|_| ModelKeyError::Unsupported("unit UTF-8"))?,
                )
            }
            Scalar::Replacement(_) => Err(ModelKeyError::Unsupported("retained placeholder")),
            Scalar::Unencodable(what) => Err(ModelKeyError::Unsupported(what)),
        }
    }
    fn begin_array(&mut self, order: ArrayOrder) -> Result<(), Self::Error> {
        self.begin(false, order)
    }
    fn end_array(&mut self) -> Result<(), Self::Error> {
        self.end()
    }
    fn composite<'t>(
        &mut self,
        types: &'t TypeEnvironment,
        key: &NodeKey,
    ) -> Result<Option<&'t CompositeDeclaration>, Self::Error> {
        for declared in types.composites() {
            self.scope.work(1)?;
            // The owner key clone only retains its Arc. No identity tree is copied.
            if self.scope.node_equal(&declared.key(), key)? {
                return Ok(Some(declared));
            }
        }
        Ok(None)
    }
    fn variant(
        &mut self,
        owner: &NodeKey,
        case: &str,
        value: &VariantId,
    ) -> Result<bool, Self::Error> {
        Ok(self.scope.text_equal(case, value.case())?
            && self.scope.node_equal(owner, value.owner())?)
    }
    fn fields(
        &mut self,
        _: &StateModel,
        _: &DeclarationKey,
    ) -> Result<Option<Vec<StateField>>, Self::Error> {
        Err(ModelKeyError::Unsupported("uncached model fields"))
    }
    fn cached_fields<'t>(
        &mut self,
        fields: &'t BTreeMap<DeclarationKey, std::sync::Arc<Vec<StateField>>>,
        key: &DeclarationKey,
    ) -> Result<Option<&'t [StateField]>, Self::Error> {
        if self.scope.admission.is_none() {
            return Ok(fields.get(key).map(|fields| fields.as_slice()));
        }
        for (candidate, fields) in fields {
            self.scope.work(1)?;
            if self.scope.declaration_equal(candidate, key)? {
                return Ok(Some(fields.as_slice()));
            }
        }
        Ok(None)
    }
    fn field<'v>(
        &mut self,
        object: &'v StateObject,
        key: &DeclarationKey,
    ) -> Result<Option<std::borrow::Cow<'v, Value>>, Self::Error> {
        if self.scope.admission.is_none() {
            return Ok(object.fields.get(key).map(std::borrow::Cow::Borrowed));
        }
        for (candidate, value) in &object.fields {
            self.scope.work(1)?;
            if self.scope.declaration_equal(candidate, key)? {
                return Ok(Some(std::borrow::Cow::Borrowed(value)));
            }
        }
        Ok(None)
    }
    fn declaration_equal(
        &mut self,
        left: &DeclarationKey,
        right: &DeclarationKey,
    ) -> Result<bool, Self::Error> {
        self.scope.declaration_equal(left, right)
    }
    fn clock_count(&mut self, value: &Integer) -> Result<Option<u64>, Self::Error> {
        self.scope.work(1)?;
        self.scope.admit_integer(value)?;
        self.scope.poll()?;
        if value.magnitude_bits() > 64 {
            return Ok(None);
        }
        Ok(value.to_u64())
    }
}

/// Run canonical admission through the same reservation/cancellation bridge as encoding.
#[implements("FR-120-AC-42")]
pub(crate) fn with_reservation<T>(
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
    action: impl FnOnce(
        &mut dyn filament_canonical::Reservation,
    ) -> Result<T, filament_canonical::ReadError>,
) -> Result<Result<T, filament_canonical::ReadError>, ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Existing(budget), cancel);
    scope.poll()?;
    let result = action(&mut Provision(&scope));
    let native_allocation = scope.refused.borrow().is_none()
        && matches!(
            &result,
            Err(filament_canonical::ReadError::Allocation { .. })
        );
    if !scope.has_admission_or_allocation_refusal() && !native_allocation {
        scope.poll()?;
    }
    if let Some(error) = scope.refused.borrow_mut().take() {
        return Err(error);
    }
    Ok(result)
}

pub(crate) fn node_bytes(
    node: NodeRef<'_>,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Existing(budget), cancel);
    scope.canonical(|writer| node.encode_into(writer))
}

/// Emit the same original clock-place projection through this existing scope;
/// no retained Enc tree or default String is constructed first.
#[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
pub(crate) fn clock_place_bytes(
    object: &filament_exact::ObjectReference,
    field: &DeclarationKey,
    path: &[filament_checked::model::timed::ClockPlaceStep],
    slots: &[usize],
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Existing(budget), cancel);
    scope.poll()?;
    let mut sink = Bounded::new(&scope);
    let result = projection::project_clock_place(&mut sink, object, field, path, slots);
    scope.poll()?;
    result?;
    sink.finish_bytes()
}

/// The ordinary region identity borrows its original declaration and receiver;
/// the canonical scope admits output before retaining any transport bytes.
#[implements("FR-196-AC-6", "FR-204-AC-45")]
pub(crate) fn ordinary_clock_place_bytes(
    timed: &super::super::TimedSystem<'_, '_>,
    index: usize,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Existing(budget), cancel);
    scope.poll()?;
    let place = timed
        .places()
        .get(index)
        .ok_or(ModelKeyError::Unsupported("original source clock place"))?;
    let field = timed
        .model()
        .clock(place.clock())
        .ok_or(ModelKeyError::Unsupported("original source clock field"))?;
    let owner = field.owner();
    let original = owner.original();
    let declaring = fsl_semantics::model::key::ModelNodeIdentity::new(
        original.package(),
        "model",
        "object_type",
        original.node(),
    )
    .map_err(|_| ModelKeyError::Unsupported("original source clock declaration"))?;
    scope.canonical(|writer| {
        writer.begin_array()?;
        declaring.encode_into(writer)?;
        writer.string(field.name())?;
        super::encode_reference(place.object(), writer)?;
        writer.end_array()
    })
}

/// Private native-record composition around the original funded Value arena.
/// The envelope admits its own fields/name comparisons before calling this
/// core; its payload always uses the same original projection and traversal.
pub(crate) trait ValueEnvelope {
    fn encode<S: Sink + ?Sized, V: Encode + ?Sized>(
        &self,
        writer: &mut Writer<'_, S>,
        value: &V,
    ) -> Result<(), Error>;
}

struct ArenaValue<'arena, 'scope, 'budget> {
    scope: &'scope Scope<'budget>,
    nodes: &'arena [ArenaNode],
    root: usize,
}

impl Encode for ArenaValue<'_, '_, '_> {
    #[implements("FR-226-AC-13")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        write_arena_using(self.scope, self.nodes, self.root, writer, true)
    }
}

#[implements("FR-226-AC-13")]
pub(crate) fn value_bytes_with_envelope(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    budget: &mut dyn super::RunValueBudget,
    cancel: &Cancel,
    envelope: &impl ValueEnvelope,
) -> Result<Vec<u8>, ModelKeyError> {
    value_bytes_using(
        value,
        typing,
        identity,
        budget,
        cancel,
        false,
        |scope, sink| {
            let root = sink
                .root
                .ok_or(ModelKeyError::Unsupported("identity root"))?;
            scope.canonical_using(OutputPurpose::Temporary, true, |writer| {
                envelope.encode(
                    writer,
                    &ArenaValue {
                        scope,
                        nodes: &sink.nodes,
                        root,
                    },
                )
            })
        },
    )
}

#[implements("FR-120-AC-16")]
pub(crate) fn value_bytes(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    budget: &mut dyn super::RunValueBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, ModelKeyError> {
    value_bytes_normalized(value, typing, identity, budget, cancel, false)
}

/// The same native projection with its caller's original normalization mode.
/// Sort keys use the flag already selected by the retained projection recipe.
pub(super) fn value_bytes_normalized(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    budget: &mut dyn super::RunValueBudget,
    cancel: &Cancel,
    normalize_decimal: bool,
) -> Result<Vec<u8>, ModelKeyError> {
    value_bytes_using(
        value,
        typing,
        identity,
        budget,
        cancel,
        normalize_decimal,
        |_, sink| sink.finish_bytes(),
    )
}

fn value_bytes_using(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    budget: &mut dyn super::RunValueBudget,
    cancel: &Cancel,
    normalize_decimal: bool,
    finish: impl FnOnce(&Scope<'_>, &Bounded<'_, '_>) -> Result<Vec<u8>, ModelKeyError>,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Run(budget), cancel);
    let mut sink = Bounded::new(&scope);
    projection::project_value(&mut sink, value, typing, None, normalize_decimal)?;
    scope.poll()?;
    finish(&scope, &sink)
}

pub(super) fn unit_text(
    unit: &filament_exact::UnitId,
    identity: IdentityLimits,
    budget: &mut dyn super::RunValueBudget,
    cancel: &Cancel,
) -> Result<String, ModelKeyError> {
    projected_text(identity, budget, cancel, |sink| {
        projection::project_unit(sink, unit)
    })
}

pub(super) fn declaration_text(
    declaration: super::DeclarationRecord<'_>,
    identity: IdentityLimits,
    budget: &mut dyn super::RunValueBudget,
    cancel: &Cancel,
) -> Result<String, ModelKeyError> {
    projected_text(identity, budget, cancel, |sink| {
        projection::project_declaration(sink, declaration)
    })
}

/// The original reference projection, retaining its funded canonical bytes
/// as UTF-8 without constructing a second identity representation.
#[implements("FR-226-AC-13")]
pub(in crate::simulation) fn reference_text(
    value: &filament_exact::ObjectReference,
    identity: IdentityLimits,
    budget: &mut dyn super::RunValueBudget,
    cancel: &Cancel,
) -> Result<String, ModelKeyError> {
    projected_text(identity, budget, cancel, |sink| {
        projection::project_reference(sink, value)
    })
}

/// The original typed native value projection for one argument's identity.
#[implements("FR-226-AC-13")]
pub(in crate::simulation) fn value_text(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    budget: &mut dyn super::RunValueBudget,
    cancel: &Cancel,
) -> Result<String, ModelKeyError> {
    projected_text(identity, budget, cancel, |sink| {
        projection::project_value(sink, value, typing, None, false)
    })
}

/// Fund the original transition writer's caller-owned output and writer
/// storage. The native transition implementation retains its own validation
/// and embedding contract; this does not replace that original codec.
#[implements("FR-226-AC-13")]
pub(in crate::simulation) fn transition_bytes(
    transition: &filament_semantic_value::model_transition::ModelTransition,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Existing(budget), cancel);
    scope.canonical(|writer| transition.encode_into(writer))
}

#[implements("FR-226-AC-13")]
fn projected_text(
    identity: IdentityLimits,
    budget: &mut dyn super::RunValueBudget,
    cancel: &Cancel,
    project: impl FnOnce(&mut Bounded<'_, '_>) -> Result<(), ModelKeyError>,
) -> Result<String, ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Run(budget), cancel);
    let mut sink = Bounded::new(&scope);
    project(&mut sink)?;
    scope.poll()?;
    let bytes = sink.finish_bytes()?;
    String::from_utf8(bytes).map_err(|_| ModelKeyError::Unsupported("canonical identity UTF-8"))
}

/// Write the existing semantic projection into the caller's admitted writer.
/// The caller's writer and this arena must use the same operation controls.
#[implements("FR-120-AC-42")]
pub(crate) fn write_semantic_into<S: Sink + ?Sized>(
    model: &StateModel,
    state: &ModelState,
    typing: Typing<'_>,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
    writer: &mut Writer<'_, S>,
) -> Result<(), ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Existing(budget), cancel);
    let mut sink = Bounded::new(&scope);
    scope.work(1)?;
    projection::project_semantic(&mut sink, model, state, typing)?;
    write_projected_arena(&sink, writer)
}

/// Write a borrowed value through the existing admission-aware projection.
#[implements("FR-120-AC-42")]
pub(crate) fn write_value_into<S: Sink + ?Sized>(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
    writer: &mut Writer<'_, S>,
) -> Result<(), ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Existing(budget), cancel);
    let mut sink = Bounded::new(&scope);
    scope.work(1)?;
    projection::project_value(&mut sink, value, typing, None, false)?;
    write_projected_arena(&sink, writer)
}

#[implements("FR-120-AC-42")]
fn write_projected_arena<S: Sink + ?Sized>(
    sink: &Bounded<'_, '_>,
    writer: &mut Writer<'_, S>,
) -> Result<(), ModelKeyError> {
    let scope = sink.scope;
    scope.poll()?;
    let root = sink
        .root
        .ok_or(ModelKeyError::Unsupported("identity root"))?;
    let result = write_arena(scope, &sink.nodes, root, writer);
    let native_allocation =
        scope.refused.borrow().is_none() && matches!(&result, Err(Error::Allocation { .. }));
    if !scope.has_admission_or_allocation_refusal() && !native_allocation {
        scope.poll()?;
    }
    if let Some(error) = scope.refused.borrow_mut().take() {
        return Err(error);
    }
    result.map_err(|error| match error {
        Error::Limit(_) | Error::Allocation { .. } => {
            ModelKeyError::Encoding(EncodingRefusal::of(&error, scope.identity))
        }
        Error::ReservationDenied { .. } => ModelKeyError::Denied,
        _ => ModelKeyError::Unsupported("canonical value"),
    })
}

#[implements("FR-120-AC-4")]
#[implements("FR-120-AC-42")]
pub(crate) fn model_bytes(
    model: &StateModel,
    state: &ModelState,
    typing: Typing<'_>,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, ModelKeyError> {
    model_bytes_with_purpose(
        model,
        state,
        typing,
        identity,
        ModelKeyPurpose::Temporary(budget),
        cancel,
    )
}

#[implements("FR-120-AC-42")]
pub(crate) fn model_bytes_with_purpose(
    model: &StateModel,
    state: &ModelState,
    typing: Typing<'_>,
    identity: IdentityLimits,
    purpose: ModelKeyPurpose<'_>,
    cancel: &Cancel,
) -> Result<Vec<u8>, ModelKeyError> {
    let budget = match purpose {
        ModelKeyPurpose::Temporary(budget) => AdmittedBudget::Existing(budget),
        ModelKeyPurpose::Emitted(budget) => AdmittedBudget::Emitted(budget),
    };
    let scope = Scope::admitted(identity, budget, cancel);
    project_model_bytes(&scope, model, state, typing)
}

/// Encode a raw model identity under its byte ceiling.
#[implements("FR-120-AC-4")]
pub(crate) fn unmetered_model_bytes(
    model: &StateModel,
    state: &ModelState,
    typing: Typing<'_>,
    identity: IdentityLimits,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope {
        admission: None,
        identity,
        refused: RefCell::new(None),
    };
    project_model_bytes(&scope, model, state, typing)
}

#[implements("FR-120-AC-4")]
#[implements("FR-120-AC-42")]
fn project_model_bytes(
    scope: &Scope<'_>,
    model: &StateModel,
    state: &ModelState,
    typing: Typing<'_>,
) -> Result<Vec<u8>, ModelKeyError> {
    let mut sink = Bounded::new(scope);
    scope.work(1)?;
    projection::project_model_state(&mut sink, model, state, typing)?;
    scope.poll()?;
    sink.finish_bytes_using(OutputPurpose::Final)
}

#[implements("FR-196-AC-25")]
pub(crate) fn pending_bytes(
    scheduled: &super::super::ScheduledIdentity,
    random: &[Value],
    typing: Typing<'_>,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Existing(budget), cancel);
    let parsed = pending_operation(&scope, &scheduled.operation)?;
    let field = |name| match parsed.root().get(name).map(|node| node.node()) {
        Some(filament_canonical::Node::String(value)) => Ok(value),
        _ => Err(ModelKeyError::Unsupported(
            "scheduled operation declaration",
        )),
    };
    let operation = super::DeclarationRecord {
        package: field("package")?,
        node: field("node")?,
    };
    let mut sink = Bounded::new(&scope);
    ValueSink::begin_array(&mut sink, ArrayOrder::Retained)?;
    projection::project_declaration(&mut sink, operation)?;
    projection::project_reference(&mut sink, &scheduled.receiver)?;
    ValueSink::begin_array(&mut sink, ArrayOrder::Retained)?;
    for value in &scheduled.arguments {
        scope.work(1)?;
        projection::project_value(&mut sink, value, typing, None, false)?;
    }
    ValueSink::end_array(&mut sink)?;
    ValueSink::end_array(&mut sink)?;
    let schedule = sink.finish_bytes()?;
    pending_from_schedule(&scope, &schedule, random, typing)
}

fn pending_document(
    scope: &Scope<'_>,
    bytes: &[u8],
) -> Result<filament_canonical::Document, ModelKeyError> {
    scope.bytes(bytes.len())?;
    scope.work(u64::try_from(bytes.len()).map_err(|_| ModelKeyError::SizeOverflow)?)?;
    scope.admit(bytes.len())?;
    let parsed = filament_canonical::read_with_reservation(
        bytes,
        scope.identity.input_bytes,
        &mut Provision(scope),
    );
    scope.poll()?;
    if let Some(error) = scope.refused.borrow_mut().take() {
        return Err(error);
    }
    parsed.map_err(|error| match error {
        filament_canonical::ReadError::Allocation { requested } => {
            ModelKeyError::Encoding(EncodingRefusal::Allocation { requested })
        }
        _ => ModelKeyError::Unsupported("scheduled canonical document"),
    })
}

fn pending_operation(
    scope: &Scope<'_>,
    text: &str,
) -> Result<filament_canonical::Document, ModelKeyError> {
    let parsed = pending_document(scope, text.as_bytes())?;
    let filament_canonical::Node::Object(members) = parsed.root().node() else {
        return Err(ModelKeyError::Unsupported(
            "scheduled operation declaration",
        ));
    };
    if members.len() != 2 {
        return Err(ModelKeyError::Unsupported(
            "scheduled operation declaration",
        ));
    }
    let field = |name| match parsed.root().get(name).map(|node| node.node()) {
        Some(filament_canonical::Node::String(value)) => Ok(value),
        _ => Err(ModelKeyError::Unsupported(
            "scheduled operation declaration",
        )),
    };
    let operation = super::DeclarationRecord {
        package: field("package")?,
        node: field("node")?,
    };
    if scope.canonical(|writer| operation.encode_into(writer))? != text.as_bytes() {
        return Err(ModelKeyError::Unsupported(
            "scheduled operation declaration",
        ));
    }
    Ok(parsed)
}

/// Both typed-data and complete-transition schedules use this one drawn body.
#[implements("FR-196-AC-25")]
fn pending_from_schedule(
    scope: &Scope<'_>,
    schedule: &[u8],
    random: &[Value],
    typing: Typing<'_>,
) -> Result<Vec<u8>, ModelKeyError> {
    let schedule = pending_document(scope, schedule)?;
    let mut sink = Bounded::new(scope);
    ValueSink::begin_array(&mut sink, ArrayOrder::Retained)?;
    for value in random {
        scope.work(1)?;
        projection::project_value(&mut sink, value, typing, None, false)?;
    }
    ValueSink::end_array(&mut sink)?;
    let alternative = sink.finish_bytes()?;
    let alternative = pending_document(scope, &alternative)?;
    scope.canonical(|writer| {
        writer.begin_array()?;
        writer.string("drawn")?;
        schedule.root().encode_into(writer)?;
        alternative.root().encode_into(writer)?;
        writer.end_array()
    })
}

#[implements("FR-196-AC-25")]
pub(crate) fn pending_transition_bytes(
    scheduled: &filament_semantic_value::model_transition::ModelTransition,
    random: &[Value],
    typing: Typing<'_>,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Existing(budget), cancel);
    let schedule = transition_schedule(&scope, scheduled)?;
    pending_from_schedule(&scope, &schedule, random, typing)
}

#[implements("FR-196-AC-25", "FR-204-AC-45")]
pub(crate) fn pending_drawn_transition_bytes(
    actual: &filament_semantic_value::model_transition::ModelTransition,
    positions: impl Clone + ExactSizeIterator<Item = usize>,
    random: &[Value],
    typing: Typing<'_>,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Existing(budget), cancel);
    let schedule = transition_schedule_excluding(&scope, actual, positions)?;
    pending_from_schedule(&scope, &schedule, random, typing)
}

#[implements("FR-196-AC-25", "FR-204-AC-45")]
pub(crate) fn scheduled_transition_bytes(
    scheduled: &filament_semantic_value::model_transition::ModelTransition,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Existing(budget), cancel);
    transition_schedule(&scope, scheduled)
}

#[implements("FR-196-AC-25", "FR-204-AC-45")]
pub(crate) fn pending_schedule_bytes(
    schedule: &[u8],
    random: &[Value],
    typing: Typing<'_>,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    cancel: &Cancel,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, AdmittedBudget::Existing(budget), cancel);
    pending_from_schedule(&scope, schedule, random, typing)
}

#[implements("FR-196-AC-25", "FR-204-AC-45")]
fn transition_schedule(
    scope: &Scope<'_>,
    scheduled: &filament_semantic_value::model_transition::ModelTransition,
) -> Result<Vec<u8>, ModelKeyError> {
    transition_schedule_excluding(scope, scheduled, std::iter::empty())
}

#[implements("FR-196-AC-25", "FR-204-AC-45")]
fn transition_schedule_excluding(
    scope: &Scope<'_>,
    scheduled: &filament_semantic_value::model_transition::ModelTransition,
    positions: impl Clone + ExactSizeIterator<Item = usize>,
) -> Result<Vec<u8>, ModelKeyError> {
    let excluded = positions.len();
    let mut previous = None;
    for position in positions.clone() {
        scope.work(1)?;
        if previous.is_some_and(|previous| previous >= position)
            || position >= scheduled.arguments().len()
        {
            return Err(ModelKeyError::Unsupported(
                "original random parameter positions",
            ));
        }
        previous = Some(position);
    }
    let operation = pending_operation(scope, scheduled.operation())?;
    let receiver = scheduled
        .receiver()
        .map(|text| pending_document(scope, text.as_bytes()))
        .transpose()?;
    let mut arguments = Vec::new();
    scope.reserve(
        &mut arguments,
        scheduled
            .arguments()
            .len()
            .checked_sub(excluded)
            .ok_or(ModelKeyError::SizeOverflow)?,
    )?;
    let mut random = positions.peekable();
    for (index, argument) in scheduled.arguments().iter().enumerate() {
        if excluded != 0 {
            scope.work(1)?;
            if random.peek().is_some_and(|position| *position == index) {
                random.next();
                continue;
            }
        }
        arguments.push(pending_document(scope, argument.as_bytes())?);
    }
    scope.canonical(|writer| {
        writer.begin_array()?;
        operation.root().encode_into(writer)?;
        match &receiver {
            Some(receiver) => receiver.root().encode_into(writer)?,
            None => writer.null()?,
        }
        writer.begin_array()?;
        for argument in &arguments {
            argument.root().encode_into(writer)?;
        }
        writer.end_array()?;
        writer.end_array()
    })
}

#[cfg(test)]
pub(super) fn value_for_test(value: &Value, typing: Typing<'_>) -> Result<Vec<u8>, ModelKeyError> {
    struct Admit;
    impl filament_exact::Reservation for Admit {
        fn reserve(&mut self, _: usize) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }
    impl IntegerDecimalBudget for Admit {
        fn work(&mut self, _: u64) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }
    impl ModelKeyBudget for Admit {
        fn integer(&mut self, _: &Integer) -> Result<(), ReservationDenied> {
            Ok(())
        }
    }
    let cancel = Cancel::new();
    let mut budget = Admit;
    let scope = Scope::admitted(
        IdentityLimits::default(),
        AdmittedBudget::Existing(&mut budget),
        &cancel,
    );
    let mut sink = Bounded::new(&scope);
    projection::project_value(&mut sink, value, typing, None, false)?;
    sink.finish_bytes()
}

#[cfg(test)]
mod storage_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[derive(Default)]
    struct Admission {
        storage: usize,
        work: u64,
        storage_limit: usize,
        work_limit: u64,
        integers: usize,
        deny_integer: bool,
        cancel_after_storage: Option<Cancel>,
        cancel_on_integer: Option<Cancel>,
    }
    impl filament_exact::Reservation for Admission {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            let next = self.storage.checked_add(bytes).ok_or(ReservationDenied)?;
            if next > self.storage_limit {
                return Err(ReservationDenied);
            }
            self.storage = next;
            Ok(())
        }
    }
    impl IntegerDecimalBudget for Admission {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            if self.storage > 0 {
                if let Some(cancel) = &self.cancel_after_storage {
                    cancel.cancel(filament_exact::CancelCause::Requested);
                }
            }
            let next = self.work.checked_add(units).ok_or(ReservationDenied)?;
            if next > self.work_limit {
                return Err(ReservationDenied);
            }
            self.work = next;
            Ok(())
        }
    }
    impl ModelKeyBudget for Admission {
        fn integer(&mut self, _: &Integer) -> Result<(), ReservationDenied> {
            self.integers += 1;
            if let Some(cancel) = &self.cancel_on_integer {
                cancel.cancel(filament_exact::CancelCause::Deadline);
            }
            if self.deny_integer {
                Err(ReservationDenied)
            } else {
                Ok(())
            }
        }
    }

    fn admitted() -> Admission {
        Admission {
            storage_limit: usize::MAX,
            work_limit: u64::MAX,
            ..Admission::default()
        }
    }

    fn clock_place_fixture() -> (
        filament_exact::ObjectReference,
        DeclarationKey,
        Vec<filament_checked::model::timed::ClockPlaceStep>,
        Vec<usize>,
    ) {
        use filament_checked::model::timed::ClockPlaceStep;
        let shape =
            filament_checked::construct::clock_collection_shape(true, false, 0, Some(10), false);
        (
            scheduled_fixture().0.receiver,
            DeclarationKey {
                package: "fixture".into(),
                node: "Cell/timers".into(),
            },
            vec![
                ClockPlaceStep::Field("timers".into()),
                ClockPlaceStep::Slot(shape),
                ClockPlaceStep::Union("active".into()),
                ClockPlaceStep::Field("nested".into()),
                ClockPlaceStep::Slot(shape),
            ],
            vec![2, 7],
        )
    }

    #[trace("FR-120-AC-4", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[test]
    fn admitted_clock_place_projection_preserves_original_field_and_resolved_slots() {
        let (object, field, path, slots) = clock_place_fixture();
        let cancel = Cancel::new();
        let mut budget = admitted();
        let actual = clock_place_bytes(
            &object,
            &field,
            &path,
            &slots,
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        )
        .unwrap();
        let legacy = super::super::clock_place_enc(&object, &field, &path, &slots)
            .canonical_text(Limits::new(u64::MAX))
            .unwrap();
        assert_eq!(actual, legacy.as_bytes());
        let value: serde_json::Value = serde_json::from_slice(&actual).unwrap();
        let original_object: serde_json::Value = serde_json::from_str(
            &super::super::reference_enc(&object)
                .canonical_text(Limits::new(u64::MAX))
                .unwrap(),
        )
        .unwrap();
        assert_eq!(
            value,
            serde_json::json!({"type":"clock_place","object":original_object,
            "field":{"package":"fixture","node":"Cell/timers"},
            "path":[{"type":"field","name":"timers"},{"type":"slot","index":"2"},
                    {"type":"union","case":"active"},{"type":"field","name":"nested"},{"type":"slot","index":"7"}]})
        );
        let first = budget.storage;
        assert!(first > actual.len());
        let again = clock_place_bytes(
            &object,
            &field,
            &path,
            &slots,
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        )
        .unwrap();
        assert_eq!(again, actual);
        assert_eq!(
            budget.storage,
            first * 2,
            "the same cumulative caller funds both identities"
        );
        let changed = clock_place_bytes(
            &object,
            &field,
            &path,
            &[2, 8],
            IdentityLimits::default(),
            &mut admitted(),
            &cancel,
        )
        .unwrap();
        assert_ne!(
            changed, actual,
            "resolved slots are part of the original source identity"
        );
    }

    #[trace("FR-120-AC-4", "FR-196-AC-28", "FSpec-FR-725-AC-14")]
    #[test]
    fn admitted_clock_place_projection_retains_denial_byte_and_original_cancel_causes() {
        let (object, field, path, slots) = clock_place_fixture();
        let cancel = Cancel::new();
        let mut storage = Admission {
            work_limit: u64::MAX,
            ..Admission::default()
        };
        assert_eq!(
            clock_place_bytes(
                &object,
                &field,
                &path,
                &slots,
                IdentityLimits::default(),
                &mut storage,
                &cancel
            ),
            Err(ModelKeyError::Denied)
        );
        assert_eq!(storage.storage, 0);
        let mut work = Admission {
            storage_limit: usize::MAX,
            ..Admission::default()
        };
        assert_eq!(
            clock_place_bytes(
                &object,
                &field,
                &path,
                &slots,
                IdentityLimits::default(),
                &mut work,
                &cancel
            ),
            Err(ModelKeyError::Denied)
        );
        assert_eq!(
            work.storage, 0,
            "unpaid source projection work precedes arena allocation"
        );
        let mut integer = Admission {
            deny_integer: true,
            ..admitted()
        };
        assert_eq!(
            clock_place_bytes(
                &object,
                &field,
                &path,
                &slots,
                IdentityLimits::default(),
                &mut integer,
                &cancel
            ),
            Err(ModelKeyError::Denied)
        );
        assert!(matches!(
            clock_place_bytes(
                &object,
                &field,
                &path,
                &slots,
                IdentityLimits::default().with_input_bytes(8),
                &mut admitted(),
                &cancel
            ),
            Err(ModelKeyError::Encoding(EncodingRefusal::Limit(_)))
        ));
        let cancelled = Cancel::new();
        cancelled.cancel(filament_exact::CancelCause::Deadline);
        let mut budget = admitted();
        assert_eq!(
            clock_place_bytes(
                &object,
                &field,
                &path,
                &slots,
                IdentityLimits::default(),
                &mut budget,
                &cancelled
            ),
            Err(ModelKeyError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        );
        assert_eq!(budget.storage, 0);
        let cancelled = Cancel::new();
        let mut budget = Admission {
            cancel_after_storage: Some(cancelled.clone()),
            ..admitted()
        };
        assert_eq!(
            clock_place_bytes(
                &object,
                &field,
                &path,
                &slots,
                IdentityLimits::default(),
                &mut budget,
                &cancelled
            ),
            Err(ModelKeyError::Cancelled(
                filament_exact::CancelCause::Requested
            ))
        );
    }

    fn scheduled_fixture() -> (
        super::super::super::ScheduledIdentity,
        filament_semantic_value::model_transition::ModelTransition,
    ) {
        let scheduled = super::super::super::ScheduledIdentity {
            operation: r#"{"node":"Cell/choose","package":"fixture"}"#.into(),
            receiver: filament_exact::ObjectReference::new(
                crate::test_ids::universe_id([1]),
                crate::test_ids::effective_id([2]),
                filament_exact::ObjectId::new("cell").unwrap(),
            ),
            arguments: vec![Value::Integer(Integer::from(7_i64))],
        };
        let receiver = super::super::reference_enc(&scheduled.receiver)
            .canonical_text(Limits::new(u64::MAX))
            .unwrap();
        let argument =
            String::from_utf8(value_for_test(&scheduled.arguments[0], Typing::none()).unwrap())
                .unwrap();
        let transition = filament_semantic_value::model_transition::ModelTransition::new(
            scheduled.operation.clone(),
            Some(receiver),
            vec![argument],
            Limits::new(u64::MAX),
        )
        .unwrap();
        (scheduled, transition)
    }

    #[trace("FR-196-AC-25")]
    #[test]
    fn complete_pending_transition_preserves_data_bytes_and_distinct_clock_selectors() {
        let (data, transition) = scheduled_fixture();
        let cancel = Cancel::new();
        let random = [Value::Boolean(true)];
        let original = pending_bytes(
            &data,
            &random,
            Typing::none(),
            IdentityLimits::default(),
            &mut admitted(),
            &cancel,
        )
        .unwrap();
        let complete_data = pending_transition_bytes(
            &transition,
            &random,
            Typing::none(),
            IdentityLimits::default(),
            &mut admitted(),
            &cancel,
        )
        .unwrap();
        assert_eq!(
            complete_data, original,
            "the original data-only drawn bytes must be unchanged"
        );
        let wire: serde_json::Value = serde_json::from_slice(&original).unwrap();
        let schedule = scheduled_transition_bytes(
            &transition,
            IdentityLimits::default(),
            &mut admitted(),
            &cancel,
        )
        .unwrap();
        assert_eq!(
            serde_json::from_slice::<serde_json::Value>(&schedule).unwrap(),
            wire[1]
        );
        assert_eq!(
            pending_schedule_bytes(
                &schedule,
                &random,
                Typing::none(),
                IdentityLimits::default(),
                &mut admitted(),
                &cancel,
            )
            .unwrap(),
            original
        );
        assert_eq!(wire[0], "drawn");
        assert_eq!(
            wire[1][2][0],
            serde_json::json!({"type":"integer","value":"7"})
        );
        assert_eq!(
            wire[2][0],
            serde_json::json!({"type":"boolean","value":true})
        );
        let mut pending = Vec::new();
        for field in ["x", "y"] {
            let selector = serde_json::json!({"type":"clock_place","field":{"package":"fixture","node":field},"object":wire[1][1],"path":[]});
            let mut arguments = transition.arguments().to_vec();
            arguments.push(
                String::from_utf8(
                    filament_canonical::to_vec(
                        &filament_canonical::read(
                            &serde_json::to_vec(&selector).unwrap(),
                            u64::MAX,
                        )
                        .unwrap(),
                        Limits::new(u64::MAX),
                    )
                    .unwrap(),
                )
                .unwrap(),
            );
            let selected = filament_semantic_value::model_transition::ModelTransition::new(
                transition.operation().into(),
                transition.receiver().map(str::to_owned),
                arguments,
                Limits::new(u64::MAX),
            )
            .unwrap();
            let bytes = pending_transition_bytes(
                &selected,
                &random,
                Typing::none(),
                IdentityLimits::default(),
                &mut admitted(),
                &cancel,
            )
            .unwrap();
            let actual: serde_json::Value = serde_json::from_slice(&bytes).unwrap();
            let schedule = scheduled_transition_bytes(
                &selected,
                IdentityLimits::default(),
                &mut admitted(),
                &cancel,
            )
            .unwrap();
            assert_eq!(
                pending_schedule_bytes(
                    &schedule,
                    &random,
                    Typing::none(),
                    IdentityLimits::default(),
                    &mut admitted(),
                    &cancel,
                )
                .unwrap(),
                bytes,
                "reusing the complete schedule keeps each opaque selector"
            );
            assert_eq!(actual[1][2][0], wire[1][2][0]);
            assert_eq!(actual[1][2][1], selector);
            assert_eq!(actual[2], wire[2]);
            pending.push(bytes);
        }
        assert_ne!(
            pending[0], pending[1],
            "a selected clock remains part of pending identity"
        );
    }

    #[trace("FR-196-AC-25", "FR-921-AC-29")]
    #[test]
    fn complete_pending_transition_retains_budget_denial_and_cancellation() {
        let (_, transition) = scheduled_fixture();
        let cancel = Cancel::new();
        assert_eq!(
            pending_transition_bytes(
                &transition,
                &[],
                Typing::none(),
                IdentityLimits::default(),
                &mut Admission {
                    work_limit: u64::MAX,
                    ..Admission::default()
                },
                &cancel
            ),
            Err(ModelKeyError::Denied)
        );
        cancel.cancel(filament_exact::CancelCause::Deadline);
        assert_eq!(
            pending_transition_bytes(
                &transition,
                &[],
                Typing::none(),
                IdentityLimits::default(),
                &mut admitted(),
                &cancel
            ),
            Err(ModelKeyError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        );
    }

    #[trace("FR-196-AC-25", "FR-204-AC-45")]
    #[test]
    fn reused_pending_schedule_keeps_bytes_and_avoids_duplicate_identity_staging() {
        let (_, transition) = scheduled_fixture();
        let cancel = Cancel::new();
        let mut budget = admitted();
        let schedule = scheduled_transition_bytes(
            &transition,
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        )
        .unwrap();
        let prefix = budget.storage;
        let random = [Value::Integer(Integer::from(19_u64)), Value::Boolean(false)];
        let reused = pending_schedule_bytes(
            &schedule,
            &random,
            Typing::none(),
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        )
        .unwrap();
        let reused_storage = budget.storage - prefix;
        let before = budget.storage;
        let original = pending_transition_bytes(
            &transition,
            &random,
            Typing::none(),
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        )
        .unwrap();
        assert_eq!(reused, original);
        assert!(budget.storage - before > reused_storage);
        assert!(prefix > 0 && budget.storage > prefix);
    }

    #[trace("FR-196-AC-25", "FR-204-AC-45", "FR-921-AC-29")]
    #[test]
    fn reused_pending_schedule_preserves_spent_prefix_random_admission_and_first_cancel() {
        let (_, transition) = scheduled_fixture();
        let cancel = Cancel::new();
        let mut budget = admitted();
        let schedule = scheduled_transition_bytes(
            &transition,
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        )
        .unwrap();
        let prefix = budget.storage;
        budget.storage_limit = prefix;
        let random = [Value::Integer(Integer::from(23_u64))];
        assert_eq!(
            pending_schedule_bytes(
                &schedule,
                &random,
                Typing::none(),
                IdentityLimits::default(),
                &mut budget,
                &cancel,
            ),
            Err(ModelKeyError::Denied)
        );
        assert_eq!(budget.storage, prefix);
        budget.storage_limit = usize::MAX;
        budget.work_limit = budget.work;
        assert_eq!(
            pending_schedule_bytes(
                &schedule,
                &random,
                Typing::none(),
                IdentityLimits::default(),
                &mut budget,
                &cancel,
            ),
            Err(ModelKeyError::Denied)
        );
        assert_eq!(budget.storage, prefix);
        budget.work_limit = u64::MAX;
        assert!(matches!(
            pending_schedule_bytes(
                &schedule,
                &random,
                Typing::none(),
                IdentityLimits { input_bytes: 0 },
                &mut budget,
                &cancel,
            ),
            Err(ModelKeyError::Encoding(EncodingRefusal::Limit(_)))
        ));
        assert_eq!(budget.storage, prefix);
        budget.deny_integer = true;
        pending_schedule_bytes(
            &schedule,
            &[],
            Typing::none(),
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        )
        .expect("the admitted Schedule needs no new current-draw integer");
        let integers = budget.integers;
        assert_eq!(
            pending_schedule_bytes(
                &schedule,
                &random,
                Typing::none(),
                IdentityLimits::default(),
                &mut budget,
                &cancel,
            ),
            Err(ModelKeyError::Denied)
        );
        assert!(
            budget.integers > integers,
            "current draw values still enter native admission"
        );
        assert!(budget.storage > prefix);
        budget.deny_integer = false;
        budget.cancel_on_integer = Some(cancel.clone());
        let before = budget.storage;
        assert_eq!(
            pending_schedule_bytes(
                &schedule,
                &random,
                Typing::none(),
                IdentityLimits::default(),
                &mut budget,
                &cancel,
            ),
            Err(ModelKeyError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        );
        assert!(budget.storage > before);
        let spent = budget.storage;
        cancel.cancel(filament_exact::CancelCause::Requested);
        budget.storage_limit = spent;
        assert_eq!(
            pending_schedule_bytes(
                &schedule,
                &random,
                Typing::none(),
                IdentityLimits::default(),
                &mut budget,
                &cancel,
            ),
            Err(ModelKeyError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        );
        assert_eq!(budget.storage, spent);
    }

    #[test]
    #[trace("TC-471", "FR-120-AC-4")]
    fn denied_model_projection_growth_leaves_actual_buffers_empty() {
        let cancel = Cancel::new();
        let mut budget = Admission {
            work_limit: u64::MAX,
            ..Admission::default()
        };
        let scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Existing(&mut budget),
            &cancel,
        );
        let mut sink = Bounded::new(&scope);
        assert_eq!(sink.begin_object(), Err(ModelKeyError::Denied));
        assert_eq!(sink.stack.capacity(), 0);
        let mut output = Vec::new();
        assert_eq!(scope.append(&mut output, b"x"), Err(ModelKeyError::Denied));
        assert_eq!(output.capacity(), 0);
        drop(sink);
        drop(scope);
        assert_eq!(budget.storage, 0);

        let mut budget = Admission {
            storage_limit: usize::MAX,
            work_limit: u64::MAX,
            ..Admission::default()
        };
        let scope = Scope::admitted(
            IdentityLimits { input_bytes: 0 },
            AdmittedBudget::Existing(&mut budget),
            &cancel,
        );
        let mut sink = Bounded::new(&scope);
        assert!(matches!(
            sink.begin_object(),
            Err(ModelKeyError::Encoding(EncodingRefusal::Limit(_)))
        ));
        assert_eq!(sink.stack.capacity(), 0);
        drop(sink);
        drop(scope);
        assert_eq!(budget.storage, 0);
    }

    #[test]
    #[trace("TC-471", "FR-120-AC-4")]
    fn integer_representation_denial_precedes_decimal_work_and_storage() {
        let integer = "987654321098765432109876543210987654321098765432109876543210"
            .parse::<Integer>()
            .unwrap();
        let cancel = Cancel::new();
        let mut budget = Admission {
            storage_limit: usize::MAX,
            work_limit: u64::MAX,
            deny_integer: true,
            ..Admission::default()
        };
        let scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Existing(&mut budget),
            &cancel,
        );
        assert_eq!(
            scope.decimal(&integer, usize::MAX, 0),
            Err(ModelKeyError::Denied)
        );
        drop(scope);
        assert_eq!(budget.integers, 1);
        assert_eq!(budget.storage, 0);
        assert_eq!(budget.work, 0);
    }

    #[test]
    #[trace("TC-471", "FR-120-AC-4")]
    fn borrowed_node_comparison_denies_and_cancels_inside_actual_path_traversal() {
        use filament_exact::{NodeKey, PathSegment};
        let node = |tail: &str| {
            let mut key =
                NodeKey::new("fixture", vec![PathSegment::Text(tail.to_owned())], 0).unwrap();
            for _ in 0..128 {
                key = NodeKey::new("fixture", vec![PathSegment::Node(key)], 0).unwrap();
            }
            key
        };
        let left = node("left");
        let equal = node("left");
        let other = node("right");
        let cancel = Cancel::new();
        let mut budget = Admission {
            storage_limit: usize::MAX,
            work_limit: u64::MAX,
            ..Admission::default()
        };
        let scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Existing(&mut budget),
            &cancel,
        );
        assert_eq!(scope.node_equal(&left, &equal), Ok(true));
        assert_eq!(scope.node_equal(&left, &other), Ok(false));
        drop(scope);
        assert!(budget.storage > 0);
        let mut budget = Admission {
            storage_limit: usize::MAX,
            work_limit: u64::MAX,
            cancel_after_storage: Some(cancel.clone()),
            ..Admission::default()
        };
        let scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Existing(&mut budget),
            &cancel,
        );
        assert_eq!(
            scope.node_equal(&left, &equal),
            Err(ModelKeyError::Cancelled(
                filament_exact::CancelCause::Requested
            ))
        );
        drop(scope);
        assert!(budget.storage > 0);
    }

    #[test]
    #[trace("TC-729", "FR-259-AC-3")]
    fn real_deep_value_projection_uses_admitted_heap_frames_and_complete_writer() {
        const DEPTH: usize = 100_000;
        let mut value = Value::Integer(Integer::from(42_i64));
        let mut value_type = filament_exact::ValueType::Integer;
        for _ in 0..DEPTH {
            value = filament_exact::OptionValue::from_admitted(value_type.clone(), Some(value));
            value_type = filament_exact::ValueType::option(value_type);
        }
        // Kernel construction and the final owned-handle drops stay here.
        // Each worker only drops a shallow clone while this root remains held.
        let encode = |stack| {
            let source = value.clone();
            std::thread::Builder::new()
                .stack_size(stack)
                .spawn(move || value_for_test(&source, Typing::none()).expect("real value encodes"))
                .unwrap()
                .join()
                .unwrap()
        };
        let constrained = encode(512 * 1024);
        let control = encode(8 * 1024 * 1024);
        let mut expected = r#"{"type":"option","value":"#.repeat(DEPTH);
        expected.push_str(r#"{"type":"integer","value":"42"}"#);
        expected.push_str(&"}".repeat(DEPTH));
        assert_eq!(
            constrained,
            expected.as_bytes(),
            "independent literal canonical value oracle"
        );
        assert_eq!(
            constrained, control,
            "thread stack size must not change the actual Value projection"
        );

        for cancelled in [false, true] {
            let source = value.clone();
            let (error, depth, integers, storage) = std::thread::Builder::new()
                .stack_size(512 * 1024)
                .spawn(move || {
                    let cancel = Cancel::new();
                    let mut budget = Admission {
                        storage_limit: usize::MAX,
                        work_limit: u64::MAX,
                        deny_integer: !cancelled,
                        cancel_on_integer: cancelled.then(|| cancel.clone()),
                        ..Admission::default()
                    };
                    let scope = Scope::admitted(
                        IdentityLimits::default(),
                        AdmittedBudget::Existing(&mut budget),
                        &cancel,
                    );
                    let mut sink = Bounded::new(&scope);
                    let error =
                        projection::project_value(&mut sink, &source, Typing::none(), None, false)
                            .expect_err("inner scalar admission stops the real deep traversal");
                    let depth = sink.stack.len();
                    assert!(
                        sink.nodes.is_empty(),
                        "deepest integer was denied before retained scalar construction"
                    );
                    drop(sink);
                    drop(scope);
                    (error, depth, budget.integers, budget.storage)
                })
                .unwrap()
                .join()
                .unwrap();
            assert_eq!(
                depth,
                DEPTH + 1,
                "all option objects and the integer leaf object are open at inner scalar admission"
            );
            assert_eq!(integers, 1);
            assert!(storage > 0);
            assert_eq!(
                error,
                if cancelled {
                    ModelKeyError::Cancelled(filament_exact::CancelCause::Deadline)
                } else {
                    ModelKeyError::Denied
                }
            );
        }
        drop(value);
        drop(value_type);
    }

    #[test]
    #[trace("TC-471", "FR-120-AC-4")]
    fn complete_canonical_container_reservation_preserves_caller_denial() {
        fn events(writer: &mut Writer<'_, Output<'_, '_>>) -> Result<(), Error> {
            writer.begin_object()?;
            writer.name("items")?;
            writer.begin_array()?;
            writer.null()?;
            writer.end_array()?;
            writer.end_object()
        }
        let cancel = Cancel::new();
        let mut denied = Admission {
            work_limit: u64::MAX,
            ..Admission::default()
        };
        let scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Existing(&mut denied),
            &cancel,
        );
        assert_eq!(
            scope.canonical(events),
            Err(ModelKeyError::Denied),
            "the complete writer must ask before retaining its object frame"
        );
        assert!(
            scope.refused.borrow().is_none(),
            "the scoped writer denial must be consumed"
        );
        drop(scope);
        assert_eq!(denied.storage, 0);
        let mut admitted = Admission {
            storage_limit: usize::MAX,
            work_limit: u64::MAX,
            ..Admission::default()
        };
        let scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Existing(&mut admitted),
            &cancel,
        );
        assert_eq!(scope.canonical(events).unwrap(), br#"{"items":[null]}"#);
    }
    /// Component control of the original native read/restore bridge, not full B6 activation.
    #[trace("FR-120-AC-42")]
    #[test]
    fn native_malformed_read_keeps_original_post_read_cancellation_precedence() {
        let cancel = Cancel::new();
        let mut budget = admitted();
        let result = with_reservation(
            IdentityLimits::default(),
            &mut budget,
            &cancel,
            |reservation| {
                let original = filament_canonical::read_with_reservation(b"{", 100, reservation);
                assert!(matches!(
                    &original,
                    Err(filament_canonical::ReadError::Malformed { .. })
                ));
                cancel.cancel(filament_exact::CancelCause::Requested);
                original
            },
        );
        assert!(
            matches!(
                result,
                Err(ModelKeyError::Cancelled(
                    filament_exact::CancelCause::Requested
                ))
            ),
            "ordinary malformed-versus-cancellation precedence is unchanged"
        );
    }

    #[trace("FR-120-AC-42")]
    #[test]
    fn native_reservation_denial_precedes_later_cancellation_at_restore_bridge() {
        let cancel = Cancel::new();
        let mut budget = Admission {
            storage_limit: 0,
            ..admitted()
        };
        let result = with_reservation(
            IdentityLimits::default(),
            &mut budget,
            &cancel,
            |reservation| {
                let original = filament_canonical::read_with_reservation(b"[]", 100, reservation);
                assert!(matches!(
                    &original,
                    Err(filament_canonical::ReadError::ReservationDenied { .. })
                ));
                cancel.cancel(filament_exact::CancelCause::Deadline);
                original
            },
        );
        assert!(matches!(result, Err(ModelKeyError::Denied)));
        assert_eq!(budget.storage, 0);
    }

    #[trace("FR-120-AC-42")]
    #[test]
    fn successful_native_read_keeps_original_post_success_cancellation_poll() {
        let cancel = Cancel::new();
        let mut budget = admitted();
        let result = with_reservation(
            IdentityLimits::default(),
            &mut budget,
            &cancel,
            |reservation| {
                let original = filament_canonical::read_with_reservation(b"true", 100, reservation);
                assert!(original.is_ok());
                cancel.cancel(filament_exact::CancelCause::Requested);
                original
            },
        );
        assert!(matches!(
            result,
            Err(ModelKeyError::Cancelled(
                filament_exact::CancelCause::Requested
            ))
        ));
    }
    /// Records calls at the real writer boundary; no replacement encoder.
    struct ResultAdmission {
        physical: Admission,
        emitted: usize,
        limit: usize,
        events: Vec<(&'static str, usize)>,
        cancel_on_denial: Option<Cancel>,
    }
    impl ResultAdmission {
        fn new(limit: usize) -> Self {
            Self {
                physical: admitted(),
                emitted: 0,
                limit,
                events: Vec::new(),
                cancel_on_denial: None,
            }
        }
    }
    impl Reservation for ResultAdmission {
        fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.events.push(("physical", bytes));
            self.physical.reserve(bytes)
        }
    }
    impl IntegerDecimalBudget for ResultAdmission {
        fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
            self.physical.work(units)
        }
    }
    impl ModelKeyBudget for ResultAdmission {
        fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
            self.physical.integer(value)
        }
    }
    impl ModelKeyResultBudget for ResultAdmission {
        fn emitted_key_bytes(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
            self.events.push(("emitted", bytes));
            let next = self.emitted.checked_add(bytes).ok_or(ReservationDenied)?;
            if next > self.limit {
                if let Some(cancel) = &self.cancel_on_denial {
                    cancel.cancel(filament_exact::CancelCause::Requested);
                }
                return Err(ReservationDenied);
            }
            self.emitted = next;
            Ok(())
        }
    }

    #[trace("FR-120-AC-42")]
    #[test]
    fn emitted_ready_chunks_are_admitted_before_growth_and_spare_capacity_copy() {
        for spare in [false, true] {
            for limit in [0, 1, 2, 3] {
                let cancel = Cancel::new();
                let mut budget = ResultAdmission::new(limit);
                let mut bytes = if spare {
                    Vec::with_capacity(8)
                } else {
                    Vec::new()
                };
                let scope = Scope::admitted(
                    IdentityLimits::default(),
                    AdmittedBudget::Emitted(&mut budget),
                    &cancel,
                );
                let result = scope.append_using(&mut bytes, b"ok", OutputPurpose::Final);
                drop(scope);
                if limit < 2 {
                    assert_eq!(result, Err(ModelKeyError::Denied));
                    assert!(
                        bytes.is_empty(),
                        "denial leaves the actual output unwritten"
                    );
                    assert_eq!(budget.emitted, 0);
                    assert_eq!(budget.events, [("emitted", 2)]);
                } else {
                    assert_eq!(result, Ok(()));
                    assert_eq!(bytes, b"ok");
                    assert_eq!(budget.emitted, 2);
                    if spare {
                        assert_eq!(budget.events, [("emitted", 2)]);
                        assert_eq!(budget.physical.storage, 0);
                    } else {
                        assert_eq!(budget.events, [("emitted", 2), ("physical", 2)]);
                        assert_eq!(budget.physical.storage, 2);
                    }
                }
                assert_eq!(budget.physical.work, 2, "original copy work stays separate");
            }
        }
    }

    #[trace("FR-120-AC-42")]
    #[test]
    fn temporary_sort_and_nested_keys_never_invoke_final_result_admission() {
        fn project<'s, 'a>(scope: &'s Scope<'a>) -> Bounded<'s, 'a> {
            let mut sink = Bounded::new(scope);
            ValueSink::begin_array(&mut sink, ArrayOrder::CanonicalBytes).unwrap();
            sink.scalar(Scalar::Boolean(true)).unwrap();
            sink.scalar(Scalar::Boolean(false)).unwrap();
            sink.scalar(Scalar::Declaration(super::super::DeclarationRecord {
                package: "fixture",
                node: "Thing",
            }))
            .unwrap();
            ValueSink::end_array(&mut sink).unwrap();
            sink
        }
        let cancel = Cancel::new();
        let mut ordinary = admitted();
        let ordinary_scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Existing(&mut ordinary),
            &cancel,
        );
        let expected = project(&ordinary_scope).finish_bytes().unwrap();
        drop(ordinary_scope);
        let mut emitted = ResultAdmission::new(expected.len());
        let emitted_scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Emitted(&mut emitted),
            &cancel,
        );
        let sink = project(&emitted_scope);
        assert_eq!(sink.finish_bytes().unwrap(), expected);
        let actual = sink.finish_bytes_using(OutputPurpose::Final).unwrap();
        drop(sink);
        drop(emitted_scope);
        assert_eq!(actual, expected);
        assert_eq!(
            emitted.emitted,
            actual.len(),
            "only final chunks were admitted"
        );
        assert!(
            emitted.physical.storage > actual.len(),
            "scratch retains its physical policy"
        );
    }

    #[trace("FR-120-AC-42")]
    #[test]
    fn temporary_output_preserves_working_capacity_quota_and_emitted_first_denial() {
        let cancel = Cancel::new();
        let mut physical = ResultAdmission::new(usize::MAX);
        physical.physical.storage_limit = 0;
        let scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Emitted(&mut physical),
            &cancel,
        );
        let mut temporary = Vec::new();
        assert_eq!(
            scope.append(&mut temporary, b"true"),
            Err(ModelKeyError::Denied)
        );
        drop(scope);
        assert!(temporary.is_empty());
        assert_eq!(physical.emitted, 0);
        assert_eq!(physical.events, [("physical", 4)]);
        let mut emitted = ResultAdmission::new(0);
        emitted.physical.work = 7;
        emitted.cancel_on_denial = Some(cancel.clone());
        let scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Emitted(&mut emitted),
            &cancel,
        );
        assert_eq!(
            scope.canonical_using(OutputPurpose::Final, false, |writer| writer.bool(true)),
            Err(ModelKeyError::Denied),
            "original callback refusal precedes its later cancellation"
        );
        drop(scope);
        assert_eq!(cancel.cause(), Some(filament_exact::CancelCause::Requested));
        assert_eq!(
            cancel.tripped(),
            None,
            "the first denial returns without a later cancellation poll"
        );
        assert_eq!(emitted.emitted, 0);
        assert!(
            emitted.physical.work > 7,
            "the actual preconsumed prefix survives"
        );
        let refused = emitted
            .events
            .iter()
            .position(|(kind, _)| *kind == "emitted")
            .unwrap();
        assert_eq!(
            refused + 1,
            emitted.events.len(),
            "no physical action follows denial"
        );
    }
    #[trace("FR-120-AC-42")]
    #[test]
    fn native_writer_semantic_failure_keeps_original_cancellation_precedence() {
        let cancel = Cancel::new();
        let mut budget = admitted();
        let scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Existing(&mut budget),
            &cancel,
        );
        let result = scope.canonical(|writer| {
            writer.begin_array()?;
            let original = writer.end_object();
            assert!(
                original.is_err(),
                "the real writer rejects a mismatched close"
            );
            cancel.cancel(filament_exact::CancelCause::Deadline);
            original
        });
        assert_eq!(
            result,
            Err(ModelKeyError::Cancelled(
                filament_exact::CancelCause::Deadline
            ))
        );
    }
    /// Adverse component input reaches the SAME write_arena Unsupported arm;
    /// no native error record or model state is manufactured.
    #[trace("FR-120-AC-42")]
    #[test]
    fn latched_writer_unsupported_keeps_original_cancellation_precedence() {
        let cancel = Cancel::new();
        let mut budget = admitted();
        let scope = Scope::admitted(
            IdentityLimits::default(),
            AdmittedBudget::Existing(&mut budget),
            &cancel,
        );
        let result = scope.canonical(|writer| {
            let original = write_arena(&scope, &[], 0, writer);
            assert!(matches!(
                scope.refused.borrow().as_ref(),
                Some(ModelKeyError::Unsupported("arena node"))
            ));
            cancel.cancel(filament_exact::CancelCause::Requested);
            original
        });
        assert_eq!(
            result,
            Err(ModelKeyError::Cancelled(
                filament_exact::CancelCause::Requested
            ))
        );
    }
}

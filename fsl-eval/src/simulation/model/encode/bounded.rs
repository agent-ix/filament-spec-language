// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bounded identity encoding for the shared borrowed model projection. Output
//! size is limited by the identity ceiling, allocations are fallible, and
//! loops observe cancellation.

use std::cell::RefCell;
use std::collections::BTreeMap;
use std::sync::Arc;

use filament_canonical::{CanonicalValue, Encode, Error, Limits, NodeRef, Sink, Writer};
use filament_checked::key::DeclarationKey;
use filament_exact::{DecimalText, Integer, NodeKey, StorageLease, Value, VariantId};
use filament_semantic_value::declaration::{CompositeDeclaration, TypeEnvironment};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval_kernel::row_view::RowRef;
use fsl_foundation::Setting;
use fsl_semantics::model::state::{ModelState, StateField, StateModel, StateObject};
use ix_trace_rs::implements;

use super::super::key_budget::{KeyAdmission, KeyBounds, KeyRoute};
use super::super::ModelKeyError;
use super::projection::{self, ArrayOrder, Scalar, StructuralSink, ValueSink};
use super::{Enc, Typing};
use fsl_foundation::diagnostic::EncodingRefusal;

mod admission;
mod post_key;
pub use post_key::{NativeKeyProjection, NativePostKeyOutcome};
mod prepared;
pub use prepared::ModelKeyEncoder;
use prepared::{FragmentKey, Fragments, OrderBytes};

struct Scope<'a> {
    admission: KeyAdmission<'a>,
    identity: IdentityLimits,
    refused: RefCell<Option<ModelKeyError>>,
    fund: Option<&'a dyn Fn(usize) -> Result<(), ModelKeyError>>,
}

impl<'a> Scope<'a> {
    fn admitted(identity: IdentityLimits, ctx: &impl KeyRoute<'a>) -> Self {
        Self::over(identity, KeyAdmission::new(ctx))
    }

    fn over(identity: IdentityLimits, admission: KeyAdmission<'a>) -> Self {
        Self {
            admission,
            identity,
            refused: RefCell::new(None),
            fund: None,
        }
    }

    fn poll(&self) -> Result<(), ModelKeyError> {
        self.admission.poll()
    }

    fn fund(&self, bytes: usize) -> Result<(), ModelKeyError> {
        self.fund.map_or(Ok(()), |fund| fund(bytes))
    }

    /// Grow collection buffers amortized across the projection.
    #[implements("FR-226-AC-13")]
    fn reserve<T>(&self, values: &mut Vec<T>, extra: usize) -> Result<(), ModelKeyError> {
        self.reserve_with(values, extra, |_| Ok(()))
    }

    fn reserve_with<T>(
        &self,
        values: &mut Vec<T>,
        extra: usize,
        provision: impl FnOnce(usize) -> Result<(), ModelKeyError>,
    ) -> Result<(), ModelKeyError> {
        if self.fund.is_some() {
            let needed = values
                .len()
                .checked_add(extra)
                .ok_or(ModelKeyError::SizeOverflow)?;
            if needed <= values.capacity() {
                return Ok(());
            }
            let target = needed.max(values.capacity().saturating_mul(2)).max(4);
            // The projection already holds a charge for the old backing.
            let requested = target
                .checked_mul(std::mem::size_of::<T>())
                .ok_or(ModelKeyError::SizeOverflow)?;
            self.fund(requested)?;
            provision(requested)?;
            return values
                .try_reserve_exact(target - values.len())
                .map_err(|_| EncodingRefusal::Allocation { requested }.into());
        }
        if values.try_reserve(extra).is_ok() {
            return Ok(());
        }
        // A larger capacity can fail even when the requested entries fit.
        // Keep the same exact reservation and typed error in that case.
        self.admission.grow(values, extra)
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
        self.bytes(
            output
                .len()
                .checked_add(bytes.len())
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        self.poll()?;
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
        self.canonical_using(false, encode)
    }

    #[implements("FR-120-AC-42", "FR-226-AC-13")]
    fn canonical_using(
        &self,
        ordered: bool,
        encode: impl FnOnce(&mut Writer<'_, Output<'_, '_>>) -> Result<(), Error>,
    ) -> Result<Vec<u8>, ModelKeyError> {
        let mut output = Output {
            scope: self,
            bytes: Vec::new(),
        };
        self.canonical_to(&mut output, ordered, encode)?;
        Ok(output.bytes)
    }

    /// Finish the canonical document in a caller-owned sink under this scope.
    #[implements("FR-120-AC-42", "FR-226-AC-13")]
    fn canonical_to<S: Sink + ?Sized>(
        &self,
        output: &mut S,
        ordered: bool,
        encode: impl FnOnce(&mut Writer<'_, S>) -> Result<(), Error>,
    ) -> Result<(), ModelKeyError> {
        struct Funding<'s, 'a>(&'s Scope<'a>);
        impl filament_canonical::Reservation for Funding<'_, '_> {
            fn reserve(
                &mut self,
                bytes: usize,
            ) -> Result<(), filament_canonical::ReservationDenied> {
                self.0.fund(bytes).map_err(|error| {
                    self.0.refuse(error);
                    filament_canonical::ReservationDenied
                })
            }
        }
        let mut reservation = Funding(self);
        let mut writer = if ordered {
            Writer::in_order_with_reservation(
                output,
                Limits::new(self.identity.input_bytes),
                &mut reservation,
            )
        } else if self.fund.is_some() {
            Writer::with_reservation(
                output,
                Limits::new(self.identity.input_bytes),
                &mut reservation,
            )
        } else {
            Writer::new(output, Limits::new(self.identity.input_bytes))
        };
        let result = encode(&mut writer).and_then(|()| writer.finish().map(|_| ()));
        self.encoding_result(result, ordered)
    }

    /// The canonical decimal spelling of `value`, which must leave room for
    /// `offset` bytes already produced under the identity ceiling.
    fn decimal(&self, value: &Integer, offset: usize) -> Result<DecimalText, ModelKeyError> {
        if self.fund.is_some() {
            // The conversion keeps decimal u32 chunks beside the output.
            let digits = usize::try_from(value.magnitude_bits().div_ceil(3))
                .unwrap_or(usize::MAX)
                .saturating_add(2);
            let chunks = digits.div_ceil(9).saturating_mul(2).max(4);
            self.fund(digits.saturating_add(chunks.saturating_mul(4)))?;
        }
        let text = value.to_decimal_text(self.admission.bounds(), self.admission.storage())?;
        let actual = u128::try_from(text.len())
            .ok()
            .and_then(|length| length.checked_add(offset as u128))
            .ok_or(ModelKeyError::SizeOverflow)?;
        if actual > u128::from(self.identity.input_bytes) {
            return Err(ModelKeyError::Encoding(EncodingRefusal::Limit(
                fsl_foundation::diagnostic::LimitExceeded::new(
                    Setting::IdentityInputBytes,
                    self.identity.input_bytes,
                    actual,
                ),
            )));
        }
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
                    .poll()
                    .map_err(|error| self.scope.refuse(error))?;
                self.bytes = self
                    .bytes
                    .checked_add(bytes.len())
                    .ok_or_else(|| self.scope.refuse(ModelKeyError::SizeOverflow))?;
                Ok(())
            }
        }
        self.poll()?;
        let mut count = Count {
            scope: self,
            bytes: 0,
        };
        self.canonical_to(&mut count, false, |writer| writer.string(source))?;
        Ok(count.bytes)
    }

    #[implements("FR-226-AC-13")]
    fn node_equal(&self, left: &NodeKey, right: &NodeKey) -> Result<bool, ModelKeyError> {
        use filament_exact::{NodeKeyView, PathSegmentView};
        let head = |left: NodeKeyView<'_>, right: NodeKeyView<'_>| -> Result<bool, ModelKeyError> {
            self.poll()?;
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
            self.poll()?;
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

    /// Record the first failure and unwind the canonical writer, which can
    /// only be refused through its reservation.
    #[implements("FR-226-AC-13")]
    fn refuse(&self, error: ModelKeyError) -> Error {
        self.refused.borrow_mut().get_or_insert(error);
        Error::ReservationDenied { requested: 0 }
    }
}

struct Output<'s, 'a> {
    scope: &'s Scope<'a>,
    bytes: Vec<u8>,
}

struct LeasedOutput<'s, 'a> {
    output: Output<'s, 'a>,
    lease: StorageLease,
}

impl Sink for LeasedOutput<'_, '_> {
    fn write_bytes(&mut self, input: &[u8]) -> Result<(), Error> {
        let Output { scope, bytes } = &mut self.output;
        let mut write = || -> Result<(), ModelKeyError> {
            scope.bytes(
                bytes
                    .len()
                    .checked_add(input.len())
                    .ok_or(ModelKeyError::SizeOverflow)?,
            )?;
            scope.poll()?;
            let old = self.lease.bytes();
            scope.reserve_with(bytes, input.len(), |new| {
                self.lease
                    .resize(old.saturating_add(filament_exact::length_amount(new)))?;
                Ok(())
            })?;
            self.lease
                .resize(filament_exact::length_amount(bytes.capacity()))?;
            bytes.extend_from_slice(input);
            Ok(())
        };
        write().map_err(|error| scope.refuse(error))
    }
}
impl Sink for Output<'_, '_> {
    #[implements("FR-120-AC-42")]
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.scope
            .append(&mut self.bytes, bytes)
            .map_err(|error| self.scope.refuse(error))
    }
}

enum Emit {
    Node(usize),
    Name(&'static str),
    EndObject,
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
    let refuse = |error| scope.refuse(error);
    let unsupported = |what| scope.refuse(ModelKeyError::Unsupported(what));
    let mut pending = Vec::new();
    let mut ordered_members: Vec<&ArenaMember> = Vec::new();
    scope.reserve(&mut pending, 1).map_err(refuse)?;
    pending.push(Emit::Node(root));
    let mut work = 0_u64;
    while let Some(event) = pending.pop() {
        if work % 256 == 0 {
            scope.poll().map_err(refuse)?;
        }
        work = work.saturating_add(1);
        match event {
            Emit::Name(name) => writer.name(name)?,
            Emit::EndArray => writer.end_array()?,
            Emit::EndObject => writer.end_object()?,
            Emit::Node(index) => {
                let node = nodes.get(index).ok_or_else(|| unsupported("arena node"))?;
                match node {
                    ArenaNode::Null => writer.null()?,
                    ArenaNode::Boolean(value) => writer.bool(*value)?,
                    ArenaNode::Text(text) => writer.string(text)?,
                    ArenaNode::Prepared(value) => writer.canonical_value(value)?,
                    ArenaNode::Ordinal { value, .. } => writer.integer(i128::from(*value))?,
                    ArenaNode::Object(members) => {
                        writer.begin_object()?;
                        let extra = members
                            .len()
                            .checked_mul(2)
                            .and_then(|count| count.checked_add(1))
                            .ok_or_else(|| scope.refuse(ModelKeyError::SizeOverflow))?;
                        scope.reserve(&mut pending, extra).map_err(refuse)?;
                        pending.push(Emit::EndObject);
                        if ordered {
                            ordered_members.clear();
                            scope
                                .reserve(&mut ordered_members, members.len())
                                .map_err(refuse)?;
                            ordered_members.extend(members);
                            // Only original static projection member names are
                            // ordered here. UTF-16 iteration is allocation free.
                            for at in 1..ordered_members.len() {
                                let mut next = at;
                                while next > 0 {
                                    if work % 256 == 0 {
                                        scope.poll().map_err(refuse)?;
                                    }
                                    work = work.saturating_add(1);
                                    let left = ordered_members[next - 1]
                                        .name
                                        .ok_or_else(|| unsupported("object member"))?;
                                    let right = ordered_members[next]
                                        .name
                                        .ok_or_else(|| unsupported("object member"))?;
                                    if !left.encode_utf16().cmp(right.encode_utf16()).is_gt() {
                                        break;
                                    }
                                    ordered_members.swap(next - 1, next);
                                    next -= 1;
                                }
                            }
                            for member in ordered_members.iter().rev() {
                                pending.push(Emit::Node(member.node));
                                pending.push(Emit::Name(
                                    member.name.ok_or_else(|| unsupported("object member"))?,
                                ));
                            }
                        } else {
                            for member in members.iter().rev() {
                                pending.push(Emit::Node(member.node));
                                pending.push(Emit::Name(
                                    member.name.ok_or_else(|| unsupported("object member"))?,
                                ));
                            }
                        }
                    }
                    ArenaNode::Array(members) => {
                        writer.begin_array()?;
                        let extra = members
                            .len()
                            .checked_add(1)
                            .ok_or_else(|| scope.refuse(ModelKeyError::SizeOverflow))?;
                        scope.reserve(&mut pending, extra).map_err(refuse)?;
                        pending.push(Emit::EndArray);
                        pending.extend(members.iter().rev().map(|member| Emit::Node(member.node)));
                    }
                }
            }
        }
    }
    scope.poll().map_err(refuse)
}

enum ArenaNode {
    Null,
    Boolean(bool),
    Text(String),
    Prepared(Arc<CanonicalValue>),
    Ordinal { value: u64 },
    Object(Vec<ArenaMember>),
    Array(Vec<ArenaMember>),
}
struct ArenaMember {
    name: Option<&'static str>,
    node: usize,
    order_bytes: Option<OrderBytes>,
}
struct Frame {
    members: Vec<ArenaMember>,
    object: bool,
    order: ArrayOrder,
    name: Option<&'static str>,
}
pub(super) struct Bounded<'s, 'a> {
    scope: &'s Scope<'a>,
    fragments: Option<&'s RefCell<Fragments>>,
    stack: Vec<Frame>,
    nodes: Vec<ArenaNode>,
    root: Option<usize>,
    produced: usize,
}
impl<'s, 'a> Bounded<'s, 'a> {
    pub(in crate::simulation::model::encode) fn fund_bytes(
        &self,
        bytes: usize,
    ) -> Result<(), ModelKeyError> {
        self.scope.fund(bytes)
    }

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
    fn encode_node(&self, node: usize) -> Result<Vec<u8>, ModelKeyError> {
        self.scope.canonical_using(true, |writer| {
            write_arena_using(self.scope, &self.nodes, node, writer, true)
        })
    }
    #[implements("FR-120-AC-42")]
    fn finish_bytes(&self) -> Result<Vec<u8>, ModelKeyError> {
        let root = self
            .root
            .ok_or(ModelKeyError::Unsupported("identity root"))?;
        self.scope.canonical_using(false, |writer| {
            write_arena(self.scope, &self.nodes, root, writer)
        })
    }
    #[implements("FR-226-AC-13")]
    fn store(&mut self, node: ArenaNode) -> Result<(), ModelKeyError> {
        self.scope.reserve(&mut self.nodes, 1)?;
        let identity = self.nodes.len();
        self.nodes.push(node);
        self.push(identity)
    }
    fn ordering_node(
        &self,
        order: ArrayOrder,
        node: usize,
    ) -> Result<Option<usize>, ModelKeyError> {
        match order {
            ArrayOrder::Retained => Ok(None),
            ArrayOrder::CanonicalBytes => Ok(Some(node)),
            ArrayOrder::MapKeys => {
                let Some(ArenaNode::Object(members)) = self.nodes.get(node) else {
                    return Err(ModelKeyError::Unsupported("map entry shape"));
                };
                for member in members {
                    self.scope.poll()?;
                    if member.name == Some("key") {
                        return Ok(Some(member.node));
                    }
                }
                Err(ModelKeyError::Unsupported("map entry key"))
            }
        }
    }

    #[implements("FR-226-AC-13")]
    #[implements("FR-120-AC-42")]
    fn push(&mut self, node: usize) -> Result<(), ModelKeyError> {
        let Some(frame) = self.stack.last() else {
            self.root = Some(node);
            return Ok(());
        };
        let key = self.ordering_node(frame.order, node)?;
        // A single member needs no comparison. Materialize its sort key
        // only if a second member arrives, before projecting that member's key.
        let first_key = match (key, frame.members.as_slice()) {
            (Some(_), [first]) => self
                .ordering_node(frame.order, first.node)?
                .map(|first| self.order_bytes(first))
                .transpose()?,
            _ => None,
        };
        let order_bytes = key
            .filter(|_| !frame.members.is_empty())
            .map(|key| self.order_bytes(key))
            .transpose()?;
        let frame = self
            .stack
            .last_mut()
            .ok_or(ModelKeyError::Unsupported("container protocol"))?;
        if let (Some(first), Some(first_key)) = (frame.members.first_mut(), first_key) {
            first.order_bytes = Some(first_key);
        }
        self.scope.reserve(&mut frame.members, 1)?;
        frame.members.push(ArenaMember {
            name: frame.name.take(),
            node,
            order_bytes,
        });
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
        self.scope.poll()?;
        self.scope.reserve(&mut self.stack, 1)?;
        self.stack.push(Frame {
            members: Vec::new(),
            object,
            order,
            name: None,
        });
        Ok(())
    }
    #[implements("FR-120-AC-42")]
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
                    self.scope.poll()?;
                    if !left.cmp(right).is_gt() {
                        break;
                    }
                    self.scope.poll()?;
                    frame.members.swap(next - 1, next);
                    next -= 1;
                }
            }
            for member in &mut frame.members {
                member.order_bytes = None;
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
        let (_, offset) = self.available()?;
        let text = self.scope.decimal(
            value,
            offset.checked_add(2).ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        self.text(&text)
    }

    pub(in crate::simulation::model::encode) fn formatted(
        &mut self,
        source: impl std::fmt::Display,
    ) -> Result<(), ModelKeyError> {
        use std::fmt::Write;
        struct Count<'s, 'a> {
            scope: &'s Scope<'a>,
            bytes: usize,
            error: Option<ModelKeyError>,
        }
        impl std::fmt::Write for Count<'_, '_> {
            fn write_str(&mut self, text: &str) -> std::fmt::Result {
                self.scope.poll().map_err(|error| {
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
        self.scope.poll()?;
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
        self.scope.poll()?;
        let mut text = String::new();
        if !source.is_empty() {
            self.scope.fund(source.len())?;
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
        self.scope.poll()
    }
    fn begin_object(&mut self) -> Result<(), Self::Error> {
        StructuralSink::begin_object(self)
    }
    fn name(&mut self, name: &'static str) -> Result<(), Self::Error> {
        StructuralSink::name(self, name)
    }
    fn ordinal(&mut self, ordinal: u64) -> Result<(), Self::Error> {
        let (_, offset) = self.available()?;
        let text = self.scope.decimal(&Integer::from(ordinal), offset)?;
        self.separator()?;
        self.charge(text.len())?;
        self.store(ArenaNode::Ordinal { value: ordinal })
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
        if self.prepared(FragmentKey::EmptyMap, |nested| {
            projection::project_empty_map(nested)
        })? {
            return Ok(());
        }
        projection::project_empty_map(self)
    }
    #[implements("FR-120-AC-42")]
    fn reference(&mut self, value: &filament_exact::ObjectReference) -> Result<(), Self::Error> {
        self.scope.poll()?;
        projection::project_reference(self, value)
    }
    #[implements("FR-226-AC-13")]
    fn pending<T>(&mut self, stack: &mut Vec<T>, task: T) -> Result<(), Self::Error> {
        self.scope.poll()?;
        self.scope.reserve(stack, 1)?;
        stack.push(task);
        Ok(())
    }
    fn visit(&mut self) -> Result<(), Self::Error> {
        self.scope.poll()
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
                self.scope.poll()?;
                self.formatted(Hex(bits, digits))
            }
            Scalar::Scale(value) => self.integer(&Integer::from(u64::from(value))),
            Scalar::Uuid(value) => {
                self.scope.poll()?;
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
                    self.scope.poll()?;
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
                self.scope.poll()?;
                let (effective, universe) = model
                    .reference_components(object_type)
                    .ok_or(ModelKeyError::Unsupported("unresolved object reference"))?;
                self.scope.poll()?;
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
            self.scope.poll()?;
            // The owner key clone only retains its Arc. No identity tree is copied.
            if self.scope.node_equal(&declared.key(), key)? {
                return Ok(Some(declared));
            }
        }
        Ok(None)
    }
    fn enum_member<'t>(
        &mut self,
        members: &'t filament_semantic_value::enumeration::EnumMemberIndex,
        value: &VariantId,
    ) -> Result<Option<&'t filament_semantic_value::enumeration::EnumValue>, Self::Error> {
        Ok(members.resolve(
            value,
            self.scope.admission.bounds(),
            self.scope.admission.storage(),
        )?)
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
        for (candidate, fields) in fields {
            self.scope.poll()?;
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
    ) -> Result<Option<projection::Field<'v>>, Self::Error> {
        for (candidate, value) in &object.fields {
            self.scope.poll()?;
            if self.scope.declaration_equal(candidate, key)? {
                return Ok(Some(projection::Field::Borrowed(value)));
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
        self.scope.poll()?;
        if value.magnitude_bits() > 64 {
            return Ok(None);
        }
        Ok(value.to_u64())
    }
}

/// Run canonical parsing under the original identity ceiling and cancellation scope.
#[implements("FR-120-AC-42")]
pub(crate) fn with_read<'k, T>(
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
    action: impl FnOnce() -> Result<T, filament_canonical::ReadError>,
) -> Result<Result<T, filament_canonical::ReadError>, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
    scope.poll()?;
    let result = action();
    scope.poll()?;
    Ok(result)
}

pub(crate) fn node_bytes<'k>(
    node: NodeRef<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
    scope.canonical(|writer| node.encode_into(writer))
}

/// Emit the same original clock-place projection through this existing scope;
/// no retained Enc tree or default String is constructed first.
#[implements("FR-196-AC-28", "FSpec-FR-725-AC-14")]
pub(crate) fn clock_place_bytes<'k>(
    object: &filament_exact::ObjectReference,
    field: &DeclarationKey,
    path: &[filament_checked::model::timed::ClockPlaceStep],
    slots: &[usize],
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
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
pub(crate) fn ordinary_clock_place_bytes<'k>(
    timed: &super::super::TimedSystem<'_, '_>,
    index: usize,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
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
pub(crate) fn value_bytes_with_envelope<'k>(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
    envelope: &impl ValueEnvelope,
) -> Result<Vec<u8>, ModelKeyError> {
    value_bytes_using(value, typing, identity, ctx, false, |scope, sink| {
        let root = sink
            .root
            .ok_or(ModelKeyError::Unsupported("identity root"))?;
        scope.canonical_using(true, |writer| {
            envelope.encode(
                writer,
                &ArenaValue {
                    scope,
                    nodes: &sink.nodes,
                    root,
                },
            )
        })
    })
}

#[implements("FR-120-AC-16")]
pub(crate) fn value_bytes<'k>(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<Vec<u8>, ModelKeyError> {
    value_bytes_normalized(value, typing, identity, ctx, false)
}

/// Project one typed value through the bounded arena and stream its canonical
/// bytes into the caller's already-owned sink. No intermediate owned `Enc`
/// tree or returned `Vec` is created.
pub(in crate::simulation::model) fn write_key_value_into<'k, S: Sink + ?Sized>(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
    sink: &mut S,
) -> Result<(), ModelKeyError> {
    // The canonical writer is one-shot scratch bounded by the existing input
    // limit. Retained/reusable projection and result-order buffers are admitted
    // at their actual growth sites; this ephemeral writer must not take the
    // shared storage lock for every tiny scalar scratch growth.
    let mut writer = Writer::new(sink, Limits::new(identity.input_bytes));
    let inline = match value {
        Value::Boolean(value) => Some(writer.bool(*value)),
        Value::Integer(value) => value
            .to_u64()
            .filter(|value| *value <= (1_u64 << 53))
            .map(|value| writer.integer(i128::from(value))),
        _ => None,
    };
    if let Some(result) = inline {
        result.map_err(|error| ModelKeyError::Encoding(EncodingRefusal::of(&error, identity)))?;
    } else {
        write_value_into(value, typing, identity, ctx, &mut writer)?;
    }
    writer
        .finish()
        .map(|_| ())
        .map_err(|error| ModelKeyError::Encoding(EncodingRefusal::of(&error, identity)))
}

/// The same native projection with its caller's original normalization mode.
/// Sort keys use the flag already selected by the retained projection recipe.
pub(super) fn value_bytes_normalized<'k>(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
    normalize_decimal: bool,
) -> Result<Vec<u8>, ModelKeyError> {
    value_bytes_using(
        value,
        typing,
        identity,
        ctx,
        normalize_decimal,
        |_, sink| sink.finish_bytes(),
    )
}

pub(super) fn projected_order_bytes<'k>(
    value: &Enc,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<Vec<u8>, ModelKeyError> {
    Scope::admitted(identity, ctx).canonical(|writer| value.encode_into(writer))
}

fn value_bytes_using<'k>(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
    normalize_decimal: bool,
    finish: impl FnOnce(&Scope<'_>, &Bounded<'_, '_>) -> Result<Vec<u8>, ModelKeyError>,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
    let mut sink = Bounded::new(&scope);
    projection::project_value(&mut sink, value, typing, None, normalize_decimal)?;
    scope.poll()?;
    finish(&scope, &sink)
}

pub(super) fn unit_text<'k>(
    unit: &filament_exact::UnitId,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<String, ModelKeyError> {
    projected_text(identity, ctx, |sink| projection::project_unit(sink, unit))
}

pub(super) fn declaration_text<'k>(
    declaration: super::DeclarationRecord<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<String, ModelKeyError> {
    projected_text(identity, ctx, |sink| {
        projection::project_declaration(sink, declaration)
    })
}

/// The original reference projection, retaining its funded canonical bytes
/// as UTF-8 without constructing a second identity representation.
#[implements("FR-226-AC-13")]
pub(in crate::simulation) fn reference_text<'k>(
    value: &filament_exact::ObjectReference,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<String, ModelKeyError> {
    projected_text(identity, ctx, |sink| {
        projection::project_reference(sink, value)
    })
}

/// The original typed native value projection for one argument's identity.
#[implements("FR-226-AC-13")]
pub(in crate::simulation) fn value_text<'k>(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<String, ModelKeyError> {
    projected_text(identity, ctx, |sink| {
        projection::project_value(sink, value, typing, None, false)
    })
}

/// Fund the original transition writer's caller-owned output and writer
/// storage. The native transition implementation retains its own validation
/// and embedding contract; this does not replace that original codec.
#[implements("FR-226-AC-13")]
pub(in crate::simulation) fn transition_bytes<'k>(
    transition: &filament_semantic_value::model_transition::ModelTransition,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
    scope.canonical(|writer| transition.encode_into(writer))
}

#[implements("FR-226-AC-13")]
fn projected_text<'k>(
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
    project: impl FnOnce(&mut Bounded<'_, '_>) -> Result<(), ModelKeyError>,
) -> Result<String, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
    project_text_in(&scope, project)
}

fn project_text_in(
    scope: &Scope<'_>,
    project: impl FnOnce(&mut Bounded<'_, '_>) -> Result<(), ModelKeyError>,
) -> Result<String, ModelKeyError> {
    let mut sink = Bounded::new(scope);
    project(&mut sink)?;
    scope.poll()?;
    let bytes = sink.finish_bytes()?;
    String::from_utf8(bytes).map_err(|_| ModelKeyError::Unsupported("canonical identity UTF-8"))
}

pub(in crate::simulation::model) fn funded_reference_text<'a>(
    value: &filament_exact::ObjectReference,
    identity: IdentityLimits,
    ctx: &'a crate::context::EvalContext<'_>,
    fund: &'a dyn Fn(usize) -> Result<(), ModelKeyError>,
) -> Result<String, ModelKeyError> {
    let owner = KeyBounds::new(ctx.bounds(), ctx.builder());
    let mut scope = Scope::admitted(identity, &owner);
    scope.fund = Some(fund);
    project_text_in(&scope, |sink| projection::project_reference(sink, value))
}

pub(in crate::simulation::model) fn funded_value_text<'a>(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &'a crate::context::EvalContext<'_>,
    fund: &'a dyn Fn(usize) -> Result<(), ModelKeyError>,
) -> Result<String, ModelKeyError> {
    let owner = KeyBounds::new(ctx.bounds(), ctx.builder());
    let mut scope = Scope::admitted(identity, &owner);
    scope.fund = Some(fund);
    project_text_in(&scope, |sink| {
        projection::project_value(sink, value, typing, None, false)
    })
}

pub(in crate::simulation::model) fn write_funded_transition_key<'a, S: Sink + ?Sized>(
    transition: &filament_semantic_value::model_transition::ModelTransition,
    identity: IdentityLimits,
    ctx: &'a crate::context::EvalContext<'_>,
    fund: &'a dyn Fn(usize) -> Result<(), ModelKeyError>,
    output: &mut S,
) -> Result<(), ModelKeyError> {
    let owner = KeyBounds::new(ctx.bounds(), ctx.builder());
    let mut scope = Scope::admitted(identity, &owner);
    scope.fund = Some(fund);
    scope.canonical_to(output, false, |writer| transition.encode_into(writer))
}

/// Write the existing semantic projection into the caller's admitted writer.
/// The caller's writer and this arena must use the same operation controls.
#[implements("FR-120-AC-42")]
pub(crate) fn write_semantic_into<'k, S: Sink + ?Sized>(
    model: &StateModel,
    state: &ModelState,
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
    writer: &mut Writer<'_, S>,
) -> Result<(), ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
    let mut sink = Bounded::new(&scope);
    scope.poll()?;
    projection::project_semantic(&mut sink, model, state, typing)?;
    write_projected_arena(&sink, writer)
}

/// Write a borrowed value through the existing admission-aware projection.
#[implements("FR-120-AC-42")]
pub(crate) fn write_value_into<'k, S: Sink + ?Sized>(
    value: &Value,
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
    writer: &mut Writer<'_, S>,
) -> Result<(), ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
    let mut sink = Bounded::new(&scope);
    scope.poll()?;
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
    if !native_allocation {
        scope.poll()?;
    }
    if let Some(error) = scope.refused.borrow_mut().take() {
        return Err(error);
    }
    result.map_err(|error| match error {
        Error::Limit(_) | Error::Allocation { .. } => {
            ModelKeyError::Encoding(EncodingRefusal::of(&error, scope.identity))
        }
        _ => ModelKeyError::Unsupported("canonical value"),
    })
}

#[implements("FR-120-AC-4")]
#[implements("FR-120-AC-42")]
pub(in crate::simulation::model) fn packed_model_bytes(
    system: &super::super::ModelSystem<'_>,
    layout: &super::super::native_ir::NativeStateLayout,
    bytes: &[u8],
    candidate: super::super::NativeCandidateId,
    ctx: &crate::context::EvalContext<'_>,
) -> Result<NativePostKeyOutcome, ModelKeyError> {
    let scope = Scope::admitted(system.identity_limits(), ctx);
    let mut sink = Bounded::new(&scope);
    scope.poll()?;
    projection::project_packed_state(&mut sink, system, layout, bytes, ctx)?;
    scope.poll()?;
    sink.finish_post_key(candidate)
}

/// Project one complete checked C1 row with the original model key writer.
#[implements("FR-1097-AC-7", "FR-1097-AC-9", "FR-120-AC-4")]
pub(in crate::simulation::model) fn write_row_key<S: Sink + ?Sized>(
    system: &super::super::ModelSystem<'_>,
    layout: &super::super::PackedLayout,
    prepared: &super::super::packed::PreparedRowKey,
    row: RowRef<'_>,
    ctx: &crate::context::EvalContext<'_>,
    output: &mut S,
) -> Result<(), super::super::RowKeyExpansionError> {
    with_row_key(system, layout, prepared, row, ctx, |sink| {
        finish_row_key(sink, output)
    })
}

/// Stream a checked transition identity without buffering the ordered document.
pub(in crate::simulation::model) fn write_transition_key<S: Sink + ?Sized>(
    transition: &filament_semantic_value::model_transition::ModelTransition,
    identity: IdentityLimits,
    ctx: &crate::context::EvalContext<'_>,
    output: &mut S,
) -> Result<(), ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
    scope.poll()?;
    scope.canonical_to(output, true, |writer| transition.encode_into(writer))
}

#[implements("FR-1097-AC-7", "FR-1097-AC-9", "FR-120-AC-4")]
pub(in crate::simulation::model) fn row_key_bytes(
    system: &super::super::ModelSystem<'_>,
    layout: &super::super::PackedLayout,
    prepared: &super::super::packed::PreparedRowKey,
    row: RowRef<'_>,
    ctx: &crate::context::EvalContext<'_>,
) -> Result<Vec<u8>, super::super::RowKeyExpansionError> {
    with_row_key(system, layout, prepared, row, ctx, |sink| {
        let mut output = Output {
            scope: sink.scope,
            bytes: Vec::new(),
        };
        finish_row_key(sink, &mut output)?;
        Ok(output.bytes)
    })
}

pub(in crate::simulation::model) fn funded_row_key_bytes(
    system: &super::super::ModelSystem<'_>,
    layout: &super::super::PackedLayout,
    prepared: &super::super::packed::PreparedRowKey,
    row: RowRef<'_>,
    ctx: &crate::context::EvalContext<'_>,
    fund: &dyn Fn(usize) -> Result<(), ModelKeyError>,
) -> Result<(Vec<u8>, StorageLease), super::super::RowKeyExpansionError> {
    with_funded_row_key(system, layout, prepared, row, ctx, fund, |sink| {
        let mut output = LeasedOutput {
            output: Output {
                scope: sink.scope,
                bytes: Vec::new(),
            },
            lease: ctx.builder().reserve(0)?,
        };
        finish_row_key(sink, &mut output)?;
        Ok((output.output.bytes, output.lease))
    })
}

pub(in crate::simulation::model) fn write_funded_row_key<S: Sink + ?Sized>(
    system: &super::super::ModelSystem<'_>,
    layout: &super::super::PackedLayout,
    prepared: &super::super::packed::PreparedRowKey,
    row: RowRef<'_>,
    ctx: &crate::context::EvalContext<'_>,
    fund: &dyn Fn(usize) -> Result<(), ModelKeyError>,
    output: &mut S,
) -> Result<(), super::super::RowKeyExpansionError> {
    with_funded_row_key(system, layout, prepared, row, ctx, fund, |sink| {
        finish_row_key(sink, output)
    })
}

fn with_funded_row_key<T>(
    system: &super::super::ModelSystem<'_>,
    layout: &super::super::PackedLayout,
    prepared: &super::super::packed::PreparedRowKey,
    row: RowRef<'_>,
    ctx: &crate::context::EvalContext<'_>,
    fund: &dyn Fn(usize) -> Result<(), ModelKeyError>,
    finish: impl FnOnce(&Bounded<'_, '_>) -> Result<T, ModelKeyError>,
) -> Result<T, super::super::RowKeyExpansionError> {
    let owner = KeyBounds::new(ctx.bounds(), ctx.builder());
    let mut scope = Scope::admitted(system.identity_limits(), &owner);
    scope.fund = Some(fund);
    project_row_key(&scope, system, layout, prepared, row, ctx, finish)
}

/// Write the canonical row key into bounded borrowed-comparison chunks.
pub(in crate::simulation::model) fn row_key_fragments(
    system: &super::super::ModelSystem<'_>,
    layout: &super::super::PackedLayout,
    prepared: &super::super::packed::PreparedRowKey,
    row: RowRef<'_>,
    ctx: &crate::context::EvalContext<'_>,
) -> Result<Vec<Vec<u8>>, super::super::RowKeyExpansionError> {
    with_row_key(system, layout, prepared, row, ctx, |sink| {
        let mut fragments = KeyChunks {
            scope: sink.scope,
            parts: Vec::new(),
            len: 0,
        };
        finish_row_key(sink, &mut fragments)?;
        Ok(fragments.parts)
    })
}

struct KeyChunks<'scope, 'route> {
    scope: &'scope Scope<'route>,
    parts: Vec<Vec<u8>>,
    len: usize,
}

impl KeyChunks<'_, '_> {
    fn append(&mut self, mut bytes: &[u8]) -> Result<(), ModelKeyError> {
        self.len = self
            .len
            .checked_add(bytes.len())
            .ok_or(ModelKeyError::SizeOverflow)?;
        self.scope.bytes(self.len)?;
        while !bytes.is_empty() {
            self.scope.poll()?;
            if self.parts.last().is_none_or(|part| part.len() == 4096) {
                self.parts
                    .try_reserve(1)
                    .map_err(|_| EncodingRefusal::Allocation {
                        requested: (self.parts.len() + 1)
                            .saturating_mul(std::mem::size_of::<Vec<u8>>()),
                    })?;
                self.parts.push(Vec::new());
            }
            let part = self.parts.last_mut().ok_or(ModelKeyError::SizeOverflow)?;
            let count = bytes.len().min(4096 - part.len());
            part.try_reserve(count)
                .map_err(|_| EncodingRefusal::Allocation {
                    requested: part.len().saturating_add(count),
                })?;
            part.extend_from_slice(&bytes[..count]);
            bytes = &bytes[count..];
        }
        Ok(())
    }
}

impl Sink for KeyChunks<'_, '_> {
    fn write_bytes(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.append(bytes).map_err(|error| self.scope.refuse(error))
    }
}

fn finish_row_key<S: Sink + ?Sized>(
    sink: &Bounded<'_, '_>,
    output: &mut S,
) -> Result<(), ModelKeyError> {
    let root = sink
        .root
        .ok_or(ModelKeyError::Unsupported("identity root"))?;
    sink.scope.canonical_to(output, true, |writer| {
        write_arena_using(sink.scope, &sink.nodes, root, writer, true)
    })
}

fn with_row_key<T>(
    system: &super::super::ModelSystem<'_>,
    layout: &super::super::PackedLayout,
    prepared: &super::super::packed::PreparedRowKey,
    row: RowRef<'_>,
    ctx: &crate::context::EvalContext<'_>,
    finish: impl FnOnce(&Bounded<'_, '_>) -> Result<T, ModelKeyError>,
) -> Result<T, super::super::RowKeyExpansionError> {
    let scope = Scope::admitted(system.identity_limits(), ctx);
    project_row_key(&scope, system, layout, prepared, row, ctx, finish)
}

fn project_row_key<T>(
    scope: &Scope<'_>,
    system: &super::super::ModelSystem<'_>,
    layout: &super::super::PackedLayout,
    prepared: &super::super::packed::PreparedRowKey,
    row: RowRef<'_>,
    ctx: &crate::context::EvalContext<'_>,
    finish: impl FnOnce(&Bounded<'_, '_>) -> Result<T, ModelKeyError>,
) -> Result<T, super::super::RowKeyExpansionError> {
    let mut sink = Bounded::new(scope);
    scope.poll()?;
    projection::project_row_state(&mut sink, system, layout, prepared, row, ctx)?;
    scope.poll()?;
    Ok(finish(&sink)?)
}

#[implements("FR-120-AC-4")]
#[implements("FR-120-AC-42")]
pub(crate) fn model_bytes<'k>(
    model: &StateModel,
    state: &ModelState,
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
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
    scope.poll()?;
    projection::project_model_state(&mut sink, model, state, typing)?;
    scope.poll()?;
    sink.finish_bytes()
}

#[implements("FR-196-AC-25")]
pub(crate) fn pending_bytes<'k>(
    scheduled: &super::super::ScheduledIdentity,
    random: &[Value],
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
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
        scope.poll()?;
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
    scope.poll()?;
    let parsed = filament_canonical::read(bytes, scope.identity.input_bytes);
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
        scope.poll()?;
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
pub(crate) fn pending_transition_bytes<'k>(
    scheduled: &filament_semantic_value::model_transition::ModelTransition,
    random: &[Value],
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
    let schedule = transition_schedule(&scope, scheduled)?;
    pending_from_schedule(&scope, &schedule, random, typing)
}

#[implements("FR-196-AC-25", "FR-204-AC-45")]
pub(crate) fn pending_drawn_transition_bytes<'k>(
    actual: &filament_semantic_value::model_transition::ModelTransition,
    positions: impl Clone + ExactSizeIterator<Item = usize>,
    random: &[Value],
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
    let schedule = transition_schedule_excluding(&scope, actual, positions)?;
    pending_from_schedule(&scope, &schedule, random, typing)
}

#[implements("FR-196-AC-25", "FR-204-AC-45")]
pub(crate) fn scheduled_transition_bytes<'k>(
    scheduled: &filament_semantic_value::model_transition::ModelTransition,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
    transition_schedule(&scope, scheduled)
}

#[implements("FR-196-AC-25", "FR-204-AC-45")]
pub(crate) fn pending_schedule_bytes<'k>(
    schedule: &[u8],
    random: &[Value],
    typing: Typing<'_>,
    identity: IdentityLimits,
    ctx: &impl KeyRoute<'k>,
) -> Result<Vec<u8>, ModelKeyError> {
    let scope = Scope::admitted(identity, ctx);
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
        scope.poll()?;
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
            scope.poll()?;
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
    use super::super::key_budget::test_route;
    let bounds = test_route::bounds(filament_exact::Cancel::new());
    let ctx = test_route::context(&bounds, 1 << 30);
    value_bytes(value, typing, IdentityLimits::default(), &ctx)
}

#[cfg(test)]
mod storage_tests;
#[cfg(test)]
mod tests;

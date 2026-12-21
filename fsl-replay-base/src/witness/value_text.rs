// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-070 "Witness value text": the wire form of a [`WitnessValue`] in a
//! witness transcript entry, written and read through `filament-canonical`.
//!
//! The value text is the RFC 8785 (JCS) encoding of the value's FSpec FR-181
//! typed canonical form, and the entry carries it with exactly four
//! characters replaced (`%`, `;`, `<` and `>`), so each value has one escaped
//! form. Both directions run on an explicit heap stack: a value of any depth
//! encodes and decodes on a small native stack, and only the entry's byte
//! length bounds it.

use filament_exact::{NodeKey, Stop};
use fsl_foundation::identity_text::WireLimits;
use ix_trace_rs::implements;
use std::collections::HashMap;

use filament_canonical::{read, to_vec, Error as CanonicalError, Limits, Node, NodeRef, Writer};
use filament_exact::Integer;

use super::value::{QuantityMagnitude, WitnessField, WitnessSlot, WitnessValue};

/// Original native witness fault or its caller-selected encoded byte bound.
#[doc(hidden)]
#[derive(Debug)]
pub enum BoundedWitnessReadError {
    /// The native witness codec refused the value.
    Value(EntryFault),
    /// The original native fault at its witness traversal occurrence.
    LocatedValue {
        /// The unchanged original native payload.
        fault: EntryFault,
        /// The original native witness preorder occurrence.
        visit: usize,
        /// A failing record-field name row within that original visit.
        record_field_name: Option<usize>,
    },
    /// Native converted bytes exceeded the replay reader ceiling.
    Bound(crate::bounds::BoundExceeded),
    /// The read stopped under the caller's bounds or storage.
    Stopped(Stop),
}

/// Why a value text did not encode.
#[derive(Debug, thiserror::Error)]
pub enum ValueTextError {
    /// The canonical writer refused the value.
    #[error("a witness value does not encode: {0}")]
    Canonical(#[from] CanonicalError),
    /// The caller's bounds or storage stopped spelling the value.
    #[error("a witness value spelling stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for ValueTextError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// What is wrong with a witness entry that did not decode (FR-070 "Decode").
/// It tells the refusals apart without carrying any of the entry's content.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EntryFault {
    /// A `Boolean` or integer entry that is not `0`/`1` or a decimal `i128`.
    Scalar,
    /// A `%` that does not begin one of the four escapes, an escape in
    /// lowercase hex, or a raw `<`, `>` or `;` in the escaped text.
    Escape,
    /// The unescaped text is not exactly one JSON value.
    Json,
    /// The value is not its own JCS encoding.
    NotJcs,
    /// A `type` tag outside the table, or a shape with a missing, extra or
    /// mistyped member.
    Shape,
    /// A decimal string, rational, `bits` string or `identity` not in the
    /// form's spelling.
    Spelling,
    /// `{"type":"null"}` anywhere but as a record field's slot.
    Null,
    /// `set` or `bag` elements out of ascending order, or two elements with
    /// equal JCS bytes in a `set` or an `ordered-set`.
    Elements,
}

/// A witness entry read that either found an [`EntryFault`] or was stopped by
/// the caller's bounds or storage. A stop is not a fault: the entry is
/// neither accepted nor judged.
#[doc(hidden)]
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum EntryReadError {
    /// The entry is not a value of its form.
    Fault(EntryFault),
    /// The read stopped under the caller's bounds or storage.
    Stopped(Stop),
}

impl From<EntryFault> for EntryReadError {
    fn from(fault: EntryFault) -> Self {
        Self::Fault(fault)
    }
}

impl From<Stop> for EntryReadError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

// ---------------------------------------------------------------------------
// Encoding.
// ---------------------------------------------------------------------------

/// The four bytes the entry replaces.
fn is_escaped(byte: u8) -> bool {
    matches!(byte, b'%' | b';' | b'<' | b'>')
}

/// One step of the encoder.
enum Task<'v> {
    Value(&'v WitnessValue),
    Slot(&'v WitnessSlot),
    Name(&'static str),
    Str(&'v str),
    Owned(String),
    Bool(bool),
    Null,
    BeginObject,
    EndObject,
    BeginArray,
    EndArray,
}

/// A declaration node as value text spells it: the node's compact JSON
/// object, as a string member.
fn node_text(node: &NodeKey, w: &WireLimits<'_>) -> Result<String, Stop> {
    crate::id_text::node_text(node, w)
}

fn hex(bytes: &[u8], w: &WireLimits<'_>) -> Result<String, Stop> {
    const DIGITS: &[u8; 16] = b"0123456789abcdef";
    let capacity = bytes.len().checked_mul(2).ok_or(Stop::Physical(
        filament_exact::PhysicalStop::Capacity {
            requested: filament_exact::Needed::Unrepresentable,
        },
    ))?;
    let mut text = String::new();
    text.try_reserve_exact(capacity).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: capacity,
        })
    })?;
    for byte in bytes {
        w.bounds.poll()?;
        text.push(char::from(DIGITS[(*byte >> 4) as usize]));
        text.push(char::from(DIGITS[(*byte & 0x0f) as usize]));
    }
    Ok(text)
}

fn push_in_order<'v>(tasks: &mut Vec<Task<'v>>, steps: Vec<Task<'v>>) {
    tasks.extend(steps.into_iter().rev());
}

/// `members` as an object: its member names, each with the task that writes
/// its value. The writer orders the members, so the order here is free.
fn object<'v>(members: Vec<(&'static str, Task<'v>)>, extra: Vec<Task<'v>>) -> Vec<Task<'v>> {
    let mut steps = vec![Task::BeginObject];
    for (name, value) in members {
        steps.push(Task::Name(name));
        steps.push(value);
    }
    steps.extend(extra);
    steps.push(Task::EndObject);
    steps
}

fn tag(name: &'static str) -> (&'static str, Task<'static>) {
    ("type", Task::Str(name))
}

fn text_of(value: &Integer, w: &WireLimits<'_>) -> Result<Task<'static>, Stop> {
    Ok(Task::Owned(w.integer_text(value)?))
}

/// One value's shell: the JCS bytes of the value with each child written as
/// a placeholder number `k`, and the children in placeholder order.
struct Shell<'v> {
    bytes: Vec<u8>,
    children: Vec<&'v WitnessValue>,
}

/// Encode `value`'s own shell. A child (`Task::Value` below the root) is not
/// expanded: it is written as the bare number `k`, its position in
/// `Shell::children`. The shell holds no other bare number (every scalar the
/// forms carry is a string, a boolean or `null`), so [`cut`] finds each
/// placeholder by position, outside any string.
fn encode_shell<'v>(
    value: &'v WitnessValue,
    order: Option<&[usize]>,
    w: &WireLimits<'_>,
) -> Result<Shell<'v>, ValueTextError> {
    let mut bytes = Vec::new();
    let mut children = Vec::new();
    {
        let mut writer = Writer::new(&mut bytes, Limits::new(u64::MAX));
        let mut tasks = value_steps(value, order, w)?;
        tasks.reverse();
        while let Some(task) = tasks.pop() {
            w.bounds.poll()?;
            match task {
                Task::Name(name) => writer.name(name)?,
                Task::Str(text) => writer.string(text)?,
                Task::Owned(text) => writer.string(&text)?,
                Task::Bool(flag) => writer.bool(flag)?,
                Task::Null => writer.null()?,
                Task::BeginObject => writer.begin_object()?,
                Task::EndObject => writer.end_object()?,
                Task::BeginArray => writer.begin_array()?,
                Task::EndArray => writer.end_array()?,
                Task::Slot(slot) => match slot {
                    WitnessSlot::Present(child) => tasks.push(Task::Value(child)),
                    WitnessSlot::Absent => tasks.push(Task::Null),
                    WitnessSlot::Null => {
                        push_in_order(&mut tasks, object(vec![tag("null")], Vec::new()));
                    }
                },
                Task::Value(child) => {
                    writer.integer(i128::try_from(children.len()).map_err(|_| {
                        ValueTextError::Canonical(CanonicalError::Internal {
                            invariant: "a value has fewer children than i128 holds",
                        })
                    })?)?;
                    children.push(child);
                }
            }
        }
        writer.finish()?;
    }
    Ok(Shell { bytes, children })
}

/// One piece of a finished value's bytes: literal bytes, or the whole of
/// another finished value.
enum Piece {
    Bytes(Vec<u8>),
    Child(usize),
}

/// `shell` cut at its placeholder numbers: the literal bytes between them,
/// and a [`Piece::Child`] naming the matching entry of `ids` for each
/// placeholder, found by scanning the shell outside its strings. The bytes
/// are moved once; nothing of a child is copied into its parent.
fn cut(shell: &[u8], ids: &[usize], w: &WireLimits<'_>) -> Result<Vec<Piece>, ValueTextError> {
    let invariant = |invariant| CanonicalError::Internal { invariant };
    let mut pieces = Vec::new();
    let mut literal = Vec::new();
    let mut position = 0;
    let mut in_string = false;
    while let Some(&byte) = shell.get(position) {
        w.bounds.poll()?;
        if in_string {
            literal.push(byte);
            match byte {
                b'\\' => {
                    position += 1;
                    literal.push(
                        *shell
                            .get(position)
                            .ok_or(invariant("a string escape ends"))?,
                    );
                }
                b'"' => in_string = false,
                _ => {}
            }
            position += 1;
        } else if byte.is_ascii_digit() {
            let mut index = 0_usize;
            while let Some(digit) = shell.get(position).filter(|digit| digit.is_ascii_digit()) {
                index = index * 10 + usize::from(digit - b'0');
                position += 1;
            }
            let id = *ids
                .get(index)
                .ok_or(invariant("a placeholder names a child"))?;
            pieces.push(Piece::Bytes(std::mem::take(&mut literal)));
            pieces.push(Piece::Child(id));
        } else {
            in_string = byte == b'"';
            literal.push(byte);
            position += 1;
        }
    }
    pieces.push(Piece::Bytes(literal));
    Ok(pieces)
}

/// The literal chunks of finished value `root`, in order, walking its
/// children on a heap stack.
struct Chunks<'a> {
    arena: &'a [Vec<Piece>],
    stack: Vec<(usize, usize)>,
}

impl<'a> Chunks<'a> {
    fn new(arena: &'a [Vec<Piece>], root: usize) -> Self {
        Self {
            arena,
            stack: vec![(root, 0)],
        }
    }
    fn next(&mut self, bounds: &filament_exact::Bounds) -> Result<Option<&'a [u8]>, Stop> {
        loop {
            bounds.poll()?;
            let Some((rope, index)) = self.stack.last_mut() else {
                return Ok(None);
            };
            let piece = self.arena.get(*rope).and_then(|pieces| pieces.get(*index));
            *index += 1;
            match piece {
                None => {
                    self.stack.pop();
                }
                Some(Piece::Bytes(bytes)) => return Ok(Some(bytes)),
                Some(Piece::Child(child)) => self.stack.push((*child, 0)),
            }
        }
    }
}

/// The work an encoding did: every byte the writer produced, and every byte
/// compared to order set and bag elements. Each value's bytes are produced
/// once, however deep it sits, so this stays a constant times the output
/// for values without sets and grows with the elements compared for sets.
#[derive(Clone, Copy, Debug, Default)]
struct Work {
    written: u64,
    compared: u64,
}

/// `left` against `right` by their finished bytes, counting the bytes looked
/// at in `compared`.
fn compare(
    arena: &[Vec<Piece>],
    left: usize,
    right: usize,
    compared: &mut u64,
    w: &WireLimits<'_>,
) -> Result<std::cmp::Ordering, Stop> {
    use std::cmp::Ordering;
    let mut lefts = Chunks::new(arena, left);
    let mut rights = Chunks::new(arena, right);
    let mut a: &[u8] = &[];
    let mut b: &[u8] = &[];
    loop {
        w.bounds.poll()?;
        while a.is_empty() {
            match lefts.next(w.bounds)? {
                Some(chunk) => a = chunk,
                None => break,
            }
        }
        while b.is_empty() {
            match rights.next(w.bounds)? {
                Some(chunk) => b = chunk,
                None => break,
            }
        }
        match (a.is_empty(), b.is_empty()) {
            (true, true) => return Ok(Ordering::Equal),
            (true, false) => return Ok(Ordering::Less),
            (false, true) => return Ok(Ordering::Greater),
            (false, false) => {}
        }
        let n = a.len().min(b.len());
        *compared = compared.saturating_add(n as u64);
        let (a_head, a_rest) = a.split_at(n);
        let (b_head, b_rest) = b.split_at(n);
        for (index, (left_byte, right_byte)) in a_head.iter().zip(b_head).enumerate() {
            if index % 256 == 0 {
                w.bounds.poll()?;
            }
            match left_byte.cmp(right_byte) {
                Ordering::Equal => {}
                other => return Ok(other),
            }
        }
        a = a_rest;
        b = b_rest;
    }
}

/// A stable bottom-up merge sort whose comparisons can propagate the caller's
/// deadline or cancellation Stop.
fn sort_keyed(
    keyed: &mut Vec<(usize, usize)>,
    arena: &[Vec<Piece>],
    compared: &mut u64,
    w: &WireLimits<'_>,
) -> Result<(), Stop> {
    let bytes = keyed
        .len()
        .checked_mul(std::mem::size_of::<(usize, usize)>())
        .ok_or(Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: usize::MAX,
        }))?;
    let reserved_bytes = u64::try_from(bytes).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: bytes,
        })
    })?;
    let _lease = w.storage.reserve(reserved_bytes)?;
    let mut scratch = Vec::new();
    scratch.try_reserve_exact(keyed.len()).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: bytes,
        })
    })?;
    for _ in 0..keyed.len() {
        w.bounds.poll()?;
        scratch.push((0, 0));
    }
    let mut width = 1_usize;
    while width < keyed.len() {
        w.bounds.poll()?;
        let mut start = 0;
        while start < keyed.len() {
            let middle = start.saturating_add(width).min(keyed.len());
            let end = middle.saturating_add(width).min(keyed.len());
            let (mut left, mut right, mut output) = (start, middle, start);
            while left < middle && right < end {
                w.bounds.poll()?;
                if compare(arena, keyed[left].0, keyed[right].0, compared, w)?
                    != std::cmp::Ordering::Greater
                {
                    scratch[output] = keyed[left];
                    left += 1;
                } else {
                    scratch[output] = keyed[right];
                    right += 1;
                }
                output += 1;
            }
            while left < middle {
                w.bounds.poll()?;
                scratch[output] = keyed[left];
                left += 1;
                output += 1;
            }
            while right < end {
                w.bounds.poll()?;
                scratch[output] = keyed[right];
                right += 1;
                output += 1;
            }
            start = end;
        }
        for (index, item) in scratch.iter().copied().enumerate() {
            w.bounds.poll()?;
            keyed[index] = item;
        }
        width = width.saturating_mul(2);
    }
    Ok(())
}
/// `value`'s JCS bytes in one streaming pass of one writer, children
/// expanded in place. Sets and bags inside are written in their given order,
/// so a caller uses this only for a value with none.
fn encode_flat(value: &WitnessValue, w: &WireLimits<'_>) -> Result<Vec<u8>, ValueTextError> {
    let mut bytes = Vec::new();
    {
        let mut writer = Writer::new(&mut bytes, Limits::new(u64::MAX));
        let mut tasks = vec![Task::Value(value)];
        while let Some(task) = tasks.pop() {
            w.bounds.poll()?;
            match task {
                Task::Name(name) => writer.name(name)?,
                Task::Str(text) => writer.string(text)?,
                Task::Owned(text) => writer.string(&text)?,
                Task::Bool(flag) => writer.bool(flag)?,
                Task::Null => writer.null()?,
                Task::BeginObject => writer.begin_object()?,
                Task::EndObject => writer.end_object()?,
                Task::BeginArray => writer.begin_array()?,
                Task::EndArray => writer.end_array()?,
                Task::Slot(slot) => match slot {
                    WitnessSlot::Present(child) => tasks.push(Task::Value(child)),
                    WitnessSlot::Absent => tasks.push(Task::Null),
                    WitnessSlot::Null => {
                        push_in_order(&mut tasks, object(vec![tag("null")], Vec::new()));
                    }
                },
                Task::Value(child) => push_in_order(&mut tasks, value_steps(child, None, w)?),
            }
        }
        writer.finish()?;
    }
    Ok(bytes)
}

/// The finished bytes of `root` as pieces in an arena. A value with no set
/// or bag below it is streamed through one writer in one pass. Only a set or
/// bag, and each value on the path from the root to one, is built bottom-up:
/// its shell is encoded once into pieces that name its children, so no
/// value's bytes are copied into an ancestor, and the set's elements are
/// ordered by comparing their finished bytes in place.
fn encode_pieces(
    root: &WitnessValue,
    w: &WireLimits<'_>,
) -> Result<(Vec<Vec<Piece>>, Work), ValueTextError> {
    let mut preorder = Vec::new();
    let mut parents = Vec::new();
    let mut pending = vec![(root, usize::MAX)];
    while let Some((value, parent)) = pending.pop() {
        w.bounds.poll()?;
        let id = preorder.len();
        preorder.push(value);
        parents.push(parent);
        match value {
            WitnessValue::Option(Some(child)) => {
                w.bounds.poll()?;
                pending.push((child, id));
            }
            WitnessValue::Record { fields, .. } => {
                for field in fields {
                    w.bounds.poll()?;
                    if let WitnessSlot::Present(child) = &field.slot {
                        pending.push((child, id));
                    }
                }
            }
            WitnessValue::Tuple { components, .. } | WitnessValue::Union { components, .. } => {
                for child in components {
                    w.bounds.poll()?;
                    pending.push((child, id));
                }
            }
            WitnessValue::Sequence(children)
            | WitnessValue::OrderedSet(children)
            | WitnessValue::Set(children)
            | WitnessValue::Bag(children) => {
                for child in children {
                    w.bounds.poll()?;
                    pending.push((child, id));
                }
            }
            _ => {}
        }
    }
    let mut ids = HashMap::new();
    for (id, value) in preorder.iter().enumerate() {
        w.bounds.poll()?;
        ids.insert(std::ptr::from_ref(*value), id);
    }
    let missing = || CanonicalError::Internal {
        invariant: "a child is finished before its parent",
    };
    // Whether a set or bag sits at or below each value.
    let mut has_set = Vec::new();
    for value in &preorder {
        w.bounds.poll()?;
        has_set.push(matches!(value, WitnessValue::Set(_) | WitnessValue::Bag(_)));
    }
    for id in (1..preorder.len()).rev() {
        w.bounds.poll()?;
        let below = has_set.get(id).copied().unwrap_or(false);
        let parent = parents.get(id).copied().unwrap_or(usize::MAX);
        if let Some(flag) = has_set.get_mut(parent) {
            *flag |= below;
        }
    }
    let mut arena: Vec<Vec<Piece>> = Vec::new();
    for _ in 0..preorder.len() {
        w.bounds.poll()?;
        arena.push(Vec::new());
    }
    let mut work = Work::default();
    for (id, value) in preorder.iter().enumerate().rev() {
        w.bounds.poll()?;
        let sets_below = has_set.get(id).copied().unwrap_or(false);
        if !sets_below {
            // Part of a set-free subtree: its top is written in one pass,
            // and everything under it is skipped.
            let parent = parents.get(id).copied().unwrap_or(usize::MAX);
            if parent != usize::MAX && !has_set.get(parent).copied().unwrap_or(false) {
                continue;
            }
            let bytes = encode_flat(value, w)?;
            work.written = work
                .written
                .saturating_add(u64::try_from(bytes.len()).unwrap_or(u64::MAX));
            *arena.get_mut(id).ok_or_else(missing)? = vec![Piece::Bytes(bytes)];
            continue;
        }
        let order = match value {
            WitnessValue::Set(elements) | WitnessValue::Bag(elements) => {
                let mut keyed = Vec::with_capacity(elements.len());
                for (index, element) in elements.iter().enumerate() {
                    w.bounds.poll()?;
                    let child = *ids.get(&std::ptr::from_ref(element)).ok_or_else(missing)?;
                    keyed.push((child, index));
                }
                let mut compared = 0;
                sort_keyed(&mut keyed, &arena, &mut compared, w)?;
                work.compared = work.compared.saturating_add(compared);
                Some(
                    keyed
                        .into_iter()
                        .map(|(_, index)| index)
                        .collect::<Vec<_>>(),
                )
            }
            _ => None,
        };
        let shell = encode_shell(value, order.as_deref(), w)?;
        work.written = work
            .written
            .saturating_add(u64::try_from(shell.bytes.len()).unwrap_or(u64::MAX));
        let mut children = Vec::with_capacity(shell.children.len());
        for child in &shell.children {
            w.bounds.poll()?;
            children.push(*ids.get(&std::ptr::from_ref(*child)).ok_or_else(missing)?);
        }
        let pieces = cut(&shell.bytes, &children, w)?;
        *arena.get_mut(id).ok_or_else(missing)? = pieces;
    }
    Ok((arena, work))
}

/// An array of `elements`, each written as a value.
fn array<'v>(elements: Vec<&'v WitnessValue>) -> Vec<Task<'v>> {
    let mut steps = vec![Task::BeginArray];
    steps.extend(elements.into_iter().map(Task::Value));
    steps.push(Task::EndArray);
    steps
}

fn bounded_values<'v>(
    elements: &'v [WitnessValue],
    w: &WireLimits<'_>,
) -> Result<Vec<&'v WitnessValue>, Stop> {
    let mut values = Vec::new();
    values.try_reserve_exact(elements.len()).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: elements
                .len()
                .saturating_mul(std::mem::size_of::<&WitnessValue>()),
        })
    })?;
    for element in elements {
        w.bounds.poll()?;
        values.push(element);
    }
    Ok(values)
}

/// An object holding `members`, then the member `name` whose value is the
/// array steps `elements`.
fn with_array<'v>(
    members: Vec<(&'static str, Task<'v>)>,
    name: &'static str,
    elements: Vec<Task<'v>>,
) -> Vec<Task<'v>> {
    let mut steps = vec![Task::BeginObject];
    for (member, task) in members {
        steps.push(Task::Name(member));
        steps.push(task);
    }
    steps.push(Task::Name(name));
    steps.extend(elements);
    steps.push(Task::EndObject);
    steps
}

/// The steps that write one value.
fn value_steps<'v>(
    value: &'v WitnessValue,
    order: Option<&[usize]>,
    w: &WireLimits<'_>,
) -> Result<Vec<Task<'v>>, Stop> {
    w.bounds.poll()?;
    Ok(match value {
        WitnessValue::Boolean(flag) => {
            object(vec![tag("boolean"), ("value", Task::Bool(*flag))], vec![])
        }
        WitnessValue::Integer(number) => object(
            vec![tag("integer"), ("value", Task::Owned(number.to_string()))],
            vec![],
        ),
        WitnessValue::ExactInteger(number) => {
            object(vec![tag("integer"), ("value", text_of(number, w)?)], vec![])
        }
        WitnessValue::Enum {
            declaration,
            member,
        } => object(
            vec![
                tag("enum"),
                ("name", Task::Owned(node_text(declaration, w)?)),
                ("member", Task::Str(member)),
            ],
            vec![],
        ),
        WitnessValue::Text(text) => object(vec![tag("text"), ("value", Task::Str(text))], vec![]),
        // FR-056's closed wire objects, the one spelling of these inputs.
        WitnessValue::Uuid(text) => object(
            vec![("kind", Task::Str("uuid")), ("text", Task::Str(text))],
            vec![],
        ),
        WitnessValue::String(text) => object(
            vec![("kind", Task::Str("string")), ("text", Task::Str(text))],
            vec![],
        ),
        WitnessValue::Timestamp(text) => object(
            vec![
                ("kind", Task::Str("timestamp")),
                ("nanoseconds", Task::Str(text)),
            ],
            vec![],
        ),
        WitnessValue::Rational {
            numerator,
            denominator,
        } => object(
            vec![
                tag("rational"),
                ("numerator", text_of(numerator, w)?),
                ("denominator", text_of(denominator, w)?),
            ],
            vec![],
        ),
        WitnessValue::Decimal { coefficient, scale } => object(
            vec![
                tag("decimal"),
                ("coefficient", text_of(coefficient, w)?),
                ("scale", text_of(scale, w)?),
            ],
            vec![],
        ),
        WitnessValue::Float32(bits) => object(
            vec![tag("float32"), ("bits", Task::Owned(format!("{bits:08x}")))],
            vec![],
        ),
        WitnessValue::Float64(bits) => object(
            vec![
                tag("float64"),
                ("bits", Task::Owned(format!("{bits:016x}"))),
            ],
            vec![],
        ),
        WitnessValue::Quantity { magnitude, unit } => {
            let mut members = match magnitude {
                QuantityMagnitude::Rational {
                    numerator,
                    denominator,
                } => vec![
                    tag("rational"),
                    ("numerator", text_of(numerator, w)?),
                    ("denominator", text_of(denominator, w)?),
                ],
                QuantityMagnitude::Decimal { coefficient, scale } => vec![
                    tag("decimal"),
                    ("coefficient", text_of(coefficient, w)?),
                    ("scale", text_of(scale, w)?),
                ],
            };
            members.push((
                "unit",
                Task::Owned(crate::id_text::unit_text(unit, w)?.unwrap_or_default()),
            ));
            object(members, vec![])
        }
        WitnessValue::Reference {
            universe,
            object_type,
            identity,
        } => object(
            vec![
                tag("reference"),
                (
                    "universe",
                    Task::Owned(crate::id_text::universe_text(universe, w)?),
                ),
                (
                    "object_type",
                    Task::Owned(crate::id_text::effective_text(object_type).unwrap_or_default()),
                ),
                ("identity", Task::Owned(hex(identity, w)?)),
            ],
            vec![],
        ),
        WitnessValue::Option(None) => object(vec![tag("option"), ("value", Task::Null)], vec![]),
        WitnessValue::Option(Some(inner)) => {
            object(vec![tag("option"), ("value", Task::Value(inner))], vec![])
        }
        WitnessValue::Record {
            declaration,
            fields,
        } => {
            let mut elements = vec![Task::BeginArray];
            for field in fields {
                w.bounds.poll()?;
                elements.extend(object(
                    vec![
                        ("name", Task::Str(&field.name)),
                        ("value", Task::Slot(&field.slot)),
                    ],
                    vec![],
                ));
            }
            elements.push(Task::EndArray);
            with_array(
                vec![
                    tag("record"),
                    ("name", Task::Owned(node_text(declaration, w)?)),
                ],
                "fields",
                elements,
            )
        }
        WitnessValue::Tuple {
            declaration,
            components,
        } => with_array(
            vec![
                tag("tuple"),
                ("name", Task::Owned(node_text(declaration, w)?)),
            ],
            "components",
            array(bounded_values(components, w)?),
        ),
        WitnessValue::Union {
            declaration,
            member,
            components,
        } => with_array(
            vec![
                tag("union"),
                ("name", Task::Owned(node_text(declaration, w)?)),
                ("member", Task::Str(member)),
            ],
            "components",
            array(bounded_values(components, w)?),
        ),
        WitnessValue::Sequence(elements) => with_array(
            vec![tag("sequence")],
            "elements",
            array(bounded_values(elements, w)?),
        ),
        WitnessValue::OrderedSet(elements) => with_array(
            vec![tag("ordered-set")],
            "elements",
            array(bounded_values(elements, w)?),
        ),
        WitnessValue::Set(elements) | WitnessValue::Bag(elements) => {
            let name = if matches!(value, WitnessValue::Set(_)) {
                "set"
            } else {
                "bag"
            };
            // The element order is the sorted one computed for this node.
            let mut ordered = Vec::new();
            match order {
                Some(order) => {
                    for index in order {
                        w.bounds.poll()?;
                        if let Some(element) = elements.get(*index) {
                            ordered.push(element);
                        }
                    }
                }
                None => {
                    for element in elements {
                        w.bounds.poll()?;
                        ordered.push(element);
                    }
                }
            }
            with_array(vec![tag(name)], "elements", array(ordered))
        }
    })
}

impl WitnessValue {
    /// This value's witness value text as a transcript entry carries it: its
    /// JCS encoding with `%`, `;`, `<` and `>` replaced by `%25`, `%3B`,
    /// `%3C` and `%3E`. Set and bag elements are written ascending by their
    /// own JCS bytes, so equal values always give the same text.
    ///
    /// # Errors
    /// The canonical writer's refusal, or the kernel stop of a spelling under
    /// the caller's `bounds` and `storage`.
    pub fn to_value_text(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<String, ValueTextError> {
        let (arena, _) = encode_pieces(self, &WireLimits::new(bounds, storage))?;
        let mut escaped = Vec::new();
        let mut chunks = Chunks::new(&arena, 0);
        while let Some(chunk) = chunks.next(bounds)? {
            for byte in chunk {
                bounds.poll()?;
                match byte {
                    b'%' => escaped.extend_from_slice(b"%25"),
                    b';' => escaped.extend_from_slice(b"%3B"),
                    b'<' => escaped.extend_from_slice(b"%3C"),
                    b'>' => escaped.extend_from_slice(b"%3E"),
                    other => escaped.push(*other),
                }
            }
        }
        String::from_utf8(escaped).map_err(|_| {
            ValueTextError::Canonical(CanonicalError::Internal {
                invariant: "JCS output is UTF-8",
            })
        })
    }

    /// The byte length of [`Self::to_value_text`], counted over the finished
    /// pieces without building the text. A value that does not encode counts
    /// as `usize::MAX`, so the reader bound refuses it.
    ///
    /// # Errors
    /// The kernel stop of a spelling under the caller's `bounds` and
    /// `storage`; a stop is never counted as a length.
    pub fn value_text_len(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<usize, Stop> {
        match encode_pieces(self, &WireLimits::new(bounds, storage)) {
            Ok((arena, _)) => {
                let mut length = 0_usize;
                let mut chunks = Chunks::new(&arena, 0);
                while let Some(chunk) = chunks.next(bounds)? {
                    for byte in chunk {
                        bounds.poll()?;
                        length = length
                            .checked_add(if is_escaped(*byte) { 3 } else { 1 })
                            .ok_or(Stop::Physical(filament_exact::PhysicalStop::Capacity {
                                requested: filament_exact::Needed::Unrepresentable,
                            }))?;
                    }
                }
                Ok(length)
            }
            Err(ValueTextError::Canonical(_)) => Ok(usize::MAX),
            Err(ValueTextError::Stopped(stop)) => Err(stop),
        }
    }

    /// Read the existing typed witness JSON form directly from bytes, using
    /// the owner reader's iterative traversal at arbitrary admitted depth.
    ///
    /// # Errors
    ///
    /// The original witness entry fault for malformed JSON, an unknown value
    /// form or a collection that violates its canonical ordering.
    /// The kernel stop of a spelling under the caller's `bounds` and `storage`.
    pub fn from_wire_bytes(
        written: &[u8],
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, EntryReadError> {
        Self::from_wire_bytes_bounded(
            written,
            crate::bounds::ReplayLimits {
                input_bytes: u64::MAX,
            },
            bounds,
            storage,
        )
        .map_err(|error| match error {
            BoundedWitnessReadError::Value(fault) => EntryReadError::Fault(fault),
            BoundedWitnessReadError::LocatedValue { fault, .. } => EntryReadError::Fault(fault),
            BoundedWitnessReadError::Bound(_) => EntryReadError::Fault(EntryFault::Json),
            BoundedWitnessReadError::Stopped(stop) => EntryReadError::Stopped(stop),
        })
    }

    /// Read converted native witness bytes under the actual replay ceiling.
    #[doc(hidden)]
    #[implements("FR-862-AC-11", "FR-862-AC-13", "FR-862-AC-14")]
    pub fn from_wire_bytes_bounded(
        written: &[u8],
        limits: crate::bounds::ReplayLimits,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, BoundedWitnessReadError> {
        use BoundedWitnessReadError::{Bound, Value};
        crate::bounds::BoundExceeded::check(written.len(), limits).map_err(Bound)?;
        let document = read(written, limits.input_bytes).map_err(|_| Value(EntryFault::Json))?;
        let canonical = to_vec(&document.root(), Limits::new(limits.input_bytes)).map_err(
            |error| match error {
                CanonicalError::Limit(limit) => Bound(crate::bounds::BoundExceeded {
                    bound: limits.input_bytes,
                    actual: u128::from(limit.required),
                }),
                _ => Value(EntryFault::Json),
            },
        )?;
        let mut visit = 0;
        let mut record_field_name = None;
        let mut collections = Vec::new();
        let value = build_located(
            document.root(),
            &mut visit,
            &mut collections,
            &mut record_field_name,
            &WireLimits::new(bounds, storage),
        )
        .map_err(|error| match error {
            EntryReadError::Fault(fault) => BoundedWitnessReadError::LocatedValue {
                fault,
                visit,
                record_field_name,
            },
            EntryReadError::Stopped(stop) => BoundedWitnessReadError::Stopped(stop),
        })?;
        let mut collection = None;
        check_collections_located(
            &canonical,
            &mut collection,
            &WireLimits::new(bounds, storage),
        )
        .map_err(|error| match error {
            EntryReadError::Stopped(stop) => BoundedWitnessReadError::Stopped(stop),
            EntryReadError::Fault(fault) => match collection {
                Some(index) => BoundedWitnessReadError::LocatedValue {
                    fault,
                    visit: collections[index],
                    record_field_name: None,
                },
                None => Value(fault),
            },
        })?;
        Ok(value)
    }

    test_support_public!(pub(crate),
    /// The value text `escaped`, read as one value (FR-070 "Decode").
    #[ix_trace_rs::string_edge]
    fn from_value_text(
        escaped: &str,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, EntryReadError> {
        let w = WireLimits::new(bounds, storage);
        let bytes = unescape(escaped, &w)?;
        let document = read(&bytes, u64::MAX).map_err(|_| EntryFault::Json)?;
        let canonical =
            to_vec(&document.root(), Limits::new(u64::MAX)).map_err(|_| EntryFault::Json)?;
        if compare_slices(&canonical, &bytes, &w)? != std::cmp::Ordering::Equal {
            return Err(EntryFault::NotJcs.into());
        }
        let value = build(document.root(), &w)?;
        check_collections(&bytes, &w)?;
        Ok(value)
    }
    );
}

// ---------------------------------------------------------------------------
// Decoding.
// ---------------------------------------------------------------------------

/// Reverse the four replacements. A `%` that begins none of them, an escape
/// in lowercase hex, and a raw `;`, `<` or `>` (which no escaped text holds)
/// are refused.
fn unescape(text: &str, w: &WireLimits<'_>) -> Result<Vec<u8>, EntryReadError> {
    let bytes = text.as_bytes();
    let mut out = Vec::with_capacity(bytes.len());
    let mut index = 0;
    while let Some(&byte) = bytes.get(index) {
        w.bounds.poll()?;
        match byte {
            b'%' => {
                let replaced = match bytes.get(index + 1..index + 3) {
                    Some(b"25") => b'%',
                    Some(b"3B") => b';',
                    Some(b"3C") => b'<',
                    Some(b"3E") => b'>',
                    _ => return Err(EntryFault::Escape.into()),
                };
                out.push(replaced);
                index += 3;
            }
            b';' | b'<' | b'>' => return Err(EntryFault::Escape.into()),
            other => {
                out.push(other);
                index += 1;
            }
        }
    }
    Ok(out)
}

/// The members of `node` when it is an object holding exactly `names`.
fn exact_object<'d>(
    node: NodeRef<'d>,
    names: &[&str],
) -> Result<Vec<(&'d str, NodeRef<'d>)>, EntryFault> {
    let Node::Object(members) = node.node() else {
        return Err(EntryFault::Shape);
    };
    let members: Vec<_> = members.collect();
    let exact = members.len() == names.len()
        && names
            .iter()
            .all(|name| members.iter().any(|(member, _)| member == name));
    if exact {
        Ok(members)
    } else {
        Err(EntryFault::Shape)
    }
}

fn member<'d>(members: &[(&str, NodeRef<'d>)], name: &str) -> Result<NodeRef<'d>, EntryFault> {
    members
        .iter()
        .find(|(member, _)| *member == name)
        .map(|(_, node)| *node)
        .ok_or(EntryFault::Shape)
}

fn string_member<'d>(members: &[(&str, NodeRef<'d>)], name: &str) -> Result<&'d str, EntryFault> {
    match member(members, name)?.node() {
        Node::String(text) => Ok(text),
        _ => Err(EntryFault::Shape),
    }
}

fn integer_member(
    members: &[(&str, NodeRef<'_>)],
    name: &str,
    w: &WireLimits<'_>,
) -> Result<Integer, EntryReadError> {
    Ok(w.parse_integer(string_member(members, name)?)?
        .ok_or(EntryFault::Spelling)?)
}

fn declaration_member(
    members: &[(&str, NodeRef<'_>)],
    name: &str,
    w: &WireLimits<'_>,
) -> Result<NodeKey, EntryReadError> {
    Ok(
        crate::id_text::node_from_text(string_member(members, name)?, w)?
            .ok_or(EntryFault::Spelling)?,
    )
}

/// Whether `text` is lowercase hex of exactly `digits` digits.
fn lower_hex(text: &str, digits: usize, w: &WireLimits<'_>) -> Result<bool, Stop> {
    if text.len() != digits {
        return Ok(false);
    }
    for byte in text.bytes() {
        w.bounds.poll()?;
        if !matches!(byte, b'0'..=b'9' | b'a'..=b'f') {
            return Ok(false);
        }
    }
    Ok(true)
}

fn bits_member(
    members: &[(&str, NodeRef<'_>)],
    digits: usize,
    w: &WireLimits<'_>,
) -> Result<u64, EntryReadError> {
    let text = string_member(members, "bits")?;
    if !lower_hex(text, digits, w)? {
        return Err(EntryFault::Spelling.into());
    }
    u64::from_str_radix(text, 16).map_err(|_| EntryFault::Spelling.into())
}

/// The rational `numerator`/`denominator` members: reduced, with a positive
/// denominator.
fn rational_members(
    members: &[(&str, NodeRef<'_>)],
    w: &WireLimits<'_>,
) -> Result<(Integer, Integer), EntryReadError> {
    let numerator = integer_member(members, "numerator", w)?;
    let denominator = integer_member(members, "denominator", w)?;
    if denominator.is_zero() || denominator.is_negative() {
        return Err(EntryFault::Spelling.into());
    }
    // Reduced exactly when the kernel's reduction leaves both parts as given.
    let reduced =
        filament_exact::Rational::from_parts(&numerator, &denominator, w.bounds, w.storage)?;
    if *reduced.numerator() == numerator && *reduced.denominator() == denominator {
        Ok((numerator, denominator))
    } else {
        Err(EntryFault::Spelling.into())
    }
}

/// An identity as lowercase hex of whole bytes.
fn identity_bytes(text: &str, w: &WireLimits<'_>) -> Result<Vec<u8>, EntryReadError> {
    if !text.len().is_multiple_of(2) || !lower_hex(text, text.len(), w)? {
        return Err(EntryFault::Spelling.into());
    }
    let mut bytes = Vec::with_capacity(text.len() / 2);
    for start in (0..text.len()).step_by(2) {
        w.bounds.poll()?;
        let byte = text
            .get(start..start + 2)
            .and_then(|pair| u8::from_str_radix(pair, 16).ok())
            .ok_or(EntryFault::Spelling)?;
        bytes.push(byte);
    }
    Ok(bytes)
}

/// What a collection's elements must satisfy.
#[derive(Clone, Copy)]
enum CollectionKind {
    Sequence,
    OrderedSet,
    Set,
    Bag,
}

#[derive(Clone, Copy)]
enum SlotKind {
    Present,
    Absent,
    Null,
}

/// One pending step of [`build`].
enum Step<'d> {
    Visit(NodeRef<'d>),
    Option {
        present: bool,
    },
    Record {
        declaration: NodeKey,
        fields: Vec<(String, SlotKind)>,
    },
    Tuple {
        declaration: NodeKey,
        count: usize,
    },
    Union {
        declaration: NodeKey,
        member: String,
        count: usize,
    },
    Collection {
        kind: CollectionKind,
        count: usize,
        visit: usize,
    },
}

fn array_of<'d>(node: NodeRef<'d>) -> Result<Vec<NodeRef<'d>>, EntryFault> {
    match node.node() {
        Node::Array(items) => Ok(items.collect()),
        _ => Err(EntryFault::Shape),
    }
}

/// A value's byte range in the text.
type Span = (usize, usize);

/// An open array or object while [`check_collections`] scans.
enum Open {
    Array {
        start: usize,
        items: Vec<Span>,
    },
    Object {
        start: usize,
        /// The key just read, until its value arrives.
        key: Option<Span>,
        /// Each member's key, value and, for an array, its items.
        members: Vec<(Span, Span, Option<Vec<Span>>)>,
    },
}

/// Check every `set`, `bag` and `ordered-set` in `bytes`: elements ascending
/// and distinct (`set`), ascending (`bag`) or distinct (`ordered-set`) by
/// their JCS bytes.
///
/// `bytes` is already known to be one canonical JCS document, so each
/// element's bytes are its own span of `bytes`: one scan finds every span,
/// and nothing is encoded again at any nesting depth. The scan runs on an
/// explicit stack.
fn check_collections(bytes: &[u8], w: &WireLimits<'_>) -> Result<(), EntryReadError> {
    check_collections_located(bytes, &mut None, w)
}

#[implements("FR-862-AC-13")]
fn check_collections_located(
    bytes: &[u8],
    location: &mut Option<usize>,
    w: &WireLimits<'_>,
) -> Result<(), EntryReadError> {
    let mut stack: Vec<Open> = Vec::new();
    let mut position = 0;
    let mut next_collection = 0;
    while let Some(&byte) = bytes.get(position) {
        w.bounds.poll()?;
        match byte {
            b'{' => {
                stack.push(Open::Object {
                    start: position,
                    key: None,
                    members: Vec::new(),
                });
                position += 1;
            }
            b'[' => {
                stack.push(Open::Array {
                    start: position,
                    items: Vec::new(),
                });
                position += 1;
            }
            b'}' | b']' => {
                let closed = stack.pop().ok_or(EntryFault::Shape)?;
                position += 1;
                match closed {
                    Open::Array { start, items } => {
                        deliver(&mut stack, (start, position), Some(items))?;
                    }
                    Open::Object { start, members, .. } => {
                        let mut collection = false;
                        let result = check_object(bytes, &members, &mut collection, w);
                        if collection {
                            if matches!(&result, Err(EntryReadError::Fault(_))) {
                                *location = Some(next_collection);
                            }
                            next_collection += 1;
                        }
                        result?;
                        deliver(&mut stack, (start, position), None)?;
                    }
                }
            }
            b',' | b':' => position += 1,
            b'"' => {
                let end = string_end(bytes, position, w)?;
                match stack.last_mut() {
                    Some(Open::Object { key, .. }) if key.is_none() => {
                        *key = Some((position + 1, end - 1));
                    }
                    _ => deliver(&mut stack, (position, end), None)?,
                }
                position = end;
            }
            _ => {
                let mut end = position;
                while let Some(&next) = bytes.get(end) {
                    w.bounds.poll()?;
                    if matches!(next, b',' | b'}' | b']') {
                        break;
                    }
                    end += 1;
                }
                deliver(&mut stack, (position, end), None)?;
                position = end;
            }
        }
    }
    Ok(())
}

/// The end (one past the closing quote) of the string starting at `start`.
fn string_end(bytes: &[u8], start: usize, w: &WireLimits<'_>) -> Result<usize, EntryReadError> {
    let mut position = start + 1;
    while let Some(&byte) = bytes.get(position) {
        w.bounds.poll()?;
        match byte {
            b'\\' => position += 2,
            b'"' => return Ok(position + 1),
            _ => position += 1,
        }
    }
    Err(EntryFault::Json.into())
}

/// Hand a finished value to the array or object holding it.
fn deliver(stack: &mut [Open], span: Span, items: Option<Vec<Span>>) -> Result<(), EntryFault> {
    match stack.last_mut() {
        Some(Open::Array { items: held, .. }) => held.push(span),
        Some(Open::Object { key, members, .. }) => {
            let key = key.take().ok_or(EntryFault::Shape)?;
            members.push((key, span, items));
        }
        None => {}
    }
    Ok(())
}

/// If the closed object is a collection, check its elements.
#[implements("FR-862-AC-13")]
fn check_object(
    bytes: &[u8],
    members: &[(Span, Span, Option<Vec<Span>>)],
    collection: &mut bool,
    w: &WireLimits<'_>,
) -> Result<(), EntryReadError> {
    let Some(((_, _), (start, end), _)) = named_member(bytes, members, b"type", w)? else {
        return Ok(());
    };
    let kind = match bytes.get(*start..*end) {
        Some(b"\"set\"") => CollectionKind::Set,
        Some(b"\"bag\"") => CollectionKind::Bag,
        Some(b"\"ordered-set\"") => CollectionKind::OrderedSet,
        _ => return Ok(()),
    };
    *collection = true;
    let Some((_, _, Some(elements))) = named_member(bytes, members, b"elements", w)? else {
        return Ok(());
    };
    // No order or distinctness check applies below two elements.
    if elements.len() < 2 {
        return Ok(());
    }
    let ordered = match kind {
        CollectionKind::Set | CollectionKind::Bag => {
            let mut ordered = true;
            for pair in elements.windows(2) {
                w.bounds.poll()?;
                let left = bytes.get(pair[0].0..pair[0].1).ok_or(EntryFault::Shape)?;
                let right = bytes.get(pair[1].0..pair[1].1).ok_or(EntryFault::Shape)?;
                let ordering = compare_slices(left, right, w)?;
                let valid = if matches!(kind, CollectionKind::Set) {
                    ordering == std::cmp::Ordering::Less
                } else {
                    ordering != std::cmp::Ordering::Greater
                };
                if !valid {
                    ordered = false;
                    break;
                }
            }
            ordered
        }
        CollectionKind::OrderedSet => {
            let mut distinct = true;
            for index in 0..elements.len() {
                w.bounds.poll()?;
                let left = elements[index];
                let left = bytes.get(left.0..left.1).ok_or(EntryFault::Shape)?;
                for right in &elements[index + 1..] {
                    w.bounds.poll()?;
                    let right = bytes.get(right.0..right.1).ok_or(EntryFault::Shape)?;
                    if compare_slices(left, right, w)? == std::cmp::Ordering::Equal {
                        distinct = false;
                        break;
                    }
                }
                if !distinct {
                    break;
                }
            }
            distinct
        }
        CollectionKind::Sequence => true,
    };
    if ordered {
        Ok(())
    } else {
        Err(EntryFault::Elements.into())
    }
}

fn named_member<'a>(
    bytes: &[u8],
    members: &'a [(Span, Span, Option<Vec<Span>>)],
    name: &[u8],
    w: &WireLimits<'_>,
) -> Result<Option<&'a (Span, Span, Option<Vec<Span>>)>, EntryReadError> {
    for member in members {
        w.bounds.poll()?;
        let ((start, end), _, _) = member;
        if bytes.get(*start..*end) == Some(name) {
            return Ok(Some(member));
        }
    }
    Ok(None)
}

fn compare_slices(
    left: &[u8],
    right: &[u8],
    w: &WireLimits<'_>,
) -> Result<std::cmp::Ordering, EntryReadError> {
    for (left, right) in left.iter().zip(right) {
        w.bounds.poll()?;
        match left.cmp(right) {
            std::cmp::Ordering::Equal => {}
            ordering => return Ok(ordering),
        }
    }
    Ok(left.len().cmp(&right.len()))
}

/// The value `root` holds, read on an explicit heap stack.
fn build(root: NodeRef<'_>, w: &WireLimits<'_>) -> Result<WitnessValue, EntryReadError> {
    build_located(root, &mut 0, &mut Vec::new(), &mut None, w)
}

#[implements("FR-862-AC-13")]
fn build_located(
    root: NodeRef<'_>,
    location: &mut usize,
    collections: &mut Vec<usize>,
    record_field_name: &mut Option<usize>,
    w: &WireLimits<'_>,
) -> Result<WitnessValue, EntryReadError> {
    let mut pending = vec![Step::Visit(root)];
    let mut values: Vec<WitnessValue> = Vec::new();
    let mut next_visit = 0;
    let underflow = || EntryFault::Shape;
    while let Some(step) = pending.pop() {
        match step {
            Step::Visit(node) => {
                *location = next_visit;
                next_visit += 1;
                visit(
                    node,
                    &mut pending,
                    &mut values,
                    *location,
                    record_field_name,
                    w,
                )?;
            }
            Step::Option { present } => {
                let inner = if present {
                    Some(Box::new(values.pop().ok_or_else(underflow)?))
                } else {
                    None
                };
                values.push(WitnessValue::Option(inner));
            }
            Step::Record {
                declaration,
                fields,
            } => {
                let present = fields
                    .iter()
                    .filter(|(_, kind)| matches!(kind, SlotKind::Present))
                    .count();
                let start = values.len().checked_sub(present).ok_or_else(underflow)?;
                let mut built = values.split_off(start).into_iter();
                let fields = fields
                    .into_iter()
                    .map(|(name, kind)| {
                        let slot = match kind {
                            SlotKind::Present => WitnessSlot::Present(built.next()?),
                            SlotKind::Absent => WitnessSlot::Absent,
                            SlotKind::Null => WitnessSlot::Null,
                        };
                        Some(WitnessField { name, slot })
                    })
                    .collect::<Option<Vec<_>>>()
                    .ok_or_else(underflow)?;
                values.push(WitnessValue::Record {
                    declaration,
                    fields,
                });
            }
            Step::Tuple { declaration, count } => {
                let start = values.len().checked_sub(count).ok_or_else(underflow)?;
                let components = values.split_off(start);
                values.push(WitnessValue::Tuple {
                    declaration,
                    components,
                });
            }
            Step::Union {
                declaration,
                member,
                count,
            } => {
                let start = values.len().checked_sub(count).ok_or_else(underflow)?;
                let components = values.split_off(start);
                values.push(WitnessValue::Union {
                    declaration,
                    member,
                    components,
                });
            }
            Step::Collection { kind, count, visit } => {
                // The original collection scanner closes collections in the
                // same child-first order as native construction. Sequences
                // have no canonical collection admission in that scanner.
                if !matches!(kind, CollectionKind::Sequence) {
                    collections.push(visit);
                }
                let start = values.len().checked_sub(count).ok_or_else(underflow)?;
                let elements = values.split_off(start);
                values.push(match kind {
                    CollectionKind::Sequence => WitnessValue::Sequence(elements),
                    CollectionKind::OrderedSet => WitnessValue::OrderedSet(elements),
                    CollectionKind::Set => WitnessValue::Set(elements),
                    CollectionKind::Bag => WitnessValue::Bag(elements),
                });
            }
        }
    }
    match (values.pop(), values.is_empty()) {
        (Some(value), true) => Ok(value),
        _ => Err(EntryFault::Shape.into()),
    }
}

/// FR-056's closed native wire object at `node`: `{"kind":"uuid","text":..}`,
/// `{"kind":"string","text":..}` or `{"kind":"timestamp","nanoseconds":..}`. The form is read; the payload
/// text is admitted when the executor converts the argument.
#[ix_trace_rs::string_edge]
fn visit_native<'d>(
    node: NodeRef<'d>,
    mut members: impl Iterator<Item = (&'d str, NodeRef<'d>)>,
    values: &mut Vec<WitnessValue>,
) -> Result<(), EntryFault> {
    let kind = members
        .find(|(name, _)| *name == "kind")
        .map(|(_, kind)| kind)
        .ok_or(EntryFault::Shape)?;
    let Node::String(kind) = kind.node() else {
        return Err(EntryFault::Shape);
    };
    match kind {
        "uuid" => {
            let members = exact_object(node, &["kind", "text"])?;
            values.push(WitnessValue::Uuid(
                string_member(&members, "text")?.to_owned(),
            ));
        }
        "string" => {
            let members = exact_object(node, &["kind", "text"])?;
            values.push(WitnessValue::String(
                string_member(&members, "text")?.to_owned(),
            ));
        }
        "timestamp" => {
            let members = exact_object(node, &["kind", "nanoseconds"])?;
            values.push(WitnessValue::Timestamp(
                string_member(&members, "nanoseconds")?.to_owned(),
            ));
        }
        _ => return Err(EntryFault::Shape),
    }
    Ok(())
}

/// Read the form at `node`: a leaf is pushed as a value, a composite pushes
/// its parts' visits and then the step that assembles them.
#[ix_trace_rs::string_edge]
#[implements("FR-862-AC-13")]
fn visit<'d>(
    node: NodeRef<'d>,
    pending: &mut Vec<Step<'d>>,
    values: &mut Vec<WitnessValue>,
    location: usize,
    record_field_name: &mut Option<usize>,
    w: &WireLimits<'_>,
) -> Result<(), EntryReadError> {
    w.bounds.poll()?;
    let Node::Object(first) = node.node() else {
        return Err(EntryFault::Shape.into());
    };
    // FR-056's closed UUID and Timestamp wire objects carry a `kind`, not a
    // `type`; they are leaves.
    if !first.clone().any(|(name, _)| name == "type") {
        return Ok(visit_native(node, first.clone(), values)?);
    }
    let tag = first
        .clone()
        .find(|(name, _)| *name == "type")
        .map(|(_, tag)| tag)
        .ok_or(EntryFault::Shape)?;
    let Node::String(tag) = tag.node() else {
        return Err(EntryFault::Shape.into());
    };
    let has_unit = first.clone().any(|(name, _)| name == "unit");
    match tag {
        "boolean" => {
            let members = exact_object(node, &["type", "value"])?;
            let Node::Bool(flag) = member(&members, "value")?.node() else {
                return Err(EntryFault::Shape.into());
            };
            values.push(WitnessValue::Boolean(flag));
        }
        "integer" => {
            let members = exact_object(node, &["type", "value"])?;
            values.push(WitnessValue::ExactInteger(integer_member(
                &members, "value", w,
            )?));
        }
        "enum" => {
            let members = exact_object(node, &["type", "name", "member"])?;
            values.push(WitnessValue::Enum {
                declaration: declaration_member(&members, "name", w)?,
                member: string_member(&members, "member")?.to_owned(),
            });
        }
        "text" => {
            let members = exact_object(node, &["type", "value"])?;
            values.push(WitnessValue::Text(
                string_member(&members, "value")?.to_owned(),
            ));
        }
        "rational" | "decimal" => {
            let rational = tag == "rational";
            let magnitude_names: &[&str] = if rational {
                &["type", "numerator", "denominator"]
            } else {
                &["type", "coefficient", "scale"]
            };
            let names: Vec<&str> = magnitude_names
                .iter()
                .copied()
                .chain(has_unit.then_some("unit"))
                .collect();
            let members = exact_object(node, &names)?;
            let magnitude = if rational {
                let (numerator, denominator) = rational_members(&members, w)?;
                QuantityMagnitude::Rational {
                    numerator,
                    denominator,
                }
            } else {
                QuantityMagnitude::Decimal {
                    coefficient: integer_member(&members, "coefficient", w)?,
                    scale: integer_member(&members, "scale", w)?,
                }
            };
            values.push(if has_unit {
                WitnessValue::Quantity {
                    magnitude,
                    unit: match crate::id_text::unit_from_text(string_member(&members, "unit")?, w)?
                        .ok_or(EntryFault::Spelling)?
                    {
                        crate::id_text::UnitSpelling::Declared(node) => {
                            filament_exact::UnitId::Declared(node)
                        }
                        crate::id_text::UnitSpelling::Compound(unit) => unit,
                    },
                }
            } else {
                match magnitude {
                    QuantityMagnitude::Rational {
                        numerator,
                        denominator,
                    } => WitnessValue::Rational {
                        numerator,
                        denominator,
                    },
                    QuantityMagnitude::Decimal { coefficient, scale } => {
                        WitnessValue::Decimal { coefficient, scale }
                    }
                }
            });
        }
        "float32" => {
            let members = exact_object(node, &["type", "bits"])?;
            let bits =
                u32::try_from(bits_member(&members, 8, w)?).map_err(|_| EntryFault::Spelling)?;
            values.push(WitnessValue::Float32(bits));
        }
        "float64" => {
            let members = exact_object(node, &["type", "bits"])?;
            values.push(WitnessValue::Float64(bits_member(&members, 16, w)?));
        }
        "reference" => {
            let members = exact_object(node, &["type", "universe", "object_type", "identity"])?;
            values.push(WitnessValue::Reference {
                universe: crate::id_text::universe_from_text(
                    string_member(&members, "universe")?,
                    w,
                )?
                .ok_or(EntryFault::Spelling)?,
                object_type: crate::id_text::effective_from_text(
                    string_member(&members, "object_type")?,
                    w,
                )?
                .ok_or(EntryFault::Spelling)?,
                identity: identity_bytes(string_member(&members, "identity")?, w)?,
            });
        }
        "option" => {
            let members = exact_object(node, &["type", "value"])?;
            let inner = member(&members, "value")?;
            let present = !matches!(inner.node(), Node::Null);
            pending.push(Step::Option { present });
            if present {
                pending.push(Step::Visit(inner));
            }
        }
        "record" => {
            let members = exact_object(node, &["type", "name", "fields"])?;
            let declaration = declaration_member(&members, "name", w)?;
            let mut fields = Vec::new();
            let mut present = Vec::new();
            for (index, entry) in array_of(member(&members, "fields")?)?
                .into_iter()
                .enumerate()
            {
                let parts = exact_object(entry, &["name", "value"])?;
                let name = string_member(&parts, "name")
                    .inspect_err(|_| {
                        *record_field_name = Some(index);
                    })?
                    .to_owned();
                let slot = member(&parts, "value")?;
                let kind = match slot.node() {
                    Node::Null => SlotKind::Absent,
                    Node::Object(_) if is_null_slot(slot)? => SlotKind::Null,
                    _ => {
                        present.push(slot);
                        SlotKind::Present
                    }
                };
                fields.push((name, kind));
            }
            pending.push(Step::Record {
                declaration,
                fields,
            });
            pending.extend(present.into_iter().rev().map(Step::Visit));
        }
        "tuple" => {
            let members = exact_object(node, &["type", "name", "components"])?;
            let declaration = declaration_member(&members, "name", w)?;
            let components = array_of(member(&members, "components")?)?;
            pending.push(Step::Tuple {
                declaration,
                count: components.len(),
            });
            pending.extend(components.into_iter().rev().map(Step::Visit));
        }
        "union" => {
            let members = exact_object(node, &["type", "name", "member", "components"])?;
            let declaration = declaration_member(&members, "name", w)?;
            let member_name = string_member(&members, "member")?.to_owned();
            let components = array_of(member(&members, "components")?)?;
            pending.push(Step::Union {
                declaration,
                member: member_name,
                count: components.len(),
            });
            pending.extend(components.into_iter().rev().map(Step::Visit));
        }
        "sequence" | "ordered-set" | "set" | "bag" => {
            let kind = match tag {
                "sequence" => CollectionKind::Sequence,
                "ordered-set" => CollectionKind::OrderedSet,
                "set" => CollectionKind::Set,
                _ => CollectionKind::Bag,
            };
            let members = exact_object(node, &["type", "elements"])?;
            let elements = array_of(member(&members, "elements")?)?;
            pending.push(Step::Collection {
                kind,
                count: elements.len(),
                visit: location,
            });
            pending.extend(elements.into_iter().rev().map(Step::Visit));
        }
        "null" => return Err(EntryFault::Null.into()),
        _ => return Err(EntryFault::Shape.into()),
    }
    Ok(())
}

/// Whether the object `slot` is a `{"type":"null"}` slot rather than a value.
/// A `null`-tagged object with any other member is a shape fault.
#[ix_trace_rs::string_edge]
fn is_null_slot(slot: NodeRef<'_>) -> Result<bool, EntryFault> {
    let Some(tag) = slot.get("type") else {
        return Ok(false);
    };
    if !matches!(tag.node(), Node::String("null")) {
        return Ok(false);
    }
    exact_object(slot, &["type"])?;
    Ok(true)
}

#[cfg(test)]
mod tests;

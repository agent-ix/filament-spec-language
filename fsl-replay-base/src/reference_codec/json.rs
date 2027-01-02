// SPDX-License-Identifier: AGPL-3.0-or-later
//! Convert the shared stack-backed JSON admission without recursive serde reads.

use super::{Admission, ModelKeyError, Provision};
use filament_canonical::{Items, Members, Node, NodeRef, ReadError};
use ix_trace_rs::implements;
use serde_json::{Map, Value};

pub(super) const MALFORMED: &str = "malformed admitted JSON";
pub(super) const DEPTH: &str = "caller JSON depth";

pub(super) struct DeepJson(pub(super) Option<Value>);
impl Drop for DeepJson {
    fn drop(&mut self) {
        if let Some(value) = self.0.take() {
            fsl_foundation::node_wire::discard_node_json(value);
        }
    }
}

pub(super) struct DeepMap(pub(super) Map<String, Value>);
impl std::ops::Deref for DeepMap {
    type Target = Map<String, Value>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
impl std::ops::DerefMut for DeepMap {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}
impl Drop for DeepMap {
    fn drop(&mut self) {
        fsl_foundation::node_wire::discard_node_json(Value::Object(std::mem::take(&mut self.0)));
    }
}
pub(super) struct DeepArray(pub(super) Vec<Value>);
impl std::ops::Deref for DeepArray {
    type Target = Vec<Value>;
    fn deref(&self) -> &Self::Target {
        &self.0
    }
}
impl std::ops::DerefMut for DeepArray {
    fn deref_mut(&mut self) -> &mut Self::Target {
        &mut self.0
    }
}
impl Drop for DeepArray {
    fn drop(&mut self) {
        fsl_foundation::node_wire::discard_node_json(Value::Array(std::mem::take(&mut self.0)));
    }
}

enum Input<'d> {
    Parsed(NodeRef<'d>),
    Borrowed(&'d Value),
}
enum Array<'d> {
    Parsed(Items<'d>),
    Borrowed(std::slice::Iter<'d, Value>),
}
impl Array<'_> {
    fn len(&self) -> usize {
        match self {
            Self::Parsed(items) => items.len(),
            Self::Borrowed(items) => items.len(),
        }
    }
}
impl<'d> Iterator for Array<'d> {
    type Item = Input<'d>;
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Parsed(items) => items.next().map(Input::Parsed),
            Self::Borrowed(items) => items.next().map(Input::Borrowed),
        }
    }
}
enum Object<'d> {
    Parsed(Members<'d>),
    Borrowed(serde_json::map::Iter<'d>),
}
impl<'d> Iterator for Object<'d> {
    type Item = (&'d str, Input<'d>);
    fn next(&mut self) -> Option<Self::Item> {
        match self {
            Self::Parsed(items) => items.next().map(|(key, value)| (key, Input::Parsed(value))),
            Self::Borrowed(items) => items
                .next()
                .map(|(key, value)| (key.as_str(), Input::Borrowed(value))),
        }
    }
}
enum Kind<'d> {
    Null,
    Bool(bool),
    Number(filament_canonical::Number<'d>),
    NativeNumber(&'d serde_json::Number),
    Text(&'d str),
    Array(Array<'d>),
    Object(Object<'d>),
}
impl<'d> Input<'d> {
    fn kind(self) -> Kind<'d> {
        match self {
            Self::Parsed(node) => match node.node() {
                Node::Null => Kind::Null,
                Node::Bool(value) => Kind::Bool(value),
                Node::Number(value) => Kind::Number(value),
                Node::String(value) => Kind::Text(value),
                Node::Array(value) => Kind::Array(Array::Parsed(value)),
                Node::Object(value) => Kind::Object(Object::Parsed(value)),
            },
            Self::Borrowed(node) => match node {
                Value::Null => Kind::Null,
                Value::Bool(value) => Kind::Bool(*value),
                Value::Number(value) => Kind::NativeNumber(value),
                Value::String(value) => Kind::Text(value),
                Value::Array(value) => Kind::Array(Array::Borrowed(value.iter())),
                Value::Object(value) => Kind::Object(Object::Borrowed(value.iter())),
            },
        }
    }
}
// Parsed legacy text and bytes from the original native writer have distinct
// numeric ownership contracts. Borrowed original numbers always use clone.
#[derive(Clone, Copy)]
enum NumberPolicy {
    LegacyText,
    TrustedWrittenInteger,
}

/// A number has no owned original token at its actual structural position.
/// No numeric value or external authority is inferred from this pointer.
#[derive(Debug)]
#[doc(hidden)]
pub enum RecordingJsonBuildError {
    Key(ModelKeyError),
    NumberHintMismatch { pointer: String },
}
impl From<ModelKeyError> for RecordingJsonBuildError {
    fn from(value: ModelKeyError) -> Self {
        Self::Key(value)
    }
}

#[derive(Clone, Copy)]
enum HintPath<'d> {
    Name(&'d str),
    Index(usize),
}
struct NumberHints<'d> {
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    ordinary_item: Option<&'d dyn Fn(usize) -> bool>,
    current: Option<&'d Value>,
    parents: Vec<Option<&'d Value>>,
    path: Vec<HintPath<'d>>,
}
impl<'d> NumberHints<'d> {
    fn new(
        original: &'d Value,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Self {
        Self {
            identity,
            ordinary_item: None,
            current: Some(original),
            parents: Vec::new(),
            path: Vec::new(),
        }
    }
    #[implements("FR-621-AC-33", "FR-621-AC-35")]
    fn uses_ordinary_numbers(&self, admission: &Admission<'_>) -> Result<bool, ModelKeyError> {
        let Some(ordinary_item) = self.ordinary_item else {
            return Ok(false);
        };
        admission.work(1)?;
        let [HintPath::Name(name), HintPath::Index(position), ..] = self.path.as_slice() else {
            return Ok(false);
        };
        admission.work(name.len().min("items".len()) + 1)?;
        if *name != "items" {
            return Ok(false);
        }
        admission.work(1)?;
        let Some(items) = self
            .parents
            .get(1)
            .copied()
            .flatten()
            .and_then(Value::as_array)
        else {
            return Ok(false);
        };
        admission.work(1)?;
        if items.get(*position).is_none() {
            return Ok(false);
        }
        admission.work(1)?;
        Ok(ordinary_item(*position))
    }
    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn enter(&mut self, admission: &Admission<'_>) -> Result<(), ModelKeyError> {
        admission.push(&mut self.parents, self.current)
    }
    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn finish(&mut self, admission: &Admission<'_>) -> Result<(), ModelKeyError> {
        admission.work(1)?;
        self.parents.pop();
        Ok(())
    }
    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn leave_child(&mut self, admission: &Admission<'_>) -> Result<(), ModelKeyError> {
        admission.work(1)?;
        self.path.pop();
        Ok(())
    }
    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn array_child(
        &mut self,
        admission: &Admission<'_>,
        index: usize,
    ) -> Result<(), ModelKeyError> {
        admission.work(1)?;
        self.current = self
            .parents
            .last()
            .copied()
            .flatten()
            .and_then(Value::as_array)
            .and_then(|items| items.get(index));
        admission.push(&mut self.path, HintPath::Index(index))
    }
    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn object_child(
        &mut self,
        admission: &Admission<'_>,
        name: &'d str,
    ) -> Result<(), ModelKeyError> {
        admission.work(1)?;
        let original = self
            .parents
            .last()
            .copied()
            .flatten()
            .and_then(Value::as_object);
        self.current = None;
        if let Some(original) = original {
            let mut members = original.iter();
            loop {
                admission.work(1)?;
                let Some((candidate, value)) = members.next() else {
                    break;
                };
                admission.work(
                    candidate
                        .len()
                        .min(name.len())
                        .checked_add(1)
                        .ok_or(ModelKeyError::SizeOverflow)?,
                )?;
                if candidate == name {
                    self.current = Some(value);
                    break;
                }
            }
        }
        admission.push(&mut self.path, HintPath::Name(name))
    }
    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn pointer(&self, admission: &Admission<'_>) -> Result<String, ModelKeyError> {
        use std::fmt::Write;
        let mut pointer = String::new();
        let mut path = self.path.iter();
        loop {
            admission.work(1)?;
            let Some(token) = path.next() else { break };
            let index_text;
            let text = match token {
                HintPath::Name(text) => *text,
                HintPath::Index(index) => {
                    admission.work(1)?;
                    let digits = if *index == 0 {
                        1
                    } else {
                        index.ilog10() as usize + 1
                    };
                    admission.work(digits)?;
                    admission.reserve(digits)?;
                    let mut text = String::new();
                    text.try_reserve_exact(digits).map_err(|_| {
                        ModelKeyError::Encoding(
                            fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                                requested: digits,
                            },
                        )
                    })?;
                    write!(&mut text, "{index}").expect("admitted String formatting succeeds");
                    index_text = text;
                    &index_text
                }
            };
            pointer = crate::shared_wire::join_pointer_with(
                &[&pointer, "/"],
                Some(text),
                &mut |units| admission.work(units),
                &mut |bytes| {
                    admission.reserve(bytes)?;
                    let mut text = String::new();
                    text.try_reserve_exact(bytes).map_err(|_| {
                        ModelKeyError::Encoding(
                            fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                                requested: bytes,
                            },
                        )
                    })?;
                    Ok(text)
                },
                &mut || ModelKeyError::SizeOverflow,
            )?;
        }
        Ok(pointer)
    }
    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn number(
        &self,
        admission: &Admission<'_>,
        number: filament_canonical::Number<'_>,
    ) -> Result<serde_json::Number, RecordingJsonBuildError> {
        admission.work(1)?;
        if let Some(Value::Number(original)) = self.current {
            let owned = original.as_str();
            let raw = number.text();
            admission.work(
                owned
                    .len()
                    .min(raw.len())
                    .checked_add(1)
                    .ok_or(ModelKeyError::SizeOverflow)?,
            )?;
            if owned == raw {
                return admission.json_number_clone(original).map_err(Into::into);
            }
            if let Some(owned) = admission.json_canonical_hint(original, raw, self.identity)? {
                return Ok(owned);
            }
        }
        // Hinted result bytes follow NativeResult's stricter integer bound;
        // the legacy trusted-writer route retains its inclusive 2^53 contract.
        admission.work(1)?;
        if number.value().abs() > 9_007_199_254_740_991.0 {
            return Err(RecordingJsonBuildError::NumberHintMismatch {
                pointer: self.pointer(admission)?,
            });
        }
        match admission.json_written_integer(number) {
            Ok(value) => Ok(value),
            Err(ModelKeyError::Unsupported(_)) => {
                Err(RecordingJsonBuildError::NumberHintMismatch {
                    pointer: self.pointer(admission)?,
                })
            }
            Err(error) => Err(error.into()),
        }
    }
}

enum Task<'d> {
    Read(Input<'d>, usize),
    Array(Array<'d>, DeepJson, usize),
    Object(Object<'d>, DeepJson, Option<&'d str>, usize),
}

impl Admission<'_> {
    pub(super) fn push<T>(&self, list: &mut Vec<T>, value: T) -> Result<(), ModelKeyError> {
        self.work(1)?;
        if list.len() == list.capacity() {
            let bytes = std::mem::size_of::<T>();
            self.reserve(bytes)?;
            list.try_reserve_exact(1).map_err(|_| {
                ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested: bytes,
                })
            })?;
        }
        list.push(value);
        Ok(())
    }

    /// The configured arbitrary-precision owner exposes its existing storage spelling.
    /// Admission precedes the one owned String clone; no numeric parser runs here.
    #[implements("FR-895-AC-58")]
    pub(super) fn json_number_clone(
        &self,
        number: &serde_json::Number,
    ) -> Result<serde_json::Number, ModelKeyError> {
        self.admit_json_text(number.as_str())?;
        Ok(number.clone())
    }

    /// Materialize only exact integral values from the original canonical writer.
    /// Its integer owner admits magnitudes through 2^53 inclusive; tagged semantic
    /// numeric values remain strings. This never parses arbitrary numeric text.
    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    pub(super) fn json_written_integer(
        &self,
        number: filament_canonical::Number<'_>,
    ) -> Result<serde_json::Number, ModelKeyError> {
        self.work(1)?;
        let value = number.value();
        // Matches the pinned canonical integer writer's exact inclusive bound.
        const MAX_EXACT_WRITTEN_INTEGER: f64 = 9_007_199_254_740_992.0;
        if !value.is_finite() || value.fract() != 0.0 || value.abs() > MAX_EXACT_WRITTEN_INTEGER {
            return Err(ModelKeyError::Unsupported(
                "native-written integral JSON number",
            ));
        }
        #[allow(
            clippy::cast_possible_truncation,
            clippy::cast_sign_loss,
            reason = "The finite integral magnitude is bounded by 2^53, inside u64."
        )]
        let magnitude = value.abs() as u64;
        let negative = value < 0.0;
        let digits = if magnitude == 0 {
            1
        } else {
            magnitude.ilog10() as usize + 1
        } + usize::from(negative);
        self.work(
            digits
                .checked_add(number.text().len())
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        self.reserve(digits)?;
        let materialized = if negative {
            #[allow(
                clippy::cast_possible_wrap,
                reason = "Magnitude is at most 2^53, inside i64."
            )]
            let signed = -(magnitude as i64);
            serde_json::Number::from(signed)
        } else {
            serde_json::Number::from(magnitude)
        };
        // No rounding, exponent respelling or negative-zero acceptance is granted
        // to bytes that did not come from the original canonical integer writer.
        if materialized.as_str() != number.text() {
            return Err(ModelKeyError::Unsupported(
                "native-written integer spelling",
            ));
        }
        Ok(materialized)
    }

    fn admit_json_text(&self, text: &str) -> Result<(), ModelKeyError> {
        self.work(text.len())?;
        self.reserve(text.len())
    }

    fn json_text(&self, text: &str) -> Result<String, ModelKeyError> {
        self.admit_json_text(text)?;
        let mut owned = String::new();
        owned.try_reserve_exact(text.len()).map_err(|_| {
            ModelKeyError::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: text.len(),
            })
        })?;
        owned.push_str(text);
        Ok(owned)
    }

    pub(super) fn json_value(&self, bytes: &[u8]) -> Result<Value, ModelKeyError> {
        self.json_value_with(bytes, NumberPolicy::LegacyText)
    }

    /// Only original native/plain integer writer bytes enter this mode.
    pub(super) fn written_json_value(&self, bytes: &[u8]) -> Result<Value, ModelKeyError> {
        self.json_value_with(bytes, NumberPolicy::TrustedWrittenInteger)
    }

    fn json_value_with(&self, bytes: &[u8], policy: NumberPolicy) -> Result<Value, ModelKeyError> {
        let document = self.admit_document(bytes, u64::MAX)?;
        self.parsed_json(document.root(), policy)
    }

    pub(super) fn admit_document(
        &self,
        bytes: &[u8],
        max_bytes: u64,
    ) -> Result<filament_canonical::Document, ModelKeyError> {
        self.work(bytes.len())?;
        filament_canonical::read_with_reservation(bytes, max_bytes, &mut Provision(self)).map_err(
            |error| match error {
                ReadError::Allocation { requested } => ModelKeyError::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                ),
                ReadError::ReservationDenied { .. } => self
                    .failure
                    .borrow_mut()
                    .take()
                    .unwrap_or(ModelKeyError::Unsupported("canonical reader reservation")),
                ReadError::Limit(_) => ModelKeyError::SizeOverflow,
                ReadError::Malformed { .. }
                | ReadError::NumberOutOfRange { .. }
                | ReadError::DuplicateName { .. } => ModelKeyError::Unsupported(MALFORMED),
                _ => ModelKeyError::Unsupported(MALFORMED),
            },
        )
    }

    pub(super) fn admitted_member(&self, node: NodeRef<'_>) -> Result<Value, ModelKeyError> {
        self.parsed_json(node, NumberPolicy::LegacyText)
    }

    fn parsed_json(&self, node: NodeRef<'_>, policy: NumberPolicy) -> Result<Value, ModelKeyError> {
        self.build_json(Input::Parsed(node), usize::MAX, policy, None)
            .map_err(|error| match error {
                RecordingJsonBuildError::Key(error) => error,
                RecordingJsonBuildError::NumberHintMismatch { .. } => {
                    ModelKeyError::Unsupported(MALFORMED)
                }
            })
    }

    pub(super) fn borrowed_json(
        &self,
        value: &Value,
        max_depth: usize,
    ) -> Result<Value, ModelKeyError> {
        self.build_json(
            Input::Borrowed(value),
            max_depth,
            NumberPolicy::LegacyText,
            None,
        )
        .map_err(|error| match error {
            RecordingJsonBuildError::Key(error) => error,
            RecordingJsonBuildError::NumberHintMismatch { .. } => {
                ModelKeyError::Unsupported(MALFORMED)
            }
        })
    }

    /// Admit an existing owned tree in the same order as the copy path.
    pub(super) fn admit_owned_json(
        &self,
        value: &Value,
        max_depth: usize,
    ) -> Result<(), ModelKeyError> {
        self.walk_json(
            Input::Borrowed(value),
            max_depth,
            NumberPolicy::LegacyText,
            None,
            false,
        )
        .map(drop)
        .map_err(|error| match error {
            RecordingJsonBuildError::Key(error) => error,
            RecordingJsonBuildError::NumberHintMismatch { .. } => {
                ModelKeyError::Unsupported(MALFORMED)
            }
        })
    }

    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    pub(super) fn recording_json_document<'d>(
        &self,
        document: &'d filament_canonical::Document,
        original: &'d Value,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<Value, RecordingJsonBuildError> {
        self.build_json(
            Input::Parsed(document.root()),
            usize::MAX,
            NumberPolicy::TrustedWrittenInteger,
            Some(NumberHints::new(original, identity)),
        )
    }

    /// Ordinary numeric leaves retain their existing serde policy. This selector
    /// is supplied by the original item owner, never by candidate metadata, and
    /// supplies no native provenance or reservation hooks for serde internals.
    #[implements("FR-621-AC-33", "FR-621-AC-35")]
    pub(super) fn recording_json_document_with_ordinary_items<'d>(
        &self,
        document: &'d filament_canonical::Document,
        original: &'d Value,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
        ordinary_item: &'d dyn Fn(usize) -> bool,
    ) -> Result<Value, RecordingJsonBuildError> {
        let mut hints = NumberHints::new(original, identity);
        hints.ordinary_item = Some(ordinary_item);
        self.build_json(
            Input::Parsed(document.root()),
            usize::MAX,
            NumberPolicy::TrustedWrittenInteger,
            Some(hints),
        )
    }

    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn build_json<'d>(
        &self,
        input: Input<'d>,
        max_depth: usize,
        policy: NumberPolicy,
        hints: Option<NumberHints<'d>>,
    ) -> Result<Value, RecordingJsonBuildError> {
        self.walk_json(input, max_depth, policy, hints, true)?
            .ok_or_else(|| ModelKeyError::Unsupported(MALFORMED).into())
    }

    fn walk_json<'d>(
        &self,
        input: Input<'d>,
        max_depth: usize,
        policy: NumberPolicy,
        mut hints: Option<NumberHints<'d>>,
        materialize: bool,
    ) -> Result<Option<Value>, RecordingJsonBuildError> {
        let mut tasks = Vec::new();
        self.push(&mut tasks, Task::Read(input, 0))?;
        let mut result = DeepJson(None);
        while let Some(task) = tasks.pop() {
            self.work(1)?;
            match task {
                Task::Read(node, depth) => {
                    if depth > max_depth {
                        return Err(ModelKeyError::Unsupported(DEPTH).into());
                    }
                    match node.kind() {
                        Kind::Null => result.0 = materialize.then_some(Value::Null),
                        Kind::Bool(value) => result.0 = materialize.then_some(Value::Bool(value)),
                        Kind::NativeNumber(number) => {
                            if materialize {
                                result.0 = Some(Value::Number(self.json_number_clone(number)?));
                            } else {
                                self.admit_json_text(number.as_str())?;
                            }
                        }
                        Kind::Number(number) => {
                            let number = if let Some(hints) = &hints {
                                if hints.uses_ordinary_numbers(self)? {
                                    legacy_json_number(number)?
                                } else {
                                    hints.number(self, number)?
                                }
                            } else {
                                match policy {
                                    NumberPolicy::LegacyText => legacy_json_number(number)?,
                                    NumberPolicy::TrustedWrittenInteger => {
                                        self.json_written_integer(number)?
                                    }
                                }
                            };
                            result.0 = materialize.then_some(Value::Number(number));
                        }
                        Kind::Text(text) => {
                            if materialize {
                                result.0 = Some(Value::String(self.json_text(text)?));
                            } else {
                                self.admit_json_text(text)?;
                            }
                        }
                        Kind::Array(items) => {
                            if let Some(hints) = &mut hints {
                                hints.enter(self)?;
                            }
                            let bytes = items
                                .len()
                                .checked_mul(std::mem::size_of::<Value>())
                                .ok_or(ModelKeyError::SizeOverflow)?;
                            self.reserve(bytes)?;
                            let mut output = DeepJson(None);
                            if materialize {
                                let mut values = Vec::new();
                                values.try_reserve_exact(items.len()).map_err(|_| {
                                    ModelKeyError::Encoding(
                                        fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                                            requested: bytes,
                                        },
                                    )
                                })?;
                                output.0 = Some(Value::Array(values));
                            }
                            self.push(&mut tasks, Task::Array(items, output, depth))?;
                        }
                        Kind::Object(members) => {
                            if let Some(hints) = &mut hints {
                                hints.enter(self)?;
                            }
                            self.push(
                                &mut tasks,
                                Task::Object(
                                    members,
                                    DeepJson(materialize.then(|| Value::Object(Map::new()))),
                                    None,
                                    depth,
                                ),
                            )?;
                        }
                    }
                }
                Task::Array(mut items, mut out, depth) => {
                    if let Some(value) = result.0.take() {
                        if let Some(hints) = &mut hints {
                            hints.leave_child(self)?;
                        }
                        out.0
                            .as_mut()
                            .and_then(Value::as_array_mut)
                            .expect("array frame")
                            .push(value);
                    }
                    match items.next() {
                        Some(child) => {
                            if let Some(hints) = &mut hints {
                                hints.array_child(
                                    self,
                                    out.0
                                        .as_ref()
                                        .and_then(Value::as_array)
                                        .expect("array frame")
                                        .len(),
                                )?;
                            }
                            self.push(&mut tasks, Task::Array(items, out, depth))?;
                            self.push(&mut tasks, Task::Read(child, depth.saturating_add(1)))?;
                        }
                        None => {
                            if let Some(hints) = &mut hints {
                                hints.finish(self)?;
                            }
                            result.0 = out.0.take();
                        }
                    }
                }
                Task::Object(mut members, mut out, name, depth) => {
                    if let Some(name) = name {
                        if let Some(hints) = &mut hints {
                            hints.leave_child(self)?;
                        }
                        self.reserve(
                            std::mem::size_of::<(String, Value)>()
                                .checked_mul(4)
                                .ok_or(ModelKeyError::SizeOverflow)?,
                        )?;
                        if materialize {
                            let key = self.json_text(name)?;
                            let value = result.0.take().expect("completed object child");
                            out.0
                                .as_mut()
                                .and_then(Value::as_object_mut)
                                .expect("object frame")
                                .insert(key, value);
                        } else {
                            self.admit_json_text(name)?;
                        }
                    }
                    match members.next() {
                        Some((name, child)) => {
                            if let Some(hints) = &mut hints {
                                hints.object_child(self, name)?;
                            }
                            self.push(&mut tasks, Task::Object(members, out, Some(name), depth))?;
                            self.push(&mut tasks, Task::Read(child, depth.saturating_add(1)))?;
                        }
                        None => {
                            if let Some(hints) = &mut hints {
                                hints.finish(self)?;
                            }
                            result.0 = out.0.take();
                        }
                    }
                }
            }
        }
        Ok(result.0.take())
    }
}

/// The existing ordinary JSON scalar owner, without native allocation claims.
#[implements("FR-621-AC-33")]
fn legacy_json_number(
    number: filament_canonical::Number<'_>,
) -> Result<serde_json::Number, ModelKeyError> {
    number
        .text()
        .parse()
        .map_err(|_| ModelKeyError::Unsupported(MALFORMED))
}

/// Only the new owned-hint scalar route pays typed canonical writer events.
/// Legacy/Trusted materialization keeps its original reservation owner.
struct HintNumberProvision<'s, 'a>(&'s Admission<'a>);
impl filament_canonical::Reservation for HintNumberProvision<'_, '_> {
    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_canonical::ReservationDenied> {
        self.0.reserve(bytes).map_err(|error| {
            self.0.denied(error);
            filament_canonical::ReservationDenied
        })
    }
    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn request(
        &mut self,
        request: filament_canonical::ReservationRequest,
    ) -> Result<(), filament_canonical::ReservationDenied> {
        let result = match request {
            filament_canonical::ReservationRequest::Work { units, .. } => self.0.work(units),
            filament_canonical::ReservationRequest::Capacity { bytes }
            | filament_canonical::ReservationRequest::Initialized { bytes, .. } => {
                self.0.reserve(bytes)
            }
            _ => Err(ModelKeyError::Unsupported(
                "canonical number admission event",
            )),
        };
        result.map_err(|error| {
            self.0.denied(error);
            filament_canonical::ReservationDenied
        })
    }
}

impl Admission<'_> {
    /// Compare exactly the original NativeResult scalar writer's bytes. Its
    /// public Number getters inspect the original owned token; no candidate
    /// numeric value participates in the comparison.
    #[implements("FR-286-AC-26", "FR-286-AC-32", "FR-895-AC-57", "FR-895-AC-58")]
    fn json_canonical_hint(
        &self,
        original: &serde_json::Number,
        candidate: &str,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<Option<serde_json::Number>, ModelKeyError> {
        let bytes = original.as_str().len();
        // Same integer refusal as foundation::canonical_json::encode_value.
        self.work(bytes)?;
        if let Some(integer) = original.as_i64() {
            if integer.unsigned_abs() > 9_007_199_254_740_991 {
                return Ok(None);
            }
        } else {
            self.work(bytes)?;
            if let Some(integer) = original.as_u64() {
                if integer > 9_007_199_254_740_991 {
                    return Ok(None);
                }
            } else {
                // Pinned is_f64 scans the token and parses only decimal/exponent
                // forms. Wide integers/nonfinite floats never enter Encode's
                // allocating diagnostic branch.
                self.work(bytes.checked_mul(2).ok_or(ModelKeyError::SizeOverflow)?)?;
                if !original.is_f64() {
                    return Ok(None);
                }
            }
        }
        let scalar = Value::Number(self.json_number_clone(original)?);
        // Pinned Value::encode_number invokes at most as_i64, as_u64, is_f64
        // (token scan plus conversion) and as_f64: five bounded token scans.
        // Writer's own work/storage events are separately admitted below.
        self.work(bytes.checked_mul(5).ok_or(ModelKeyError::SizeOverflow)?)?;
        let encoded = self.encode_hint_scalar(&scalar, identity)?;
        self.work(
            encoded
                .len()
                .min(candidate.len())
                .checked_add(1)
                .ok_or(ModelKeyError::SizeOverflow)?,
        )?;
        if encoded == candidate.as_bytes() {
            let Value::Number(number) = scalar else {
                unreachable!("the scalar owns one original Number")
            };
            Ok(Some(number))
        } else {
            Ok(None)
        }
    }

    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn encode_hint_scalar(
        &self,
        scalar: &Value,
        identity: filament_semantic_value::identity_limits::IdentityLimits,
    ) -> Result<Vec<u8>, ModelKeyError> {
        self.poll()?;
        let mut output = super::Output {
            admission: self,
            bytes: Vec::new(),
        };
        let mut provision = HintNumberProvision(self);
        let mut writer = filament_canonical::Writer::with_reservation(
            &mut output,
            filament_canonical::Limits::new(identity.input_bytes),
            &mut provision,
        );
        let encoded = filament_canonical::Encode::encode_into(scalar, &mut writer)
            .and_then(|()| writer.finish().map(|_| ()));
        if let Some(error) = self.failure.borrow_mut().take() {
            return Err(error);
        }
        match encoded {
            Ok(()) => {
                self.poll()?;
                Ok(output.bytes)
            }
            Err(
                error @ (filament_canonical::Error::Limit(_)
                | filament_canonical::Error::Allocation { .. }),
            ) => Err(ModelKeyError::Encoding(
                fsl_foundation::diagnostic::EncodingRefusal::of(&error, identity),
            )),
            Err(filament_canonical::Error::ReservationDenied { .. }) => {
                Err(ModelKeyError::Unsupported("canonical writer reservation"))
            }
            Err(_) => Err(ModelKeyError::Unsupported(
                "the original native scalar number writer",
            )),
        }
    }
}

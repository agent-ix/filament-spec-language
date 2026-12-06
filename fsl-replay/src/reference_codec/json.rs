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
pub(crate) enum RecordingJsonBuildError {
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
    current: Option<&'d Value>,
    parents: Vec<Option<&'d Value>>,
    path: Vec<HintPath<'d>>,
}
impl<'d> NumberHints<'d> {
    fn new(original: &'d Value) -> Self {
        Self {
            current: Some(original),
            parents: Vec::new(),
            path: Vec::new(),
        }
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
                        ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Allocation {
                            requested: digits,
                        })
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
                        ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Allocation {
                            requested: bytes,
                        })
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
                ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Allocation {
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
        let bytes = number.as_str().len();
        self.work(bytes)?;
        self.reserve(bytes)?;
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

    fn json_text(&self, text: &str) -> Result<String, ModelKeyError> {
        self.work(text.len())?;
        self.reserve(text.len())?;
        let mut owned = String::new();
        owned.try_reserve_exact(text.len()).map_err(|_| {
            ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Allocation {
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
        self.work(bytes.len())?;
        let document =
            filament_canonical::read_with_reservation(bytes, u64::MAX, &mut Provision(self))
                .map_err(|error| match error {
                    ReadError::Allocation { requested } => {
                        ModelKeyError::Encoding(fsl_eval::simulation::EncodingRefusal::Allocation {
                            requested,
                        })
                    }
                    ReadError::ReservationDenied { .. } => self
                        .failure
                        .borrow_mut()
                        .take()
                        .unwrap_or(ModelKeyError::Denied),
                    ReadError::Limit(_) => ModelKeyError::SizeOverflow,
                    ReadError::Malformed { .. }
                    | ReadError::NumberOutOfRange { .. }
                    | ReadError::DuplicateName { .. } => ModelKeyError::Unsupported(MALFORMED),
                    _ => ModelKeyError::Unsupported(MALFORMED),
                })?;
        self.build_json(Input::Parsed(document.root()), usize::MAX, policy, None)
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

    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    pub(super) fn recording_json_document<'d>(
        &self,
        document: &'d filament_canonical::Document,
        original: &'d Value,
    ) -> Result<Value, RecordingJsonBuildError> {
        self.build_json(
            Input::Parsed(document.root()),
            usize::MAX,
            NumberPolicy::TrustedWrittenInteger,
            Some(NumberHints::new(original)),
        )
    }

    #[implements("FR-895-AC-57", "FR-895-AC-58")]
    fn build_json<'d>(
        &self,
        input: Input<'d>,
        max_depth: usize,
        policy: NumberPolicy,
        mut hints: Option<NumberHints<'d>>,
    ) -> Result<Value, RecordingJsonBuildError> {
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
                        Kind::Null => result.0 = Some(Value::Null),
                        Kind::Bool(value) => result.0 = Some(Value::Bool(value)),
                        Kind::NativeNumber(number) => {
                            result.0 = Some(Value::Number(self.json_number_clone(number)?))
                        }
                        Kind::Number(number) => {
                            let number = if let Some(hints) = &hints {
                                hints.number(self, number)?
                            } else {
                                match policy {
                                    NumberPolicy::LegacyText => number
                                        .text()
                                        .parse()
                                        .map_err(|_| ModelKeyError::Unsupported(MALFORMED))?,
                                    NumberPolicy::TrustedWrittenInteger => {
                                        self.json_written_integer(number)?
                                    }
                                }
                            };
                            result.0 = Some(Value::Number(number));
                        }
                        Kind::Text(text) => result.0 = Some(Value::String(self.json_text(text)?)),
                        Kind::Array(items) => {
                            if let Some(hints) = &mut hints {
                                hints.enter(self)?;
                            }
                            let bytes = items
                                .len()
                                .checked_mul(std::mem::size_of::<Value>())
                                .ok_or(ModelKeyError::SizeOverflow)?;
                            self.reserve(bytes)?;
                            let mut values = Vec::new();
                            values.try_reserve_exact(items.len()).map_err(|_| {
                                ModelKeyError::Encoding(
                                    fsl_eval::simulation::EncodingRefusal::Allocation {
                                        requested: bytes,
                                    },
                                )
                            })?;
                            self.push(
                                &mut tasks,
                                Task::Array(items, DeepJson(Some(Value::Array(values))), depth),
                            )?;
                        }
                        Kind::Object(members) => {
                            if let Some(hints) = &mut hints {
                                hints.enter(self)?;
                            }
                            self.push(
                                &mut tasks,
                                Task::Object(
                                    members,
                                    DeepJson(Some(Value::Object(Map::new()))),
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
                        let key = self.json_text(name)?;
                        let value = result.0.take().expect("completed object child");
                        out.0
                            .as_mut()
                            .and_then(Value::as_object_mut)
                            .expect("object frame")
                            .insert(key, value);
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
        result
            .0
            .take()
            .ok_or_else(|| ModelKeyError::Unsupported(MALFORMED).into())
    }
}

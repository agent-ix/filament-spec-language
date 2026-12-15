// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-418 certificate source arguments share the carrier's reference owner and budget.

use super::{
    Map, ModelTransition, ReferenceCodec, ReferenceCodecError, ReferenceFailure, ReferenceScope,
    ReferenceScopeExt, Scope, Value,
};
use crate::shared_wire::clock_place::{selector, valid_text, FIELD, PLACE, REFERENCE};
use ix_trace_rs::implements;

#[derive(Clone, Copy)]
pub(super) enum Arguments {
    Typed,
    Source,
}

impl ReferenceScope<'_, '_, '_, '_> {
    /// Encode a certificate source arm, preserving the supplied argument order.
    ///
    /// # Errors
    /// Preserves malformed identities, accounting failures and caller cancellation.
    #[implements("FSpec-FR-418-AC-23")]
    pub fn encode_source_transition(
        &mut self,
        value: &ModelTransition,
    ) -> Result<Value, ReferenceCodecError> {
        self.carrier(|r| {
            r.codec
                .encode_transition_in(value, &mut r.scope, Arguments::Source)
        })
    }
}

impl<'m> ReferenceCodec<'_, 'm, '_> {
    #[ix_trace_rs::string_edge]
    #[implements("FSpec-FR-418-AC-23")]
    pub(super) fn argument(
        &self,
        form: Arguments,
        value: &Value,
        restore: bool,
        scope: &mut Scope<'_, 'm>,
    ) -> Result<Value, ReferenceCodecError> {
        if let Arguments::Source = form {
            match scope.source_kind(value)? {
                "clock_place" => {
                    let place = scope.closed(value, &PLACE)?;
                    let mut out = Map::new();
                    scope.copy_text(&mut out, place, "type")?;
                    let owner =
                        scope.member("object", |s| self.reference(&place["object"], restore, s))?;
                    scope.put(&mut out, "object", owner)?;
                    let field = scope.member("field", |s| s.text_pair(&place["field"], FIELD))?;
                    scope.put(&mut out, "field", field)?;
                    let path = scope.member("path", |s| s.clock_path(&place["path"]))?;
                    scope.put(&mut out, "path", path)?;
                    return Ok(Value::Object(out));
                }
                "clock_reference" => return scope.text_pair(value, REFERENCE),
                _ => {}
            }
        }
        self.value(value, restore, 0, scope)
    }
}

impl Scope<'_, '_> {
    #[implements("FSpec-FR-418-AC-23")]
    fn source_kind<'v>(&mut self, value: &'v Value) -> Result<&'v str, ReferenceCodecError> {
        self.member("type", |s| {
            let kind = s.string(&value["type"])?;
            s.work(kind.len())?;
            Ok(kind)
        })
    }

    #[implements("FSpec-FR-418-AC-23")]
    fn copy_text(
        &mut self,
        out: &mut Map<String, Value>,
        input: &Map<String, Value>,
        member: &str,
    ) -> Result<(), ReferenceCodecError> {
        let value = self.member(member, |s| {
            let text = s.string(&input[member])?;
            s.work(text.len())?;
            if !valid_text(member, text) {
                return Err(s.fail(ReferenceFailure::MalformedWire));
            }
            s.text(text)
        })?;
        self.put(out, member, Value::String(value))
    }

    #[implements("FSpec-FR-418-AC-23")]
    fn text_pair(&mut self, value: &Value, names: [&str; 2]) -> Result<Value, ReferenceCodecError> {
        let fields = self.closed(value, &names)?;
        let mut out = Map::new();
        for name in names {
            self.copy_text(&mut out, fields, name)?;
        }
        Ok(Value::Object(out))
    }

    #[implements("FSpec-FR-418-AC-23")]
    fn clock_path(&mut self, value: &Value) -> Result<Value, ReferenceCodecError> {
        let path = value
            .as_array()
            .filter(|path| !path.is_empty())
            .ok_or_else(|| self.fail(ReferenceFailure::MalformedWire))?;
        let mut out = self.array(path.len())?;
        for (index, step) in path.iter().enumerate() {
            self.reserve(20)?;
            out.push(self.member(&index.to_string(), |s| {
                let name = selector(index, s.source_kind(step)?)
                    .ok_or_else(|| s.fail(ReferenceFailure::MalformedWire))?;
                s.text_pair(step, ["type", name])
            })?);
        }
        Ok(Value::Array(out))
    }
}

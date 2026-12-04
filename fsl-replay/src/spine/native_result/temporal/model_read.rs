// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural model-arm members of FR-267's temporal result reader.

use filament_exact::{ObjectId, ObjectReference, UniverseId};
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;
use serde::ser::SerializeStruct;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::EffectiveIdRead;
use crate::shared_wire::{StateLocus, TransitionIdentity};

/// The existing canonical typed reference bound to a model clause's `over`.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelBindingRead {
    #[serde(rename = "type")]
    kind: ReferenceTag,
    #[serde(deserialize_with = "universe")]
    universe: UniverseId,
    object_type: EffectiveIdRead,
    #[serde(deserialize_with = "object_identity")]
    identity: ObjectId,
}

impl ModelBindingRead {
    #[cfg(test)]
    pub(super) fn object_type_ref(&self) -> &EffectiveIdRead {
        &self.object_type
    }

    #[implements("FR-356-AC-14")]
    pub(super) fn replace_object_type(&mut self, object_type: EffectiveIdRead) {
        self.object_type = object_type;
    }

    /// Restore the canonical reference without asserting model membership.
    pub fn typed(&self) -> ObjectReference {
        let ReferenceTag::Reference = self.kind;
        ObjectReference::new(
            self.universe.clone(),
            self.object_type.typed(),
            self.identity.clone(),
        )
    }
}

#[derive(Debug, Deserialize)]
#[serde(rename_all = "kebab-case")]
enum ReferenceTag {
    Reference,
}

fn object_identity<'de, D: Deserializer<'de>>(decoder: D) -> Result<ObjectId, D::Error> {
    let identity = crate::shared_wire::identity_from_wire(&String::deserialize(decoder)?)
        .ok_or_else(|| serde::de::Error::custom("expected lowercase hex identity bytes"))?;
    ObjectId::new(identity).map_err(serde::de::Error::custom)
}

fn universe<'de, D: Deserializer<'de>>(decoder: D) -> Result<UniverseId, D::Error> {
    let value = serde_json::Value::deserialize(decoder)?;
    crate::spine::identity_form::read_universe(&value, &mut crate::spine::run_value::Path::new())
        .map_err(|_| serde::de::Error::custom("expected a closed universe node identity"))
}

/// One structurally checked model step: the transition identity and its
/// post-state key. FSpec FR-393's graph step also writes `type`, and a timed
/// path's step its `delay`; FR-267's temporal result steps write neither.
#[derive(Clone, Debug, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelStepRead {
    /// A graph step's `type`.
    #[serde(rename = "type", default, skip_serializing_if = "Option::is_none")]
    pub kind: Option<StepTag>,
    /// The source operation, task transition or terminal stutter identity.
    pub transition: ModelTransitionRead,
    /// The recorded post-state key, without successor authentication.
    pub post_state: StateLocus,
    /// The time that passes before the transition, as a `Rational` object.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub delay: Option<serde_json::Value>,
}

/// A graph step's `type`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum StepTag {
    /// `step`.
    Step,
}

/// The transition identities a model step names.
#[derive(Clone, Debug)]
pub enum ModelTransitionRead {
    /// The existing closed, typed source-operation identity.
    Transition(ModelTransition),
    /// FSpec FR-181's task-transition identity.
    Task(Box<crate::outcome::TaskTransitionWire>),
    /// The one terminal stutter identity, which carries no other members.
    TerminalStutter,
}

impl<'de> Deserialize<'de> for ModelTransitionRead {
    fn deserialize<D: Deserializer<'de>>(decoder: D) -> Result<Self, D::Error> {
        let value = serde_json::Value::deserialize(decoder)?;
        if value.get("type").and_then(serde_json::Value::as_str) == Some("terminal-stutter") {
            #[derive(Deserialize)]
            #[serde(deny_unknown_fields)]
            struct Terminal {
                #[serde(rename = "type")]
                kind: TerminalTag,
            }
            #[derive(Deserialize)]
            enum TerminalTag {
                #[serde(rename = "terminal-stutter")]
                TerminalStutter,
            }
            let terminal: Terminal =
                serde_json::from_value(value).map_err(serde::de::Error::custom)?;
            let TerminalTag::TerminalStutter = terminal.kind;
            return Ok(Self::TerminalStutter);
        }
        if value.get("type").and_then(serde_json::Value::as_str) == Some("task-transition") {
            return serde_json::from_value(value)
                .map(|task| Self::Task(Box::new(task)))
                .map_err(serde::de::Error::custom);
        }
        read_source_transition(&value)
            .map(Self::Transition)
            .map_err(serde::de::Error::custom)
    }
}

/// A source transition read by the native-result reader: the shared transition
/// identity, whose receiver and arguments must each be one of FSpec FR-181's
/// `TypedValue` shapes. The reader owns this shape check; it does not call the
/// task-product certificate's.
fn read_source_transition(value: &serde_json::Value) -> Result<ModelTransition, String> {
    let identity = TransitionIdentity::read_within(value, quire_canonical::Limits::new(1 << 20))
        .map_err(|defect| defect.to_string())?;
    if let Some(receiver) = value.get("receiver").filter(|receiver| !receiver.is_null()) {
        typed_shape(receiver).map_err(|why| format!("receiver: {why}"))?;
    }
    for (index, argument) in value
        .get("arguments")
        .and_then(serde_json::Value::as_array)
        .into_iter()
        .flatten()
        .enumerate()
    {
        typed_shape(argument).map_err(|why| format!("arguments/{index}: {why}"))?;
    }
    Ok(identity.into_model())
}

/// Whether `value` is a closed object of FR-181's `TypedValue` shapes, nested
/// values included.
fn typed_shape(value: &serde_json::Value) -> Result<(), String> {
    use serde_json::Value;
    let Some(map) = value.as_object() else {
        return Err("not an object".to_owned());
    };
    let kind = map.get("type").and_then(Value::as_str).ok_or("no `type`")?;
    let members: &[&str] = match kind {
        "null" => &["type"],
        "integer" | "boolean" | "text" | "option" => &["type", "value"],
        "float32" | "float64" => &["type", "bits"],
        "rational" => &["type", "numerator", "denominator", "unit"],
        "decimal" => &["type", "coefficient", "scale", "unit"],
        "set" | "bag" | "sequence" | "ordered-set" => &["type", "elements"],
        "record" => &["type", "name", "fields"],
        "tuple" => &["type", "name", "components"],
        "enum" => &["type", "name", "member"],
        "union" => &["type", "name", "member", "components"],
        "reference" => return reference_shape(map),
        other => return Err(format!("unknown type `{other}`")),
    };
    if let Some(unknown) = map.keys().find(|name| !members.contains(&name.as_str())) {
        return Err(format!("unknown member `{unknown}`"));
    }
    let optional = ["unit"];
    if let Some(missing) = members
        .iter()
        .find(|name| !optional.contains(name) && !map.contains_key(**name))
    {
        return Err(format!("missing member `{missing}`"));
    }
    let text = |name: &str| match map.get(name) {
        Some(Value::String(text)) if !text.is_empty() => Ok(()),
        _ => Err(format!("`{name}` is not a non-empty string")),
    };
    let integer = |name: &str| match map.get(name).and_then(Value::as_str) {
        Some(spelling) if spelling.parse::<filament_exact::Integer>().is_ok() => Ok(()),
        _ => Err(format!("`{name}` is not a canonical integer")),
    };
    let unit = || map.get("unit").map_or(Ok(()), |_| text("unit"));
    let bits = |width: usize| match map.get("bits").and_then(Value::as_str) {
        Some(bits)
            if bits.len() == width
                && bits
                    .bytes()
                    .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)) =>
        {
            Ok(())
        }
        _ => Err("`bits` is not lowercase hexadecimal of its width".to_owned()),
    };
    let nested = |name: &str| {
        map.get(name)
            .and_then(Value::as_array)
            .ok_or_else(|| format!("`{name}` is not an array"))?
            .iter()
            .try_for_each(typed_shape)
    };
    match kind {
        "null" => Ok(()),
        "integer" => integer("value"),
        "boolean" => match map.get("value") {
            Some(Value::Bool(_)) => Ok(()),
            _ => Err("`value` is not a boolean".to_owned()),
        },
        "text" => match map.get("value") {
            Some(Value::String(_)) => Ok(()),
            _ => Err("`value` is not a string".to_owned()),
        },
        "option" => match map.get("value") {
            Some(Value::Null) => Ok(()),
            Some(inner) => typed_shape(inner),
            None => Err("no `value`".to_owned()),
        },
        "float32" => bits(8),
        "float64" => bits(16),
        "rational" => {
            integer("numerator")?;
            integer("denominator")?;
            match map["denominator"]
                .as_str()
                .and_then(|text| text.parse::<filament_exact::Integer>().ok())
            {
                Some(denominator) if !denominator.is_zero() && !denominator.is_negative() => {}
                _ => return Err("`denominator` is not positive".to_owned()),
            }
            unit()
        }
        "decimal" => {
            integer("coefficient")?;
            integer("scale")?;
            unit()
        }
        "set" | "bag" | "sequence" | "ordered-set" => nested("elements"),
        "record" => {
            text("name")?;
            for field in map
                .get("fields")
                .and_then(Value::as_array)
                .ok_or("`fields` is not an array")?
            {
                let row = field.as_object().ok_or("a field is not an object")?;
                if row.len() != 2
                    || !matches!(row.get("name"), Some(Value::String(name)) if !name.is_empty())
                {
                    return Err("a field is not a closed name and value".to_owned());
                }
                match row.get("value") {
                    Some(Value::Null) => {}
                    Some(inner) => typed_shape(inner)?,
                    None => return Err("a field has no value".to_owned()),
                }
            }
            Ok(())
        }
        "tuple" => {
            text("name")?;
            nested("components")
        }
        "enum" => {
            text("name")?;
            text("member")
        }
        _ => {
            text("name")?;
            text("member")?;
            nested("components")
        }
    }
}

/// The shape of a typed reference nested in a transition's receiver or
/// arguments: a closed object of a node identity, an effective type form and
/// a non-empty identity text. Wider than [`ModelBindingRead`], which also
/// admits only hexadecimal identities.
fn reference_shape(map: &serde_json::Map<String, serde_json::Value>) -> Result<(), String> {
    use serde_json::Value;
    let members = ["type", "universe", "object_type", "identity"];
    if let Some(name) = map.keys().find(|name| !members.contains(&name.as_str())) {
        return Err(format!("unknown member `{name}`"));
    }
    if let Some(name) = members.iter().find(|name| !map.contains_key(**name)) {
        return Err(format!("missing member `{name}`"));
    }
    let universe = map["universe"]
        .as_object()
        .ok_or("`universe` is not an object")?;
    if universe.len() != 3
        || !matches!(universe.get("ordinal"), Some(Value::Number(count))
            if count.as_u64().is_some_and(|count| count <= super::MAX_COUNT))
        || !matches!(universe.get("package"), Some(Value::String(text)) if !text.is_empty())
        || !matches!(universe.get("path"), Some(Value::Array(_)))
    {
        return Err("`universe` is not a node identity".to_owned());
    }
    if !crate::spine::is_effective_form(&map["object_type"]) {
        return Err("`object_type` is not an effective type".to_owned());
    }
    match &map["identity"] {
        Value::String(text) if !text.is_empty() => Ok(()),
        _ => Err("`identity` is not a non-empty string".to_owned()),
    }
}

impl Serialize for ModelTransitionRead {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        match self {
            Self::Transition(transition) => {
                TransitionIdentity::borrowed(transition).serialize(serializer)
            }
            Self::Task(task) => task.serialize(serializer),
            Self::TerminalStutter => {
                let mut written = serializer.serialize_struct("TerminalStutter", 1)?;
                written.serialize_field("type", "terminal-stutter")?;
                written.end()
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    use super::super::{decode, validate_counterexample, CounterexampleRead, TemporalRecord};
    use super::*;
    use base64::Engine as _;

    // These fixtures establish structural read behavior only. A valid key or
    // reference can still fail the model's separate semantic replay checks.
    fn binding() -> Value {
        let declaration = filament_checked::key::DeclarationKey {
            package: "test/counters".to_owned(),
            node: "test/counters/Counter".to_owned(),
        };
        let node = fsl_semantics::model::key::object_type_node_key(&declaration)
            .expect("the shared model declaration constructor admits this fixture");
        let reference = ObjectReference::new(
            UniverseId::new(node),
            filament_exact::EffectiveId::new(
                None,
                filament_exact::OriginalDeclarationKey::new(declaration.package, declaration.node),
            ),
            ObjectId::new("a").expect("a nonempty authored object identity"),
        );
        let mut written =
            fsl_eval::simulation::model::value_json(&filament_exact::Value::Reference(reference))
                .expect("the existing canonical producer encodes the reference");
        // FSpec FR-181: the UTF-8 bytes of "a" in lowercase hexadecimal.
        written["identity"] = json!("61");
        written
    }

    fn state(octets: &[u8]) -> Value {
        json!({"key": base64::engine::general_purpose::URL_SAFE_NO_PAD.encode(octets)})
    }

    fn step() -> Value {
        json!({"transition": {"type": "transition", "operation": "increment", "receiver": binding(),
            "arguments": [{"type": "integer", "value": "1"}]}, "post_state": state(b"[1,[]]")})
    }

    fn model() -> Value {
        json!({"trace": "model", "kind": "formula", "initial_state": 0,
            "prefix": [step()], "loop": [step()], "over_binding": binding(),
            "fairness": [], "interval": {"lower": "0", "upper": "1"}, "trace_position": 1})
    }

    fn read(
        counterexample: &Value,
        position: u64,
        reason: Option<&str>,
    ) -> Result<CounterexampleRead, String> {
        let kind = if reason.is_some() {
            "undefined"
        } else {
            "violated"
        };
        let record =
            decode(&json!({"kind": kind, "position": position, "counterexample": counterexample}))
                .map_err(|error| error.to_string())?;
        let counterexample = match record {
            TemporalRecord::Violated { counterexample, .. }
            | TemporalRecord::Undefined { counterexample, .. } => counterexample,
            other => panic!("expected a carried counterexample: {other:?}"),
        };
        validate_counterexample(&counterexample, position, reason)
            .map_err(|error| error.to_string())?;
        Ok(counterexample)
    }

    /// FR-267-AC-30, FR-120-AC-39: the model arm reads a source step's written
    /// `node` URI and a written name as that name's JSON string; resolving the
    /// URI to a declaration identity text needs the checked package, which the
    /// native result reader does not hold.
    #[test]
    #[trace("TC-1160", "FR-267-AC-30", "TC-471", "FR-120-AC-39")]
    fn a_source_step_reads_back_its_declaration_identity() {
        for (written, identity) in [
            (
                "ix://test/counters/Counter/increment",
                r#""ix://test/counters/Counter/increment""#,
            ),
            ("tick", r#""tick""#),
        ] {
            let mut value = model();
            value["prefix"][0]["transition"] = json!({"type": "transition", "operation": written,
                "receiver": null, "arguments": []});
            let read = read(&value, 1, None).expect("a structurally valid model counterexample");
            let step = read.model_prefix().next().expect("the prefix step");
            let ModelTransitionRead::Transition(transition) = &step.transition else {
                panic!("a transition");
            };
            assert_eq!(transition.operation(), identity, "{written}");
        }
    }

    #[test]
    #[trace("TC-1160", "FR-267-AC-30")]
    fn model_reader_retains_typed_steps_binding_boundary_and_report_position() {
        let value = model();
        let read = read(&value, 1, None).expect("a structurally valid model counterexample");
        assert!(read.is_model());
        assert_eq!(read.model_initial_state(), Some(0));
        assert_eq!(read.trace_position(), 1);
        assert_eq!(read.interval(), Some(("0", "1")));
        assert_eq!(read.prefix().count(), 0);
        assert_eq!(read.loop_documents().count(), 0);
        assert_eq!(read.model_prefix().count(), 1);
        assert_eq!(read.model_loop().count(), 1);
        let step = read
            .model_prefix()
            .next()
            .expect("the recorded prefix step");
        assert_eq!(
            step.post_state.key_text(),
            value["prefix"][0]["post_state"]["key"].as_str().unwrap()
        );
        assert!(matches!(
            step.transition,
            ModelTransitionRead::Transition(_)
        ));
        let reference = read
            .model_over_binding()
            .expect("the typed binding")
            .typed();
        let encoded = fsl_eval::simulation::model::reference_canonical_text(&reference)
            .expect("canonical reference");
        let mut expected = binding();
        expected["identity"] = json!("a");
        assert_eq!(serde_json::from_str::<Value>(&encoded).unwrap(), expected);
    }

    #[test]
    #[trace("TC-1160", "FR-267-AC-30")]
    fn model_reader_accepts_initial_terminal_empty_prefix() {
        let mut value = model();
        value["prefix"] = json!([]);
        value["loop"] =
            json!([{"transition": {"type": "terminal-stutter"}, "post_state": state(b"[0,[]]")}]);
        value["trace_position"] = json!(0);
        let read = read(&value, 0, None).expect("the initial state can be terminal");
        assert_eq!(read.model_prefix().count(), 0);
        let terminal = read.model_loop().next().expect("one terminal stutter");
        assert!(matches!(
            terminal.transition,
            ModelTransitionRead::TerminalStutter
        ));
        assert_eq!(
            terminal.post_state.key_text(),
            state(b"[0,[]]")["key"].as_str().unwrap()
        );
    }

    #[test]
    #[trace("TC-1160", "FR-267-AC-31")]
    fn model_reader_rejects_null_mistyped_missing_and_out_of_range_required_members() {
        let base = model();
        for member in [
            "trace",
            "kind",
            "initial_state",
            "prefix",
            "loop",
            "over_binding",
            "fairness",
            "interval",
            "trace_position",
        ] {
            let mut value = base.clone();
            value.as_object_mut().unwrap().remove(member);
            assert!(read(&value, 1, None).is_err(), "missing {member}");
        }
        for value in [
            Value::Null,
            json!("0"),
            json!(-1),
            json!(0.5),
            json!(super::super::MAX_COUNT + 1),
        ] {
            let mut counterexample = base.clone();
            counterexample["initial_state"] = value.clone();
            assert!(
                read(&counterexample, 1, None).is_err(),
                "initial_state={value}"
            );
        }
        for value in [
            Value::Null,
            json!({"type": "reference"}),
            json!(true),
            json!({"type": "integer", "value": "1"}),
        ] {
            let mut counterexample = base.clone();
            counterexample["over_binding"] = value.clone();
            assert!(
                read(&counterexample, 1, None).is_err(),
                "over_binding={value}"
            );
        }
        assert!(read(&base, 0, None).unwrap_err().contains("trace_position"));
    }

    #[test]
    #[trace("TC-1160", "FR-267-AC-31")]
    fn model_and_observed_steps_cannot_cross_arms_or_mix_members() {
        let document = json!({"document": {"authority": "test", "identity": "s0"}});
        for member in ["prefix", "loop"] {
            for foreign in [document.clone(), json!({"sample": "0"})] {
                let mut value = model();
                value[member] = json!([foreign]);
                assert!(read(&value, 1, None).unwrap_err().contains(member));
            }
            let mut mixed = model();
            mixed[member][0]["sample"] = json!("0");
            assert!(read(&mixed, 1, None).is_err(), "mixed {member} step");
        }
        let observed = json!({"trace": "observed", "kind": "formula", "initial_state": null,
            "prefix": [document], "loop": [], "over_binding": null,
            "fairness": [], "interval": null, "trace_position": 0});
        let parsed = read(&observed, 0, None).expect("the observed control");
        assert!(!parsed.is_model());
        assert_eq!(parsed.prefix().collect::<Vec<_>>(), [("test", "s0")]);
        for member in ["prefix", "loop"] {
            let mut value = observed.clone();
            value[member] = json!([step()]);
            assert!(
                read(&value, 0, None).is_err(),
                "observed {member} model step"
            );
        }
        for (member, replacement) in [("initial_state", json!(0)), ("over_binding", binding())] {
            let mut value = observed.clone();
            value[member] = replacement;
            assert!(read(&value, 0, None).is_err(), "observed {member}");
        }
    }

    #[test]
    #[trace("TC-1160", "FR-267-AC-31")]
    fn model_reader_rejects_malformed_keys_and_transition_payloads() {
        for key in ["YQ==", "YR", "+/8", "a", "*"] {
            let mut value = model();
            value["prefix"][0]["post_state"]["key"] = json!(key);
            assert!(
                read(&value, 1, None).unwrap_err().contains("key"),
                "key {key}"
            );
        }
        for member in ["type", "operation", "receiver", "arguments"] {
            let mut value = model();
            value["prefix"][0]["transition"]
                .as_object_mut()
                .unwrap()
                .remove(member);
            assert!(
                read(&value, 1, None).is_err(),
                "missing transition {member}"
            );
        }
        for (member, replacement) in [
            ("operation", json!("")),
            ("receiver", json!({"type":"integer","value":1})),
            ("arguments", json!([{"type":"unknown"}])),
        ] {
            let mut value = model();
            value["prefix"][0]["transition"][member] = replacement;
            assert!(
                read(&value, 1, None).is_err(),
                "malformed transition {member}"
            );
        }
        for pointer in [
            "/extra",
            "/prefix/0/extra",
            "/prefix/0/post_state/extra",
            "/prefix/0/transition/extra",
            "/over_binding/extra",
        ] {
            let mut value = model();
            let (parent, name) = pointer.rsplit_once('/').unwrap();
            value
                .pointer_mut(parent)
                .unwrap()
                .as_object_mut()
                .unwrap()
                .insert(name.to_owned(), json!(true));
            assert!(read(&value, 1, None).is_err(), "unknown member {pointer}");
        }
        let mut value = model();
        value["loop"][0]["transition"] = json!({"type": "terminal-stutter", "operation": "extra"});
        assert!(read(&value, 1, None).is_err(), "closed terminal identity");
    }

    /// The source step's receiver is any FR-181 typed value, not only a
    /// reference: honest receivers of each kind are read back, and a forged
    /// one that is shaped like a typed value but is not one is refused.
    #[test]
    #[trace("TC-1160", "FR-267-AC-31")]
    fn a_source_step_receiver_keeps_every_typed_value_form() {
        let honest = [
            binding(),
            json!({"type": "text", "value": "x"}),
            json!({"type": "integer", "value": "1"}),
            json!({"type": "set", "elements": [{"type": "boolean", "value": true}]}),
            json!({"type": "option", "value": null}),
        ];
        for receiver in honest {
            let mut value = model();
            value["prefix"][0]["transition"]["receiver"] = receiver.clone();
            assert!(read(&value, 1, None).is_ok(), "honest receiver {receiver}");
        }
        let mut no_identity = binding();
        no_identity["identity"] = json!("");
        let mut extra = binding();
        extra["extra"] = json!(1);
        let mut no_universe = binding();
        no_universe.as_object_mut().unwrap().remove("universe");
        let forged = [
            no_identity,
            extra,
            no_universe,
            json!({"type": "integer", "value": 1}),
            json!({"type": "set", "elements": [{"type": "unknown"}]}),
            json!({"type": "text"}),
        ];
        for receiver in forged {
            let mut value = model();
            value["prefix"][0]["transition"]["receiver"] = receiver.clone();
            assert!(read(&value, 1, None).is_err(), "forged receiver {receiver}");
        }
    }

    #[test]
    #[trace("TC-1160", "FR-267-AC-30", "FR-267-AC-31")]
    fn model_undefined_reader_requires_its_finite_prefix_state_key_and_cause() {
        let mut value = model();
        value["kind"] = json!({"type": "undefined-evaluation", "where": {
            "position": 1, "state_key": state(b"[1,[]]"), "locus": {"formula_node": 0}}, "cause": "division-by-zero"});
        value["loop"] = json!([]);
        value["interval"] = Value::Null;
        let parsed =
            read(&value, 1, Some("division-by-zero")).expect("a finite model undefined prefix");
        assert_eq!(
            parsed
                .undefined_state()
                .expect("the model locus")
                .key_text(),
            state(b"[1,[]]")["key"].as_str().unwrap()
        );
        for identity in [
            json!({"document": {"authority": "test", "identity": "s0"}}),
            json!({"sample": "1"}),
        ] {
            let mut changed = value.clone();
            let point = changed["kind"]["where"].as_object_mut().unwrap();
            point.remove("state_key");
            point.extend(identity.as_object().unwrap().clone());
            assert!(
                read(&changed, 1, Some("division-by-zero")).is_err(),
                "observed undefined locus"
            );
        }
        let mut changed = value.clone();
        changed["kind"]["where"]["state_key"] = state(b"[2,[]]");
        assert!(
            read(&changed, 1, Some("division-by-zero")).is_err(),
            "wrong final prefix key"
        );
        assert!(
            read(&value, 1, Some("none-value")).is_err(),
            "wrong recorded cause"
        );
        changed = value.clone();
        changed["loop"] = json!([step()]);
        assert!(
            read(&changed, 1, Some("division-by-zero")).is_err(),
            "undefined loop"
        );
        changed = value;
        changed["prefix"] = json!([]);
        changed["trace_position"] = json!(0);
        changed["kind"]["where"]["position"] = json!(0);
        assert!(
            read(&changed, 0, Some("division-by-zero")).is_ok(),
            "undefined at the initial state"
        );
    }
}

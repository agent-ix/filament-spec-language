// SPDX-License-Identifier: AGPL-3.0-or-later
//! Validate complete FR-433 steps against the projections that wrote them.
//! State-dependent equality is decided later by replay.

use super::{escape, DefectKind, TraceDefect};
use fsl_eval::simulation::protocol::wire_shape::{self, Kind, Object};
use fsl_replay_base::shared_wire::validate_protocol_value;
use ix_trace_rs::implements;
use serde_json::Value;
use DefectKind::{InvalidValue, MissingMember, UnknownMember, WrongValueKind};

#[implements("FR-941-AC-10")]
pub(super) fn transition(position: usize, value: &Value) -> Result<(), TraceDefect> {
    let check = Check(position);
    let step = check.text_member(value, "transition", "step")?;
    let shape = wire_shape::transition(step)
        .ok_or_else(|| check.defect(InvalidValue, "transition/step"))?;
    check.object(value, "transition", shape)
}

#[implements("FR-941-AC-10")]
pub(super) fn send_record(
    position: usize,
    value: &Value,
    interval: bool,
) -> Result<(), TraceDefect> {
    Check(position).object(value, "send_record", wire_shape::send_record(interval))
}

struct Check(usize);

impl Check {
    #[implements("FR-941-AC-10")]
    fn defect(&self, kind: DefectKind, path: &str) -> TraceDefect {
        TraceDefect::in_step(kind, self.0, path)
    }

    #[implements("FR-941-AC-10")]
    fn text_member<'a>(
        &self,
        value: &'a Value,
        path: &str,
        member: &str,
    ) -> Result<&'a str, TraceDefect> {
        let object = value
            .as_object()
            .ok_or_else(|| self.defect(WrongValueKind, path))?;
        let at = || format!("{path}/{member}");
        object
            .get(member)
            .ok_or_else(|| self.defect(MissingMember, &at()))?
            .as_str()
            .ok_or_else(|| self.defect(WrongValueKind, &at()))
    }

    #[implements("FR-941-AC-10")]
    fn object(&self, value: &Value, path: &str, shape: Object) -> Result<(), TraceDefect> {
        let object = value
            .as_object()
            .ok_or_else(|| self.defect(WrongValueKind, path))?;
        if let Some(tag) = shape.tag {
            if self.text_member(value, path, "type")? != tag {
                return Err(self.defect(InvalidValue, &format!("{path}/type")));
            }
        }
        for field in shape.fields {
            let at = format!("{path}/{}", field.name);
            match object.get(field.name) {
                Some(child) => self.check(child, &at, field.kind)?,
                None if field.optional => {}
                None => return Err(self.defect(MissingMember, &at)),
            }
        }
        for name in object.keys() {
            if !(shape.tag.is_some() && name == "type")
                && !shape.fields.iter().any(|field| field.name == name)
            {
                return Err(self.defect(UnknownMember, &format!("{path}/{}", escape(name))));
            }
        }
        Ok(())
    }

    #[implements("FR-941-AC-10")]
    fn typed(&self, value: &Value, path: &str) -> Result<(), TraceDefect> {
        validate_protocol_value(value, path)
            .map_err(|defect| self.defect(DefectKind::from(defect.kind), &defect.pointer))
    }

    #[implements("FR-941-AC-10")]
    fn check(&self, value: &Value, path: &str, kind: Kind) -> Result<(), TraceDefect> {
        let wrong = || self.defect(WrongValueKind, path);
        match kind {
            Kind::Text | Kind::Ordinal | Kind::Outcome | Kind::Ordering => {
                let text = value.as_str().ok_or_else(wrong)?;
                let valid = match kind {
                    Kind::Ordinal => {
                        text == "0"
                            || (!text.starts_with('0')
                                && !text.is_empty()
                                && text.bytes().all(|b| b.is_ascii_digit()))
                    }
                    Kind::Outcome => wire_shape::outcome(text),
                    Kind::Ordering => wire_shape::ordering(text),
                    _ => !text.is_empty(),
                };
                if !valid {
                    return Err(self.defect(InvalidValue, path));
                }
            }
            Kind::Reference => {
                if self.text_member(value, path, "type")? != "reference" {
                    return Err(self.defect(InvalidValue, &format!("{path}/type")));
                }
                self.typed(value, path)?;
            }
            Kind::Typed => self.typed(value, path)?,
            Kind::Object(shape) => self.object(value, path, shape)?,
            Kind::Choice => {
                self.object(value, path, wire_shape::MEMORY_CHOICE_OBJECT)?;
                if value.as_object().is_some_and(|map| map.is_empty()) {
                    return Err(self.defect(InvalidValue, path));
                }
            }
            Kind::Displaced => {
                if !value.is_null() {
                    self.object(value, path, wire_shape::QUEUE)?;
                }
            }
            Kind::Arguments | Kind::Steps | Kind::Entries => {
                for (index, item) in value.as_array().ok_or_else(wrong)?.iter().enumerate() {
                    let at = format!("{path}/{index}");
                    if matches!(kind, Kind::Arguments) {
                        self.typed(item, &at)?;
                    } else {
                        let row = if matches!(kind, Kind::Steps) {
                            wire_shape::path_step(item.get("template").is_some())
                        } else {
                            wire_shape::ENTRY
                        };
                        self.object(item, &at, row)?;
                    }
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::{send_record, transition};
    use ix_trace_rs::trace;
    use serde_json::json;

    #[trace("FR-941-AC-10")]
    #[test]
    fn displacement_keeps_the_whole_queue_entry() {
        let payload = json!({"type":"boolean","value":true});
        let message = json!({"type":"message-occurrence","instance":"0","node":"Main/S",
            "path":{"type":"thread-path","instance":"0","steps":[]}, "ordinal":"0"});
        let mut record = json!({"type":"send-record","channel":"Flow::Order","payload":payload,
            "count":"1","pending":"0","entries":[{"outcome":"accepted",
            "displaced":{"type":"queue-entry","message":message,"delivery":"0","payload":payload}}]});
        send_record(2, &record, true).expect("one displaced copy");
        record["entries"][0]["displaced"]["delivery"] = json!(false);
        let defect = send_record(2, &record, true).expect_err("a decimal is text");
        assert_eq!(defect.cause(), "wrong-value-kind");
        assert_eq!(
            defect.path(),
            "/prefix/2/send_record/entries/0/displaced/delivery"
        );
    }

    #[trace("FR-941-AC-10")]
    #[test]
    fn compensation_keeps_the_actor_but_never_an_application_on_failure() {
        let mut step = json!({"type":"protocol-transition","step":"cfail","template":"Pay::Refund",
            "thread":{"type":"thread-path","instance":"0",
                "steps":[{"template":"Pay::Refund","ordinal":"0"}]},
            "registration":{"type":"registration","template":"Pay::Refund","ordinal":"0",
                "thread":{"type":"thread-path","instance":"0","steps":[]}},
            "actor":{"type":"reference","identity":"31",
                "universe":{"ordinal":0,"package":"pay","path":["Account"]},
                "object_type":{"owner_effective_type":null,
                    "original":{"package":"pay","node":"ix://pay/Account"}}},
            "record":{"type":"boolean","value":true}});
        transition(1, &step).expect("a replicated role can report failure");
        step["operation"] = json!("Pay::refund");
        let defect = transition(1, &step).expect_err("no application identity");
        assert_eq!(defect.cause(), "unknown-member");
        assert_eq!(defect.path(), "/prefix/1/transition/operation");
        step.as_object_mut().unwrap().remove("operation");
        let mut nested = step.clone();
        nested["actor"]["universe"]["path"][0] = json!({"package":"pay","path":[]});
        let defect = transition(1, &nested).expect_err("nested node requires an ordinal");
        assert_eq!(defect.cause(), "missing-member");
        assert_eq!(
            defect.path(),
            "/prefix/1/transition/actor/universe/path/0/ordinal"
        );
        step["actor"]["object_type"]["original"]["a~/b"] = json!(1);
        let defect = transition(1, &step).expect_err("closed declaration key");
        assert_eq!(defect.cause(), "unknown-member");
        assert_eq!(
            defect.path(),
            "/prefix/1/transition/actor/object_type/original/a~0~1b"
        );
    }
}

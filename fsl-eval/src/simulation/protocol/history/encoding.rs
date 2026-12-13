// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual native queue-order bytes, independent of retained runtime Value data.

use ix_trace_rs::implements;

use std::fmt::Write as _;

use filament_canonical::{Encode, Error, Sink, Writer};

use super::admission::{Admission, ProjectionStop};
use super::driver;
use super::native::Native;
use super::producer::{ProducerIndex, Producers};
use crate::simulation::model::encode::{bounded, SingleOwnerRunBudget};
use crate::simulation::protocol::identity::{MessageOccurrence, PathStep};
use crate::simulation::protocol::ProtocolRefusal;

/// The original queue-entry JSON recipe wraps the shared original borrowed
/// Value projection; typed payload/provenance stay in the sender producer.
pub(super) fn queue_entry(
    native: &Native<'_, '_, '_>,
    message: &MessageOccurrence,
    delivery: u64,
    sender: ProducerIndex,
    producers: &Producers<'_>,
) -> Result<Vec<u8>, super::native::Stop> {
    let payload = producers
        .value(sender)?
        .ok_or_else(|| ProtocolRefusal::fault("a-queued-send-retains-its-native-payload"))?;
    queue_bytes(
        payload,
        native.model.typing(),
        native.identity,
        message,
        delivery,
        native.owner,
    )
    .map_err(Into::into)
}

#[implements("FR-226-AC-13")]
fn queue_bytes(
    payload: &filament_exact::Value,
    typing: crate::simulation::model::encode::Typing<'_>,
    identity: filament_semantic_value::identity_limits::IdentityLimits,
    message: &MessageOccurrence,
    delivery: u64,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<Vec<u8>, ProjectionStop> {
    let cancel = owner.cancellation_token();
    let delivery = decimal(delivery, owner)?;
    let instance = decimal(message.instance(), owner)?;
    let ordinal = decimal(message.ordinal(), owner)?;
    let path_instance = decimal(message.path().instance, owner)?;
    let mut steps = driver::capacity(message.path().steps.len(), owner)?;
    for step in &message.path().steps {
        let ready = decimal(step.ordinal(), owner)?;
        driver::push_ready(&mut steps, ready, 256, owner)?;
    }
    let envelope = QueueEntry {
        message,
        delivery: &delivery,
        instance: &instance,
        ordinal: &ordinal,
        path_instance: &path_instance,
        step_ordinals: &steps,
    };
    envelope.admit(owner)?;
    let mut admission = Admission::new(owner);
    let encoded = bounded::value_bytes_with_envelope(
        payload,
        typing,
        identity,
        &mut SingleOwnerRunBudget::new(&mut admission),
        &cancel,
        &envelope,
    );
    admission.finish(encoded)
}

struct QueueEntry<'a> {
    message: &'a MessageOccurrence,
    delivery: &'a str,
    instance: &'a str,
    ordinal: &'a str,
    path_instance: &'a str,
    step_ordinals: &'a [String],
}

impl QueueEntry<'_> {
    fn admit(
        &self,
        owner: &fsl_foundation::budget::DiagnosticBudget,
    ) -> Result<(), ProjectionStop> {
        names(owner, &["delivery", "message", "payload", "type"])?;
        names(owner, &["instance", "node", "ordinal", "path", "type"])?;
        names(owner, &["instance", "steps", "type"])?;
        for text in [
            self.delivery,
            self.instance,
            self.ordinal,
            self.path_instance,
            self.message.node(),
            "queue-entry",
            "message-occurrence",
            "thread-path",
        ] {
            driver::work(owner, text.len())?;
        }
        for (step, ordinal) in self.message.path().steps.iter().zip(self.step_ordinals) {
            driver::work(owner, ordinal.len())?;
            match step {
                PathStep::Branch { node, branch, .. } => {
                    names(owner, &["branch", "node", "ordinal"])?;
                    driver::work(owner, node.len())?;
                    driver::work(owner, branch.len())?;
                }
                PathStep::Compensation { template, .. } => {
                    names(owner, &["ordinal", "template"])?;
                    driver::work(owner, template.len())?;
                }
            }
        }
        Ok(())
    }
}

impl bounded::ValueEnvelope for QueueEntry<'_> {
    fn encode<S: Sink + ?Sized, V: Encode + ?Sized>(
        &self,
        w: &mut Writer<'_, S>,
        payload: &V,
    ) -> Result<(), Error> {
        if self.message.path().steps.len() != self.step_ordinals.len() {
            return Err(Error::Internal {
                invariant: "every native path step has its admitted original ordinal text",
            });
        }
        w.begin_object()?;
        w.name("delivery")?;
        w.string(self.delivery)?;
        w.name("message")?;
        w.begin_object()?;
        w.name("instance")?;
        w.string(self.instance)?;
        w.name("node")?;
        w.string(self.message.node())?;
        w.name("ordinal")?;
        w.string(self.ordinal)?;
        w.name("path")?;
        w.begin_object()?;
        w.name("instance")?;
        w.string(self.path_instance)?;
        w.name("steps")?;
        w.begin_array()?;
        for (step, ordinal) in self.message.path().steps.iter().zip(self.step_ordinals) {
            w.begin_object()?;
            match step {
                PathStep::Branch { node, branch, .. } => {
                    w.name("branch")?;
                    w.string(branch)?;
                    w.name("node")?;
                    w.string(node)?;
                    w.name("ordinal")?;
                    w.string(ordinal)?;
                }
                PathStep::Compensation { template, .. } => {
                    w.name("ordinal")?;
                    w.string(ordinal)?;
                    w.name("template")?;
                    w.string(template)?;
                }
            }
            w.end_object()?;
        }
        w.end_array()?;
        w.name("type")?;
        w.string("thread-path")?;
        w.end_object()?;
        w.name("type")?;
        w.string("message-occurrence")?;
        w.end_object()?;
        w.name("payload")?;
        payload.encode_into(w)?;
        w.name("type")?;
        w.string("queue-entry")?;
        w.end_object()
    }
}

/// Fixed original ASCII schema names. These input scans and the original
/// writer's actual adjacent comparisons are admitted before it emits members.
fn names(
    owner: &fsl_foundation::budget::DiagnosticBudget,
    names: &[&str],
) -> Result<(), ProjectionStop> {
    for name in names {
        driver::work(owner, name.len())?;
    }
    for pair in names.windows(2) {
        let units = pair[0]
            .len()
            .checked_add(pair[1].len())
            .and_then(|n| n.checked_add(2))
            .ok_or_else(driver::overflow)?;
        driver::work(owner, units)?;
    }
    Ok(())
}

fn decimal(
    value: u64,
    owner: &fsl_foundation::budget::DiagnosticBudget,
) -> Result<String, ProjectionStop> {
    let digits = usize::try_from(value.checked_ilog10().map_or(1, |log| log + 1))
        .map_err(|_| driver::overflow())?;
    driver::work(owner, digits)?;
    owner
        .retain(256 + u64::try_from(digits).map_err(|_| driver::overflow())?)
        .map_err(ProjectionStop::Owned)?;
    let mut text = String::new();
    text.try_reserve_exact(digits)
        .map_err(|_| driver::allocation::<u8>(digits))?;
    write!(&mut text, "{value}").map_err(|_| {
        ProjectionStop::Fault(filament_semantic_value::catalog::InternalFault::new(
            "diagnostic-queue-encoding",
            "a-native-u64-fits-its-admitted-decimal-buffer",
        ))
    })?;
    Ok(text)
}

#[cfg(test)]
mod tests {
    use filament_canonical::Limits;
    use filament_exact::{
        admit_text, Cancel, CancelCause, Decimal, Integer, JsonObject, LimitKind, OptionValue,
        Outcome, ScalarLimits, TextPayload, TextProfile, TextProvenance, TextType, Value,
        ValueType,
    };
    use filament_semantic_value::declaration::TypeEnvironment;
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;

    use super::*;
    use crate::simulation::model::encode::{value_enc, Enc, Typing};
    use crate::simulation::model::ModelKeyError;
    use crate::simulation::protocol::identity::ThreadPath;
    use fsl_foundation::diagnostic::EncodingRefusal;

    fn limits(work_units: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: 128,
            decimal_digits: 128,
            scale_expansion: 128,
            text_input_bytes: 1_000_000,
            text_scalars: 1_000_000,
            normalized_scalars: 1_000_000,
            unit_edges: 128,
            value_occurrences: 4096,
            work_units,
            result_units: 4096,
            projection_bytes: 0,
        }
    }

    fn message() -> MessageOccurrence {
        MessageOccurrence::new(
            u64::MAX,
            "send/\"\n😀".into(),
            ThreadPath {
                instance: u64::MAX,
                steps: vec![
                    PathStep::Branch {
                        node: "parallel/α".into(),
                        branch: "r\\t".into(),
                        ordinal: u64::MAX,
                    },
                    PathStep::Compensation {
                        template: "template/\"".into(),
                        ordinal: 0,
                    },
                ],
            },
            u64::MAX,
        )
    }

    /// The ordinary queue recipe is the independent byte oracle. Its legacy
    /// unmetered Enc adapter is used only here, never by the production path.
    fn original(
        message: &MessageOccurrence,
        delivery: u64,
        value: &Value,
        typing: Typing<'_>,
    ) -> Vec<u8> {
        let enc = Enc::tagged(
            "queue-entry",
            vec![
                ("message", message.enc()),
                ("delivery", Enc::text(delivery.to_string())),
                ("payload", value_enc(value, typing)),
            ],
        );
        filament_canonical::to_vec(&enc, Limits::new(1_000_000))
            .expect("original queue-entry recipe")
    }

    /// Actual native Text production and supplied native numeric/option
    /// values qualify this queue byte adapter, not H's sender lineage.
    #[trace("FR-226-AC-13")]
    #[test]
    fn native_queue_envelope_matches_original_recipe_and_keeps_runtime_data() {
        let types = TypeEnvironment::default();
        let typing = Typing::with_variants(&types, &[]);
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, limits(1_000_000), &request);
        let kind = TextType::new(0, 1, TextProfile::UnicodeScalars).expect("native text type");
        let source = TextPayload::from_source_literal("a", r#""\u0061""#);
        let Outcome::Completed(text) =
            owner.with_invocation_meter(|meter| admit_text(&source, &kind, meter))
        else {
            panic!("actual native Text production");
        };
        let values = [
            Value::Text(text),
            Value::Decimal(Decimal::new(Integer::from(1200_i64), 2)),
            OptionValue::from_admitted(ValueType::String, Some(Value::String("\n\"\\😀".into()))),
            Value::JsonObject(
                JsonObject::from_json_text(r#"{"z":1,"a":[2,true]}"#)
                    .expect("native admitted JSON object"),
            ),
        ];
        let message = message();
        for value in &values {
            let encoded = queue_bytes(
                value,
                typing,
                IdentityLimits {
                    input_bytes: 1_000_000,
                },
                &message,
                u64::MAX,
                &owner,
            )
            .expect("same-owner original Value arena composition");
            assert_eq!(encoded, original(&message, u64::MAX, value, typing));
            let json: serde_json::Value =
                serde_json::from_slice(&encoded).expect("canonical queue record");
            assert_eq!(json["delivery"], u64::MAX.to_string());
            assert_eq!(json["message"]["instance"], u64::MAX.to_string());
            assert_eq!(
                json["message"]["path"]["steps"][0]["ordinal"],
                u64::MAX.to_string()
            );
        }
        let Value::Text(text) = &values[0] else {
            panic!("same native Text");
        };
        assert_eq!(text.payload().as_str(), "a");
        assert_eq!(text.retained(), "a");
        assert!(
            matches!(text.payload().provenance(), TextProvenance::SourceLiteral(spelling) if spelling.as_ref() == r#""\u0061""#)
        );
        let Value::Decimal(decimal) = &values[1] else {
            panic!("same native Decimal");
        };
        assert_eq!(
            decimal.representation().coefficient(),
            &Integer::from(1200_i64)
        );
        assert_eq!(decimal.representation().scale(), 2);
        assert_eq!(request.tripped(), None);
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn native_queue_bytes_keep_distinct_send_delivery_and_path_occurrences() {
        let types = TypeEnvironment::default();
        let typing = Typing::with_variants(&types, &[]);
        let owner = DiagnosticBudget::new(1_000_000, limits(1_000_000), &Cancel::new());
        let value = Value::Boolean(true);
        let original_message = message();
        let other_message = original_message.with_ordinal(0);
        let path_message = MessageOccurrence::new(
            original_message.instance(),
            original_message.node().into(),
            ThreadPath::root(original_message.instance()),
            original_message.ordinal(),
        );
        let mut bytes = Vec::new();
        for (message, delivery) in [
            (&original_message, 0),
            (&original_message, 1),
            (&other_message, 0),
            (&path_message, 0),
        ] {
            let encoded = queue_bytes(
                &value,
                typing,
                IdentityLimits {
                    input_bytes: 1_000_000,
                },
                message,
                delivery,
                &owner,
            )
            .expect("original supplied native occurrence");
            assert_eq!(encoded, original(message, delivery, &value, typing));
            bytes.push(encoded);
        }
        for left in 0..bytes.len() {
            for right in left + 1..bytes.len() {
                assert_ne!(bytes[left], bytes[right]);
            }
        }
    }

    #[trace("FR-226-AC-13", "FR-226-AC-16")]
    #[test]
    fn native_queue_encoding_preserves_owner_denials_identity_limits_and_cancellation() {
        let types = TypeEnvironment::default();
        let typing = Typing::with_variants(&types, &[]);
        let message = message();
        let value = OptionValue::from_admitted(
            ValueType::String,
            Some(Value::String("payload".repeat(16))),
        );
        let run = |storage, work, identity| {
            let owner = DiagnosticBudget::new(storage, limits(work), &Cancel::new());
            let result = queue_bytes(
                &value,
                typing,
                IdentityLimits {
                    input_bytes: identity,
                },
                &message,
                0,
                &owner,
            );
            (result, owner.usage())
        };
        let (encoded, usage) = run(1_000_000, 1_000_000, 1_000_000);
        let encoded = encoded.expect("measured native queue encoding");
        for bound in [0, usage.retained_bytes - 1] {
            let (result, actual) = run(bound, 1_000_000, 1_000_000);
            assert!(
                matches!(result, Err(ProjectionStop::Owned(BudgetStop::Limit(ref stop))) if stop.setting() == Setting::AnalysisRetainedBytes)
            );
            assert!(actual.retained_bytes <= bound);
        }
        for bound in [usage.retained_bytes, usage.retained_bytes + 1] {
            let (result, actual) = run(bound, 1_000_000, 1_000_000);
            assert_eq!(result.expect("exact retained bound"), encoded);
            assert_eq!(actual, usage);
        }
        for bound in [0, usage.work_units - 1] {
            let (result, actual) = run(1_000_000, bound, 1_000_000);
            assert!(
                matches!(result, Err(ProjectionStop::Owned(BudgetStop::Accounting(ref record))) if record.limit_kind == LimitKind::WorkUnits && record.limit == bound)
            );
            assert!(actual.work_units <= bound);
        }
        for bound in [usage.work_units, usage.work_units + 1] {
            let (result, actual) = run(1_000_000, bound, 1_000_000);
            assert_eq!(result.expect("exact work bound"), encoded);
            assert_eq!(actual, usage);
        }
        let exact = u64::try_from(encoded.len()).expect("actual encoded length");
        for bound in [0, exact - 1] {
            let (result, _) = run(1_000_000, 1_000_000, bound);
            assert!(
                matches!(result, Err(ProjectionStop::Native(ModelKeyError::Encoding(EncodingRefusal::Limit(ref stop)))) if stop.setting() == Setting::IdentityInputBytes)
            );
        }
        for bound in [exact, exact + 1] {
            assert_eq!(
                run(1_000_000, 1_000_000, bound)
                    .0
                    .expect("exact encoded-byte ceiling"),
                encoded
            );
        }
        let request = Cancel::new();
        let owner = DiagnosticBudget::new(1_000_000, limits(1_000_000), &request);
        request.cancel(CancelCause::Requested);
        assert!(matches!(
            queue_bytes(
                &value,
                typing,
                IdentityLimits {
                    input_bytes: 1_000_000
                },
                &message,
                0,
                &owner
            ),
            Err(ProjectionStop::Owned(BudgetStop::Cancelled(
                CancelCause::Requested
            )))
        ));
        assert_eq!(owner.usage().retained_bytes, 0);
        let Value::Option(value) = &value else {
            panic!("original native Option");
        };
        assert!(
            matches!(value.payload(), Some(Value::String(text)) if text == &"payload".repeat(16))
        );
    }
}

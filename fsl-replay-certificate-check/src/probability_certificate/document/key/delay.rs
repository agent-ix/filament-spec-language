// SPDX-License-Identifier: AGPL-3.0-or-later
//! The native syntax-only finite Delay accumulator encoder.

use filament_canonical::{Encode, Error, Sink, Writer};
use filament_exact::{Integer, NodeKey, PhysicalStop, Rational, Stop};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelKeyBudget, ModelKeyError};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_foundation::exec::Exec;
use fsl_foundation::stop_record::NotAStop;
use ix_trace_rs::implements;
use serde_json::Value;

use super::{ModelKeyScope, WINDOW_DELAY_WEIGHT};
use crate::{DigitalProductKeyInput, ProbabilityProductKey};

/// The decimal text of one amount, admitted against the caller's identity
/// ceiling and the route's value and storage bounds.
#[implements("FR-920-AC-15")]
fn decimal_text(scope: &ModelKeyScope<'_>, integer: &Integer) -> Result<String, ModelKeyError> {
    scope.poll()?;
    let admitted = scope.budget.borrow_mut().integer(integer);
    scope.poll()?;
    admitted.map_err(|_| ModelKeyError::Denied)?;
    let limit =
        usize::try_from(scope.identity.input_bytes).map_err(|_| ModelKeyError::SizeOverflow)?;
    let exec = scope.exec();
    let text = integer
        .to_decimal_text(exec.bounds(), exec.storage().budget())
        .map_err(|stop| match exec.stop_record(stop) {
            Ok(record) => ModelKeyError::Stopped(record),
            Err(NotAStop(Stop::Physical(PhysicalStop::Capacity { .. }))) => {
                ModelKeyError::SizeOverflow
            }
            Err(NotAStop(_)) => ModelKeyError::Denied,
        })?;
    scope.poll()?;
    if text.len() > limit {
        return Err(ModelKeyError::Encoding(EncodingRefusal::Limit(
            fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                u64::try_from(limit).unwrap_or(u64::MAX),
                text.len() as u128,
            ),
        )));
    }
    Ok(text.as_str().to_owned())
}

struct WithDelay<'a> {
    parts: &'a [Value],
    unit: &'a NodeKey,
    amounts: [String; 4],
}

impl Encode for WithDelay<'_> {
    #[implements("FR-920-AC-15")]
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        writer.begin_array()?;
        for (index, part) in self.parts.iter().enumerate() {
            if index != 6 {
                part.encode_into(writer)?;
                continue;
            }
            writer.begin_array()?;
            writer.string("weighted-fraction")?;
            writer.string(WINDOW_DELAY_WEIGHT)?;
            writer.begin_array()?;
            writer.string("declared")?;
            fsl_foundation::node_wire::encode_node_key(self.unit, writer)?;
            writer.end_array()?;
            for [numerator, denominator] in self.amounts.as_chunks::<2>().0 {
                writer.begin_array()?;
                writer.string(numerator)?;
                writer.string(denominator)?;
                writer.end_array()?;
            }
            writer.end_array()?;
        }
        writer.end_array()
    }
}

/// Encode a finite Delay window using the existing native digital key recipe.
///
/// `input` must have a window and a null accumulator. Its legacy members must
/// already be derived and admitted by the caller. The original unit and the
/// already-derived physical duration sums are borrowed: no Delay JSON tree,
/// duration arithmetic, normalization, parsing or semantic authorization occurs.
/// All new decimal, traversal and canonical output buffers use the caller's
/// actual budget, identity limit and cancellation token before allocation.
/// Existing reward-weighted key bytes and their legacy entry are unchanged.
///
/// # Errors
/// The exact caller denial/cancellation or identity/allocator refusal, and an
/// unsupported shape for a non-window or nonnull accumulator input.
#[implements("FR-920-AC-15")]
pub fn digital_probability_product_key_with_delay(
    input: DigitalProductKeyInput,
    unit: &NodeKey,
    true_sum: &Rational,
    total_sum: &Rational,
    identity: IdentityLimits,
    budget: &mut dyn ModelKeyBudget,
    exec: &Exec<'_>,
) -> Result<ProbabilityProductKey, ModelKeyError> {
    let scope = ModelKeyScope::new(identity, budget, exec);
    scope.poll()?;
    if input.window.is_none() || input.accumulator.is_some() {
        return Err(ModelKeyError::Unsupported(
            "Delay accumulator requires an empty window slot",
        ));
    }
    let amounts = [
        decimal_text(&scope, true_sum.numerator())?,
        decimal_text(&scope, true_sum.denominator())?,
        decimal_text(&scope, total_sum.numerator())?,
        decimal_text(&scope, total_sum.denominator())?,
    ];
    let product = crate::probability_certificate::digital_product_members(input, Some(&scope))
        .map_err(|error| match error {
            crate::probability_certificate::DigitalProductMembersError::Shape(_) => {
                ModelKeyError::Unsupported("digital product members")
            }
            crate::probability_certificate::DigitalProductMembersError::Admission(error) => error,
        })?;
    let result = match product.as_array() {
        Some(parts) => scope
            .encode(&WithDelay {
                parts,
                unit,
                amounts,
            })
            .map(ProbabilityProductKey::from_canonical_bytes),
        None => Err(ModelKeyError::Unsupported("digital product is an array")),
    };
    filament_canonical::drop_value(product);
    let key = result?;
    // This is canonical C1 readback only. The existing borrowed key grammar
    // and original-subject semantics keep their separate owners.
    scope.read(key.as_bytes())?;
    Ok(key)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        digital_probability_product_key, DigitalClockKey, DigitalTail, ProbabilityDocumentError,
        ProbabilityDocumentLimit, ProbabilityKeyAdmission,
    };
    use filament_exact::{Cancel, CancelCause};
    use ix_trace_rs::trace;
    use serde_json::json;

    fn input(scale: u64) -> DigitalProductKeyInput {
        let declaring = NodeKey::new(
            "fixture",
            ["model", "object_type", "Cell"]
                .into_iter()
                .map(|part| filament_exact::PathSegment::Text(part.to_owned()))
                .collect(),
            0,
        )
        .unwrap();
        let declaring = fsl_foundation::node_wire::node_key_to_json(&declaring).unwrap();
        DigitalProductKeyInput {
            binding: None,
            discrete: json!({"type":"simulation-state","semantic":null,"control":null,"queues":null,"roles":null,"observations":null,"bounds":null,"memory":null}),
            unit: json!([
                "declared",
                fsl_foundation::node_wire::node_key_to_json(&crate::fixture_node(2)).unwrap()
            ]),
            scale,
            clocks: vec![
                DigitalClockKey {
                    identity: json!([declaring, "z", ["c"]]),
                    value: 1,
                    cap: 4,
                },
                DigitalClockKey {
                    identity: json!([declaring, "a", ["c"]]),
                    value: 0,
                    cap: 4,
                },
            ],
            deadline: None,
            tail: DigitalTail::IdleEntry,
            monitor: Some(json!(["fraction", null, "collecting"]).into()),
            accumulator: None,
            pending: None,
            elapsed: None,
            window: Some((4 * scale, 1)),
        }
    }

    fn funded<T>(
        bound: u64,
        exec: &Exec<'_>,
        operation: impl FnOnce(&mut dyn ModelKeyBudget) -> Result<T, ModelKeyError>,
    ) -> (Result<T, ProbabilityDocumentError>, u64) {
        let mut storage = 0;
        let result = {
            let mut budget = ProbabilityKeyAdmission::new(exec, &mut storage, bound);
            operation(&mut budget).map_err(|error| budget.refusal(error))
        };
        (result, storage)
    }

    fn encode(
        scale: u64,
        bound: u64,
        exec: &Exec<'_>,
    ) -> (Result<ProbabilityProductKey, ProbabilityDocumentError>, u64) {
        funded(bound, exec, |budget| {
            digital_probability_product_key_with_delay(
                input(scale),
                &crate::fixture_node(2),
                &Rational::new(Integer::from(3_u64), Integer::from(scale)).unwrap(),
                &Rational::new(Integer::from(5_u64), Integer::from(scale)).unwrap(),
                IdentityLimits::default(),
                budget,
                exec,
            )
        })
    }

    #[trace("FR-920-AC-15")]
    #[test]
    fn native_delay_bytes_match_existing_recipe_with_physical_sums() {
        let cancel_root = crate::exec_fixture::Root::new();
        let exec = cancel_root.exec();
        for scale in [1, 2] {
            let (key, _) = encode(scale, u64::MAX, &exec);
            let key = key.unwrap();
            let mut legacy = input(scale);
            legacy.accumulator = Some(json!([
                "weighted-fraction",
                "delay",
                legacy.unit,
                ["3", scale.to_string()],
                ["5", scale.to_string()]
            ]));
            assert_eq!(key, digital_probability_product_key(legacy).unwrap());
            let value: Value = serde_json::from_slice(key.as_bytes()).unwrap();
            assert_eq!(value[6][3], json!(["3", scale.to_string()]));
            // The one existing native grammar owns tuple admission.
            let (admitted, _) = funded(u64::MAX, &exec, |budget| {
                let scope = ModelKeyScope::new(IdentityLimits::default(), budget, &exec);
                let document = scope.read(key.as_bytes())?;
                let filament_canonical::Node::Array(parts) = document.root().node() else {
                    panic!("product array")
                };
                let parts = parts.collect::<Vec<_>>();
                super::super::admit_parts(&parts, false).unwrap();
                Ok(())
            });
            admitted.unwrap();
        }
    }

    #[trace("FR-920-AC-15")]
    #[test]
    fn native_delay_uses_the_original_cumulative_storage_bound() {
        let cancel_root = crate::exec_fixture::Root::new();
        let exec = cancel_root.exec();
        let (complete, required) = encode(2, u64::MAX, &exec);
        let complete = complete.unwrap();
        assert!(required > u64::try_from(complete.as_bytes().len()).unwrap());
        let (exact, used) = encode(2, required, &exec);
        assert_eq!(exact.unwrap(), complete);
        assert_eq!(used, required);
        let (refused, _) = encode(2, required - 1, &exec);
        assert!(matches!(refused, Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes, bound, actual,
        }) if bound == required - 1 && actual > bound));
    }

    #[trace("FR-920-AC-15")]
    #[test]
    fn native_delay_preserves_the_cancellation_cause() {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        let cancel_root = crate::exec_fixture::Root::with_cancel(&cancel);
        let exec = cancel_root.exec();
        let (result, used) = encode(1, u64::MAX, &exec);
        assert!(matches!(result, Err(ProbabilityDocumentError::Stopped(_))));
        assert_eq!(used, 0);
    }

    #[trace("FR-920-AC-15")]
    #[test]
    fn native_delay_rejects_nonwindow_and_populated_accumulator() {
        let cancel_root = crate::exec_fixture::Root::new();
        let exec = cancel_root.exec();
        for populated in [false, true] {
            let mut value = input(1);
            if populated {
                value.accumulator = Some(json!(["steps", true, "1"]));
            } else {
                value.window = None;
            }
            let (result, used) = funded(u64::MAX, &exec, |budget| {
                digital_probability_product_key_with_delay(
                    value,
                    &crate::fixture_node(2),
                    &Rational::new(Integer::from(3_u64), Integer::from(1_u64)).unwrap(),
                    &Rational::new(Integer::from(5_u64), Integer::from(1_u64)).unwrap(),
                    IdentityLimits::default(),
                    budget,
                    &exec,
                )
            });
            assert!(matches!(result, Err(ProbabilityDocumentError::Unsupported)));
            assert_eq!(used, 0);
        }
    }

    #[trace("FR-920-AC-15")]
    #[test]
    fn native_delay_long_decimals_obey_original_scalar_and_identity_limits() {
        let cancel_root = crate::exec_fixture::Root::new();
        let exec = cancel_root.exec();
        let digits = "9".repeat(800);
        let numerator: Integer = digits.parse().unwrap();
        let amount = Rational::new(numerator.clone(), Integer::from(1_u64)).unwrap();
        let (key, _) = funded(u64::MAX, &exec, |budget| {
            digital_probability_product_key_with_delay(
                input(1),
                &crate::fixture_node(2),
                &amount,
                &amount,
                IdentityLimits::default(),
                budget,
                &exec,
            )
        });
        let value: Value = serde_json::from_slice(key.unwrap().as_bytes()).unwrap();
        assert_eq!(value[6][3][0], digits);
        let narrow = crate::exec_fixture::Root::with_limits(
            filament_exact::ValueLimits {
                integer_bits: 64,
                ..crate::exec_fixture::LIMITS
            },
            &Cancel::new(),
        );
        let narrow_exec = narrow.exec();
        let mut used = 0;
        let mut budget = ProbabilityKeyAdmission::new(&narrow_exec, &mut used, u64::MAX);
        let result = digital_probability_product_key_with_delay(
            input(1),
            &crate::fixture_node(2),
            &amount,
            &amount,
            IdentityLimits::default(),
            &mut budget,
            &narrow_exec,
        );
        let error = budget.refusal(result.unwrap_err());
        assert!(matches!(error, ProbabilityDocumentError::Stopped(_)));
        assert_eq!(used, 0, "scalar denial precedes decimal buffer retention");
        let (result, _) = funded(u64::MAX, &exec, |budget| {
            digital_probability_product_key_with_delay(
                input(1),
                &crate::fixture_node(2),
                &amount,
                &amount,
                IdentityLimits { input_bytes: 32 },
                budget,
                &exec,
            )
        });
        assert!(matches!(
            result,
            Err(ProbabilityDocumentError::KeyEncoding(
                EncodingRefusal::Limit(_)
            ))
        ));
    }
}

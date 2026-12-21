// SPDX-License-Identifier: AGPL-3.0-or-later
//! The native syntax-only finite Delay accumulator encoder.

use filament_canonical::{Encode, Error, Sink, Writer};
use filament_exact::{Integer, NodeKey, Rational};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::ModelKeyError;
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;
use serde_json::Value;

use super::{ModelKeyScope, WINDOW_DELAY_WEIGHT};
use crate::{DigitalProductKeyInput, ProbabilityProductKey};

/// The canonical decimal text of `integer` under the scope's integer bound,
/// route bounds and storage, refused past the identity byte bound.
#[implements("FR-920-AC-15")]
fn decimal_text(scope: &ModelKeyScope<'_>, integer: &Integer) -> Result<String, ModelKeyError> {
    scope.integer(integer)?;
    let text = integer.to_decimal_text(scope.bounds(), scope.storage())?;
    let required = u128::try_from(text.as_str().len()).unwrap_or(u128::MAX);
    if required > u128::from(scope.identity.input_bytes) {
        return Err(ModelKeyError::Encoding(EncodingRefusal::Limit(
            fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                scope.identity.input_bytes,
                required,
            ),
        )));
    }
    scope.reserve(text.as_str().len())?;
    let mut owned = String::new();
    owned.try_reserve_exact(text.as_str().len()).map_err(|_| {
        ModelKeyError::Encoding(EncodingRefusal::Allocation {
            requested: text.as_str().len(),
        })
    })?;
    owned.push_str(text.as_str());
    Ok(owned)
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
    ctx: &fsl_eval::context::EvalContext<'_>,
) -> Result<ProbabilityProductKey, ModelKeyError> {
    let scope = ModelKeyScope::new(identity, ctx.bounds(), ctx.builder());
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
    use crate::probability_certificate::{ProbabilityBounds, ProbabilityCheck};
    use crate::{
        digital_probability_product_key, DigitalClockKey, DigitalTail, ProbabilityDocumentError,
    };
    use filament_exact::{Cancel, CancelCause};
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;
    use serde_json::json;

    fn input(scale: u64) -> DigitalProductKeyInput {
        let fixture = FixtureContext::new();
        let declaring = NodeKey::construct(
            "fixture".to_owned(),
            ["model", "object_type", "Cell"]
                .into_iter()
                .map(|part| filament_exact::PathSegment::Text(part.to_owned()))
                .collect(),
            0,
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap();
        let declaring = fsl_foundation::node_wire::node_key_to_json(
            &declaring,
            fixture.bounds(),
            fixture.storage(),
        )
        .unwrap();
        DigitalProductKeyInput {
            binding: None,
            discrete: json!({"type":"simulation-state","semantic":null,"control":null,"queues":null,"roles":null,"observations":null,"bounds":null,"memory":null}),
            unit: json!([
                "declared",
                fsl_foundation::node_wire::node_key_to_json(
                    &crate::fixture_node(2),
                    fixture.bounds(),
                    fixture.storage(),
                )
                .unwrap()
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

    fn limits(visits: u64, scalar_bits: u64) -> crate::ProbabilityDocumentLimits {
        crate::ProbabilityDocumentLimits {
            bytes: u64::MAX,
            storage_bytes: u64::MAX,
            states: 1024,
            edges: 1024,
            scalar_bits,
            state_edge_visits: visits,
        }
    }

    fn funded_with<T>(
        bound: u64,
        scalar_bits: u64,
        cancel: &Cancel,
        operation: impl FnOnce(&fsl_eval::context::EvalContext<'_>) -> Result<T, ModelKeyError>,
    ) -> Result<T, ProbabilityDocumentError> {
        let mut bounds_limits = limits(u64::MAX, scalar_bits);
        bounds_limits.storage_bytes = bound;
        let bounds = ProbabilityBounds::new(&bounds_limits, cancel);
        let meter = ProbabilityCheck::start(&bounds);
        let result = operation(&meter.ctx());
        result.map_err(|error| meter.key_refusal(error))
    }

    fn funded<T>(
        bound: u64,
        cancel: &Cancel,
        operation: impl FnOnce(&fsl_eval::context::EvalContext<'_>) -> Result<T, ModelKeyError>,
    ) -> Result<T, ProbabilityDocumentError> {
        funded_with(bound, 1 << 20, cancel, operation)
    }

    fn encode(
        scale: u64,
        bound: u64,
        cancel: &Cancel,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
        funded(bound, cancel, |ctx| {
            digital_probability_product_key_with_delay(
                input(scale),
                &crate::fixture_node(2),
                &fixture_rational(3, scale),
                &fixture_rational(5, scale),
                IdentityLimits::default(),
                ctx,
            )
        })
    }

    #[trace("FR-920-AC-15")]
    #[test]
    fn native_delay_bytes_match_existing_recipe_with_physical_sums() {
        let cancel = Cancel::new();
        for scale in [1, 2] {
            let key = encode(scale, u64::MAX, &cancel).unwrap();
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
            let admitted = funded(u64::MAX, &cancel, |ctx| {
                let scope =
                    ModelKeyScope::new(IdentityLimits::default(), ctx.bounds(), ctx.builder());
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
    fn native_delay_uses_the_caller_storage_bound() {
        let cancel = Cancel::new();
        let complete = encode(2, u64::MAX, &cancel).unwrap();
        let (mut low, mut high) = (0_u64, 1_u64 << 24);
        while low < high {
            let mid = low + (high - low) / 2;
            if encode(2, mid, &cancel).is_ok() {
                high = mid;
            } else {
                low = mid + 1;
            }
        }
        let required = low;
        assert!(required > u64::try_from(complete.as_bytes().len()).unwrap());
        assert_eq!(encode(2, required, &cancel).unwrap(), complete);
        match encode(2, required - 1, &cancel) {
            Err(ProbabilityDocumentError::Stopped(record)) => {
                assert_eq!(
                    record.cause,
                    fsl_foundation::stop_record::StopCause::StorageLimit
                );
                assert_eq!(record.bound, Some(required - 1));
            }
            other => panic!("expected a storage stop, got {other:?}"),
        }
    }

    #[trace("FR-920-AC-15")]
    #[test]
    fn native_delay_preserves_cancellation_causes() {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Deadline);
        match encode(1, u64::MAX, &cancel) {
            Err(ProbabilityDocumentError::Stopped(record)) => assert_eq!(
                record.cause,
                fsl_foundation::stop_record::StopCause::Deadline
            ),
            other => panic!("expected a deadline stop, got {other:?}"),
        }
    }

    #[trace("FR-920-AC-15")]
    #[test]
    fn native_delay_rejects_nonwindow_and_populated_accumulator() {
        let cancel = Cancel::new();
        for populated in [false, true] {
            let mut value = input(1);
            if populated {
                value.accumulator = Some(json!(["steps", true, "1"]));
            } else {
                value.window = None;
            }
            let result = funded(u64::MAX, &cancel, |ctx| {
                digital_probability_product_key_with_delay(
                    value,
                    &crate::fixture_node(2),
                    &fixture_rational(3, 1),
                    &fixture_rational(5, 1),
                    IdentityLimits::default(),
                    ctx,
                )
            });
            assert!(matches!(result, Err(ProbabilityDocumentError::Unsupported)));
        }
    }

    #[trace("FR-920-AC-15")]
    #[test]
    fn native_delay_long_decimals_obey_original_scalar_and_identity_limits() {
        let cancel = Cancel::new();
        let digits = "9".repeat(800);
        let fixture = FixtureContext::new();
        let numerator = Integer::parse_canonical(&digits, fixture.bounds(), fixture.storage())
            .expect("the large fixture integer fits its route");
        let denominator = fixture_integer_value(1);
        let amount = Rational::from_parts(
            &numerator,
            &denominator,
            fixture.bounds(),
            fixture.storage(),
        )
        .expect("the large fixture rational fits its route");
        let key = funded(u64::MAX, &cancel, |ctx| {
            digital_probability_product_key_with_delay(
                input(1),
                &crate::fixture_node(2),
                &amount,
                &amount,
                IdentityLimits::default(),
                ctx,
            )
        });
        let value: Value = serde_json::from_slice(key.unwrap().as_bytes()).unwrap();
        assert_eq!(value[6][3][0], digits);
        let error = funded_with(u64::MAX, 64, &cancel, |ctx| {
            digital_probability_product_key_with_delay(
                input(1),
                &crate::fixture_node(2),
                &amount,
                &amount,
                IdentityLimits::default(),
                ctx,
            )
        })
        .unwrap_err();
        assert!(matches!(error, ProbabilityDocumentError::Stopped(_)));
        let result = funded(u64::MAX, &cancel, |ctx| {
            digital_probability_product_key_with_delay(
                input(1),
                &crate::fixture_node(2),
                &amount,
                &amount,
                IdentityLimits { input_bytes: 32 },
                ctx,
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

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The native syntax-only finite Delay accumulator encoder.

use filament_canonical::{Encode, Error, Sink, Writer};
use filament_exact::{
    Cancel, Integer, IntegerDecimalBudget, IntegerDecimalBudgetError, IntegerDecimalError, NodeKey,
    Rational, Reservation, ReservationDenied,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelKeyBudget, ModelKeyError};
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;
use serde_json::Value;

use super::{ModelKeyScope, WINDOW_DELAY_WEIGHT};
use crate::{DigitalProductKeyInput, ProbabilityProductKey};

struct Decimal<'a, 'b> {
    scope: &'a ModelKeyScope<'b>,
    stopped: Option<ModelKeyError>,
}

impl Decimal<'_, '_> {
    fn retain(&mut self, result: Result<(), ModelKeyError>) -> Result<(), ReservationDenied> {
        result.map_err(|error| {
            self.stopped = Some(error);
            ReservationDenied
        })
    }

    #[implements("FR-920-AC-15")]
    fn text(&mut self, integer: &Integer) -> Result<String, ModelKeyError> {
        self.scope.poll()?;
        let admitted = self.scope.budget.borrow_mut().integer(integer);
        self.scope.poll()?;
        admitted.map_err(|_| ModelKeyError::Denied)?;
        let limit = usize::try_from(self.scope.identity.input_bytes)
            .map_err(|_| ModelKeyError::SizeOverflow)?;
        let result = integer.try_to_decimal_string_with_budget(limit, self);
        self.scope.poll()?;
        result.map_err(|error| match error {
            IntegerDecimalBudgetError::Denied => {
                self.stopped.take().unwrap_or(ModelKeyError::Denied)
            }
            IntegerDecimalBudgetError::Decimal(IntegerDecimalError::Allocation { requested }) => {
                ModelKeyError::Encoding(EncodingRefusal::Allocation { requested })
            }
            IntegerDecimalBudgetError::Decimal(IntegerDecimalError::ByteLimit {
                required,
                limit,
            }) => ModelKeyError::Encoding(EncodingRefusal::Limit(
                fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::IdentityInputBytes,
                    u64::try_from(limit).unwrap_or(u64::MAX),
                    required as u128,
                ),
            )),
            IntegerDecimalBudgetError::Decimal(IntegerDecimalError::OutputSizeOverflow) => {
                ModelKeyError::SizeOverflow
            }
        })
    }
}

impl Reservation for Decimal<'_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        let result = self.scope.reserve(bytes);
        self.retain(result)
    }
}

impl IntegerDecimalBudget for Decimal<'_, '_> {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        let result = usize::try_from(units)
            .map_err(|_| ModelKeyError::SizeOverflow)
            .and_then(|units| self.scope.work(units));
        self.retain(result)
    }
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
    cancel: &Cancel,
) -> Result<ProbabilityProductKey, ModelKeyError> {
    let scope = ModelKeyScope::new(identity, budget, cancel);
    scope.poll()?;
    if input.window.is_none() || input.accumulator.is_some() {
        return Err(ModelKeyError::Unsupported(
            "Delay accumulator requires an empty window slot",
        ));
    }
    let mut decimal = Decimal {
        scope: &scope,
        stopped: None,
    };
    let amounts = [
        decimal.text(true_sum.numerator())?,
        decimal.text(true_sum.denominator())?,
        decimal.text(total_sum.numerator())?,
        decimal.text(total_sum.denominator())?,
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
    use filament_exact::CancelCause;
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

    fn funded<T>(
        bound: u64,
        work: u64,
        cancel: &Cancel,
        operation: impl FnOnce(&mut dyn ModelKeyBudget) -> Result<T, ModelKeyError>,
    ) -> (Result<T, ProbabilityDocumentError>, u64) {
        let bounds_limits = limits(work, 1 << 20);
        let bounds = ProbabilityBounds::new(&bounds_limits, cancel);
        let meter = ProbabilityCheck::start(&bounds);
        let mut storage = 0;
        let result = {
            let mut budget = ProbabilityKeyAdmission::new(&meter, &mut storage, bound, cancel);
            operation(&mut budget).map_err(|error| budget.refusal(error))
        };
        (result, storage)
    }

    fn encode(
        scale: u64,
        bound: u64,
        work: u64,
        cancel: &Cancel,
    ) -> (Result<ProbabilityProductKey, ProbabilityDocumentError>, u64) {
        funded(bound, work, cancel, |budget| {
            digital_probability_product_key_with_delay(
                input(scale),
                &crate::fixture_node(2),
                &Rational::new(Integer::from(3_u64), Integer::from(scale)).unwrap(),
                &Rational::new(Integer::from(5_u64), Integer::from(scale)).unwrap(),
                IdentityLimits::default(),
                budget,
                cancel,
            )
        })
    }

    #[trace("FR-920-AC-15")]
    #[test]
    fn native_delay_bytes_match_existing_recipe_with_physical_sums() {
        let cancel = Cancel::new();
        for scale in [1, 2] {
            let (key, _) = encode(scale, u64::MAX, u64::MAX, &cancel);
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
            let (admitted, _) = funded(u64::MAX, u64::MAX, &cancel, |budget| {
                let scope = ModelKeyScope::new(IdentityLimits::default(), budget, &cancel);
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
        let cancel = Cancel::new();
        let (complete, required) = encode(2, u64::MAX, u64::MAX, &cancel);
        let complete = complete.unwrap();
        assert!(required > u64::try_from(complete.as_bytes().len()).unwrap());
        let (exact, used) = encode(2, required, u64::MAX, &cancel);
        assert_eq!(exact.unwrap(), complete);
        assert_eq!(used, required);
        let (refused, _) = encode(2, required - 1, u64::MAX, &cancel);
        assert!(matches!(refused, Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::StorageBytes, bound, actual,
        }) if bound == required - 1 && actual > bound));
    }

    #[trace("FR-920-AC-15")]
    #[test]
    fn native_delay_preserves_work_and_cancellation_causes() {
        let cancel = Cancel::new();
        assert!(matches!(
            encode(1, u64::MAX, 0, &cancel).0,
            Err(ProbabilityDocumentError::Stopped(_))
        ));
        cancel.cancel(CancelCause::Deadline);
        let (result, used) = encode(1, u64::MAX, u64::MAX, &cancel);
        assert!(matches!(
            result,
            Err(ProbabilityDocumentError::Cancelled(CancelCause::Deadline))
        ));
        assert_eq!(used, 0);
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
            let (result, used) = funded(u64::MAX, u64::MAX, &cancel, |budget| {
                digital_probability_product_key_with_delay(
                    value,
                    &crate::fixture_node(2),
                    &Rational::new(Integer::from(3_u64), Integer::from(1_u64)).unwrap(),
                    &Rational::new(Integer::from(5_u64), Integer::from(1_u64)).unwrap(),
                    IdentityLimits::default(),
                    budget,
                    &cancel,
                )
            });
            assert!(matches!(result, Err(ProbabilityDocumentError::Unsupported)));
            assert_eq!(used, 0);
        }
    }

    #[trace("FR-920-AC-15")]
    #[test]
    fn native_delay_long_decimals_obey_original_scalar_and_identity_limits() {
        let cancel = Cancel::new();
        let digits = "9".repeat(800);
        let numerator: Integer = digits.parse().unwrap();
        let amount = Rational::new(numerator.clone(), Integer::from(1_u64)).unwrap();
        let (key, _) = funded(u64::MAX, u64::MAX, &cancel, |budget| {
            digital_probability_product_key_with_delay(
                input(1),
                &crate::fixture_node(2),
                &amount,
                &amount,
                IdentityLimits::default(),
                budget,
                &cancel,
            )
        });
        let value: Value = serde_json::from_slice(key.unwrap().as_bytes()).unwrap();
        assert_eq!(value[6][3][0], digits);
        let narrow = limits(u64::MAX, 64);
        let narrow_bounds = ProbabilityBounds::new(&narrow, &cancel);
        let meter = ProbabilityCheck::start(&narrow_bounds);
        let mut used = 0;
        let mut budget = ProbabilityKeyAdmission::new(&meter, &mut used, u64::MAX, &cancel);
        let result = digital_probability_product_key_with_delay(
            input(1),
            &crate::fixture_node(2),
            &amount,
            &amount,
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        );
        let error = budget.refusal(result.unwrap_err());
        assert!(matches!(error, ProbabilityDocumentError::Stopped(_)));
        assert_eq!(used, 0, "scalar denial precedes decimal buffer retention");
        let (result, _) = funded(u64::MAX, u64::MAX, &cancel, |budget| {
            digital_probability_product_key_with_delay(
                input(1),
                &crate::fixture_node(2),
                &amount,
                &amount,
                IdentityLimits { input_bytes: 32 },
                budget,
                &cancel,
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

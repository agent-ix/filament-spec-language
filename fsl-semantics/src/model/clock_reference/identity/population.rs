// SPDX-License-Identifier: AGPL-3.0-or-later
//! Project authenticated P from an already admitted native place/v2 seed.

use filament_canonical::{Node, Reservation, ReservationDenied};
use filament_exact::IntegerDecimalBudget;
use ix_trace_rs::implements;

use super::{hex_digit, DeclarationScope, IdentityError, PlaceIdentity};

/// Original codec failure or caller-funded population projection refusal.
#[derive(Debug, thiserror::Error)]
pub enum PopulationProjectionError {
    /// The caller retains its first original work/storage/cancellation cause.
    #[error("clock population projection denied by caller admission")]
    Denied,
    /// Actual native allocation failed after caller admission.
    #[error("clock population allocation failed: {requested} bytes")]
    Allocation {
        /// Actual requested output block.
        requested: usize,
    },
    /// A projection length cannot be represented by this platform.
    #[error("clock population projection size overflow")]
    SizeOverflow,
    /// The original owner codec's malformed/admission evidence.
    #[error(transparent)]
    Identity(#[from] IdentityError),
}

impl PlaceIdentity {
    /// Project the ORIGINAL population from a genuine already-admitted native
    /// Clock seed, such as the same ModelSystem's admitted initial states.
    /// This operation does not authenticate a declaration or validate raw
    /// place transport; raw inputs still use the ordinary full decode/admission.
    /// It deliberately does not decode owner/template/selectors or re-encode
    /// the complete place. The caller resolves this explicit scope through its
    /// admitted declaration authority, never equal-reference membership.
    ///
    /// # Errors
    /// The original caller/native allocation refusal, length overflow or the
    /// same declaration-scope codec's error for a malformed admitted seed.
    #[implements("FR-226-AC-13")]
    pub fn population_with(
        text: &str,
        budget: &mut (impl IntegerDecimalBudget + ?Sized),
    ) -> Result<DeclarationScope, PopulationProjectionError> {
        work(budget, "place/v2/".len())?;
        let encoded = text
            .strip_prefix("place/v2/")
            .ok_or(IdentityError::Malformed)?;
        let mut end = 0_usize;
        loop {
            budget
                .work(1)
                .map_err(|_| PopulationProjectionError::Denied)?;
            match encoded.as_bytes().get(end) {
                Some(b'/') => break,
                Some(_) => {
                    end = end
                        .checked_add(1)
                        .ok_or(PopulationProjectionError::SizeOverflow)?
                }
                None => return Err(IdentityError::Malformed.into()),
            }
        }
        let component = &encoded[..end];
        if component.is_empty() || !component.len().is_multiple_of(2) {
            return Err(IdentityError::Malformed.into());
        }
        let decoded = component.len() / 2;
        let mut bytes = Vec::new();
        budget
            .reserve(decoded)
            .map_err(|_| PopulationProjectionError::Denied)?;
        bytes
            .try_reserve_exact(decoded)
            .map_err(|_| PopulationProjectionError::Allocation { requested: decoded })?;
        for pair in component.as_bytes().as_chunks::<2>().0 {
            budget
                .work(2)
                .map_err(|_| PopulationProjectionError::Denied)?;
            bytes.push((hex_digit(pair[0])? << 4) | hex_digit(pair[1])?);
        }

        // A genuine admitted P is a flat Source(4)/Model(3) string array.
        // Fund the shared exact reader's two input passes before parsing it;
        // its actual heap requests still go through the SAME caller below.
        let parse = decoded
            .checked_mul(2)
            .ok_or(PopulationProjectionError::SizeOverflow)?;
        work(budget, parse)?;
        let max_input =
            u64::try_from(decoded).map_err(|_| PopulationProjectionError::SizeOverflow)?;
        let document = filament_canonical::read_exact_with_reservation(
            &bytes,
            max_input,
            &mut ReaderAdmission(budget),
        )
        .map_err(|error| match error {
            filament_canonical::ReadError::ReservationDenied { .. } => {
                PopulationProjectionError::Denied
            }
            filament_canonical::ReadError::Allocation { requested } => {
                PopulationProjectionError::Allocation { requested }
            }
            original => PopulationProjectionError::Identity(IdentityError::Read(original)),
        })?;
        budget
            .work(1)
            .map_err(|_| PopulationProjectionError::Denied)?;
        let root = document.root();
        let Node::Array(mut items) = root.node() else {
            return Err(IdentityError::Malformed.into());
        };
        let len = items.len();
        if !matches!(len, 3 | 4) {
            return Err(IdentityError::Malformed.into());
        }
        // Fixed capacity is the original declaration grammar's arity, not a
        // configurable recursion/storage ceiling or a new JSON data model.
        let mut parts = [root; 4];
        for part in &mut parts[..len] {
            budget
                .work(1)
                .map_err(|_| PopulationProjectionError::Denied)?;
            *part = items.next().ok_or(IdentityError::Malformed)?;
        }
        work(budget, "source".len() + len)?;
        DeclarationScope::read_parts_with(&parts[..len], |text| copy_text(text, budget))
    }
}

struct ReaderAdmission<'budget, B: ?Sized>(&'budget mut B);

impl<B: IntegerDecimalBudget + ?Sized> Reservation for ReaderAdmission<'_, B> {
    #[implements("FR-226-AC-13")]
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0.reserve(bytes).map_err(|_| ReservationDenied)
    }
}

#[implements("FR-226-AC-13")]
fn work(
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
    len: usize,
) -> Result<(), PopulationProjectionError> {
    let units = u64::try_from(len).map_err(|_| PopulationProjectionError::SizeOverflow)?;
    budget
        .work(units)
        .map_err(|_| PopulationProjectionError::Denied)
}

#[implements("FR-226-AC-13")]
fn copy_text(
    text: &str,
    budget: &mut (impl IntegerDecimalBudget + ?Sized),
) -> Result<String, PopulationProjectionError> {
    work(budget, text.len())?;
    budget
        .reserve(text.len())
        .map_err(|_| PopulationProjectionError::Denied)?;
    let mut copy = String::new();
    copy.try_reserve_exact(text.len())
        .map_err(|_| PopulationProjectionError::Allocation {
            requested: text.len(),
        })?;
    copy.push_str(text);
    Ok(copy)
}
#[cfg(test)]
mod tests {
    use filament_exact::{
        Cancel, Charge, ChargePoint, Integer, ReservationDenied as ExactDenied, ScalarLimits,
    };
    use fsl_foundation::budget::{BudgetStop, DiagnosticBudget};
    use fsl_foundation::Setting;
    use ix_trace_rs::trace;

    use super::super::{Carrier, CarrierLeaf, PathEntry, PlaceTemplate};
    use super::*;

    struct Admission<'owner> {
        owner: &'owner DiagnosticBudget,
        denied: Option<BudgetStop>,
    }
    impl Admission<'_> {
        fn admit(&mut self, result: Result<(), BudgetStop>) -> Result<(), ExactDenied> {
            result.map_err(|stop| {
                if self.denied.is_none() {
                    self.denied = Some(stop);
                }
                ExactDenied
            })
        }
    }
    impl filament_exact::Reservation for Admission<'_> {
        fn reserve(&mut self, bytes: usize) -> Result<(), ExactDenied> {
            self.admit(
                self.owner
                    .retain(u64::try_from(bytes).expect("fixture reservation")),
            )
        }
    }
    impl IntegerDecimalBudget for Admission<'_> {
        fn work(&mut self, units: u64) -> Result<(), ExactDenied> {
            self.admit(
                self.owner
                    .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units))),
            )
        }
    }
    fn limits(work_units: u64) -> ScalarLimits {
        ScalarLimits {
            integer_bits: 64,
            decimal_digits: 64,
            scale_expansion: 64,
            text_input_bytes: 64,
            text_scalars: 64,
            normalized_scalars: 64,
            unit_edges: 64,
            value_occurrences: 64,
            work_units,
            result_units: 64,
            projection_bytes: 1_000_000,
        }
    }
    fn model() -> DeclarationScope {
        DeclarationScope::Model {
            identity: "native-model".into(),
            declaration: "ix://native/Population".into(),
        }
    }
    fn place(population: DeclarationScope, owner: String) -> PlaceIdentity {
        PlaceIdentity {
            population,
            owner,
            template: PlaceTemplate {
                scope: model(),
                path: vec![PathEntry::Field {
                    declaring: model(),
                    member: "ix://native/type/clock".into(),
                    carrier: Carrier {
                        layers: Vec::new(),
                        leaf: CarrierLeaf::Clock,
                    },
                }],
            },
            indices: Vec::new(),
        }
    }

    /// Codec-only supplied-scope controls; actual Clock-seed declaration
    /// authentication belongs to the ModelSystem admission/consumer fixture.
    #[trace("FR-226-AC-13")]
    #[test]
    fn projects_exact_source_and_model_populations_through_the_shared_codec() {
        let source = DeclarationScope::Source {
            authority: "π authority".into(),
            identity: "original\"source".into(),
            declaration: "ix://native/original-population".into(),
        };
        for expected in [model(), source] {
            let encoded = place(expected.clone(), "holder".into())
                .encode(filament_canonical::Limits::new(65536))
                .expect("native wellformed place identity");
            let request = Cancel::new();
            let _request_polls = request.count_charges();
            let owner = DiagnosticBudget::new(65536, limits(100_000), &request);
            let mut budget = Admission {
                owner: &owner,
                denied: None,
            };
            assert_eq!(
                PlaceIdentity::population_with(&encoded, &mut budget)
                    .expect("funded original population"),
                expected
            );
            assert_eq!(
                PlaceIdentity::decode(&encoded, filament_canonical::Limits::new(65536))
                    .expect("ordinary decoder unchanged")
                    .population,
                expected
            );
            assert!(owner.usage().retained_bytes > 0);
            assert_eq!(request.charges(), 0);
            assert_eq!(budget.denied, None);
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn population_projection_does_not_parse_or_allocate_the_other_components() {
        let mut usage = Vec::new();
        for holder in ["h".to_owned(), "long-original-owner".repeat(1024)] {
            let encoded = place(model(), holder)
                .encode(filament_canonical::Limits::new(100_000))
                .expect("same admitted P with different owner component");
            let owner = DiagnosticBudget::new(65536, limits(100_000), &Cancel::new());
            let mut budget = Admission {
                owner: &owner,
                denied: None,
            };
            assert_eq!(
                PlaceIdentity::population_with(&encoded, &mut budget).expect("P-only projection"),
                model()
            );
            usage.push(owner.usage());
        }
        assert_eq!(
            usage[0], usage[1],
            "projection work/storage depends only on the actual P component"
        );
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn zero_storage_work_and_malformed_native_seed_keep_distinct_causes() {
        let encoded = place(model(), "holder".into())
            .encode(filament_canonical::Limits::new(65536))
            .expect("native fixture");
        for (storage, work) in [(0, 100_000), (65536, 0)] {
            let owner = DiagnosticBudget::new(storage, limits(work), &Cancel::new());
            let mut budget = Admission {
                owner: &owner,
                denied: None,
            };
            assert!(matches!(
                PlaceIdentity::population_with(&encoded, &mut budget),
                Err(PopulationProjectionError::Denied)
            ));
            match budget.denied {
                Some(BudgetStop::Limit(stop)) => {
                    assert_eq!(stop.setting(), Setting::AnalysisRetainedBytes)
                }
                Some(BudgetStop::Accounting(record)) => {
                    assert_eq!(record.limit_kind, filament_exact::LimitKind::WorkUnits)
                }
                other => panic!("original caller stop: {other:?}"),
            }
        }
        let owner = DiagnosticBudget::new(65536, limits(100_000), &Cancel::new());
        let mut budget = Admission {
            owner: &owner,
            denied: None,
        };
        let malformed = encoded.replacen("5b", "5B", 1);
        assert!(matches!(
            PlaceIdentity::population_with(&malformed, &mut budget),
            Err(PopulationProjectionError::Identity(
                IdentityError::Malformed
            ))
        ));
        assert_eq!(
            budget.denied, None,
            "codec shape evidence cannot be replaced by a budget cause"
        );
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's own finite-horizon measure objective, product key and
//! document (FR-1051 P-1 and P-3, FR-1043 "Objective" and "Product and
//! payoff").
//!
//! The objective members are read from the checked claim as FR-1043 states
//! them, the product key is the FR-196 eight-member key over the shared S-3
//! measure control, and each document row's rank is the `remaining` count of
//! the key's control at an undecided state and 0 at a decided one, read from
//! the producer's own product. The checker derives each of these with its own
//! code and compares; the two sides share the data types
//! (`MeasureObjective`, `MeasureProbabilityDocument`, `FairnessRecord`), the
//! S-3 measure control and key form, and the C-2 document assembler, never a
//! derivation.

use std::cell::RefCell;
use std::collections::BTreeMap;

use filament_canonical::{Reservation, ReservationDenied};
use filament_checked::model::probabilistic::Bound;
use filament_checked::model::probabilistic::BoundedMeasure;
use filament_checked::model::probabilistic::Event;
use filament_checked::model::probabilistic::ProbForm;
use filament_checked::model::probabilistic::ProbScheduler;
use filament_checked::model::probabilistic::Weighting;
use filament_checked::model::temporal::TemporalProfile;
use filament_exact::{Cancel, ObjectReference, Rational};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::probabilistic::key::{MeasureProductKey, RewardKey};
use fsl_eval::probabilistic::ProbabilisticKeyBudget as _;
use fsl_eval::probabilistic::{Accumulator, MeasureComparison, MeasurePayoff, MonitorState};
use fsl_eval::simulation::model::{ModelSystem, ProbabilisticKeyBudgetAdapter};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_package::ObligationIdentity;
use fsl_replay::{
    assemble_measure_probability_document, ExactProbabilityCertificate, MeasureObjective,
    MeasurePayoffKind, MeasureProbabilityDocument, ProbabilityDocumentError,
    ProbabilityDocumentLimits, ProbabilityObjective, ProbabilityProductKey,
    ProbabilityRewardObjective,
};
use ix_trace_rs::implements;

use super::candidate::NativeProbabilityAdmission;
use super::model_graph::poll;
use crate::exact_probabilistic::{ItemExec, ProbProduct, Q};

test_support_public!(pub(super),
/// The producer's reading of a measure claim: the terminal payoff it solves
/// with and the objective members it writes.
struct MeasureSelection {
    /// The decided-state payoff (FR-1043 "Product and payoff").
    pub payoff: MeasurePayoff,
    /// The document's objective members (FR-1043 "Objective").
    pub objective: MeasureObjective,
}
);

test_support_public!(pub(super),
/// Read `claim`'s finite-horizon measure objective for the payoff `payoff`.
///
/// # Errors
/// `Unsupported` outside the untimed event-position profile, for a delay
/// weighting or another measure; `ObjectiveMismatch` for a payoff the claim's
/// form does not have; the reward's or fairness records' refusal; the
/// ceilings; or the cancellation cause.
#[implements("FR-203-AC-29")]
fn measure_objective(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    payoff: MeasurePayoffKind,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
    storage: &mut u64,
) -> Result<MeasureSelection, ProbabilityDocumentError> {
    use fsl_eval::simulation::model::{TimedSubjectRefusal, TimedSystem};
    poll(cancel)?;
    let timed_profile =
        fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            == Some(TemporalProfile::Timed);
    let event_position_profile =
        fsl_semantics::check::temporal_profile_from_identity(claim.profile().identity())
            == Some(TemporalProfile::EventPositionFalseExtension);
    let timed_subject = TimedSystem::for_subject(system, claim.subject(), &exec.ctx());
    if !(timed_profile && timed_subject.is_ok())
        && !(event_position_profile
            && matches!(timed_subject, Err(TimedSubjectRefusal::NoTimedModel { .. })))
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    // The measure, the claim's bound, the quantile level and the measure's
    // comparison `M op c`, by form and payoff.
    let (measure, bound, level, compared) = match (&claim.form(), payoff) {
        (
            ProbForm::Probability {
                event: Event::Compare { measure, bound: on },
                bound,
            },
            MeasurePayoffKind::Event,
        ) => (Measured::Bounded(measure), bound, None, Some(on)),
        (
            ProbForm::Quantile {
                measure,
                threshold,
                q,
            },
            MeasurePayoffKind::Satisfied
            | MeasurePayoffKind::Activated
            | MeasurePayoffKind::Shifted,
        ) => (
            Measured::Bounded(measure),
            threshold,
            Some(q),
            Some(threshold),
        ),
        (ProbForm::MeanOfFraction { fraction, bound }, MeasurePayoffKind::Fraction) => {
            (Measured::Fraction(fraction), bound, None, None)
        }
        _ => return Err(ProbabilityDocumentError::ObjectiveMismatch),
    };
    // A `>= c` quantile compares `M < c` (FR-1043 "Objective": `"lt"`).
    let at_least_quantile = level.is_some() && matches!(bound, Bound::AtLeast(_));
    let comparison = compared.map(|on| match on {
        Bound::AtMost(_) => MeasureComparison::Le,
        Bound::AtLeast(_) if at_least_quantile => MeasureComparison::Lt,
        Bound::AtLeast(_) => MeasureComparison::Ge,
    });
    let threshold = compared.map(|on| match on {
        Bound::AtLeast(value) | Bound::AtMost(value) => value.clone(),
    });
    let (kind, mut window, reward_name) = match measure {
        Measured::Bounded(BoundedMeasure::Steps { within, .. }) => ("steps", *within, None),
        Measured::Bounded(BoundedMeasure::Accumulate { reward, within, .. }) => {
            ("accumulate", *within, Some(reward))
        }
        Measured::Bounded(BoundedMeasure::Fraction(fraction)) | Measured::Fraction(fraction) => {
            match &fraction.weight() {
                None => ("fraction", fraction.window(), None),
                Some(Weighting::Reward(name)) => ("weighted-fraction", fraction.window(), Some(name)),
                Some(Weighting::Delay) => return Err(ProbabilityDocumentError::Unsupported),
            }
        }
        Measured::Bounded(_) => return Err(ProbabilityDocumentError::Unsupported),
    };
    let timed = if timed_profile {
        let (objective, horizon) =
            crate::exact_probabilistic::timed_measure_objective(system, claim, exec)
                .map_err(timed_objective_error)?;
        window = horizon;
        Some(objective)
    } else {
        None
    };
    let reward = match reward_name {
        Some(name) => Some(reward_objective(
            system, claim, name, limits, cancel, exec, storage,
        )?),
        None => None,
    };
    // FR-1043 "Product and payoff": the minimum for `AtLeast` and the `<= c`
    // quantile, the maximum for `AtMost` and the `>= c` quantile.
    let optimization = match (&claim.scheduler(), level, bound) {
        (ProbScheduler::Workload(_), _, _) => ProbabilityObjective::Workload,
        (ProbScheduler::Every, Some(_), _) if at_least_quantile => ProbabilityObjective::Maximum,
        (ProbScheduler::Every, Some(_), _) | (ProbScheduler::Every, None, Bound::AtLeast(_)) => {
            ProbabilityObjective::Minimum
        }
        (ProbScheduler::Every, None, Bound::AtMost(_)) => ProbabilityObjective::Maximum,
    };
    let fairness = if claim.fairness().is_empty() {
        Vec::new()
    } else {
        super::fairness_records::admit_fair_profile(claim)?;
        super::fairness_records::fair_records(system, claim, limits, cancel, exec)?
    };
    let compared = || match (comparison, threshold) {
        (Some(op), Some(value)) => Ok((op, copy_value(exec, value)?)),
        _ => Err(ProbabilityDocumentError::Malformed),
    };
    let terminal = match payoff {
        MeasurePayoffKind::Event => {
            let (op, value) = compared()?;
            MeasurePayoff::Event(op, value)
        }
        MeasurePayoffKind::Satisfied => {
            let (op, value) = compared()?;
            MeasurePayoff::Satisfied(op, value)
        }
        MeasurePayoffKind::Activated => MeasurePayoff::Activated,
        MeasurePayoffKind::Shifted => {
            let (op, value) = compared()?;
            MeasurePayoff::Shifted(
                op,
                value,
                copy_value(
                    exec,
                    level.ok_or(ProbabilityDocumentError::Malformed)?,
                )?,
            )
        }
        MeasurePayoffKind::Fraction => MeasurePayoff::Fraction,
    };
    // `comparison` and `threshold` are null for `activated` and `fraction`;
    // `level` is `q` for `shifted` only.
    let written = !matches!(
        payoff,
        MeasurePayoffKind::Activated | MeasurePayoffKind::Fraction
    );
    Ok(MeasureSelection {
        payoff: terminal,
        objective: MeasureObjective {
            kind,
            window,
            reward,
            comparison: comparison.filter(|_| written),
            threshold: threshold
                .filter(|_| written)
                .map(|value| super::arithmetic::owned_copy(exec, value))
                .transpose()
                .map_err(|fail| match fail {
                    crate::exact_probabilistic::Fail::Stopped(record) => {
                        ProbabilityDocumentError::Stopped(record)
                    }
                    crate::exact_probabilistic::Fail::Kernel(stop) => {
                        ProbabilityDocumentError::Kernel(stop)
                    }
                })?,
            level: level
                .filter(|_| payoff == MeasurePayoffKind::Shifted)
                .map(|value| super::arithmetic::owned_copy(exec, value))
                .transpose()
                .map_err(|fail| match fail {
                    crate::exact_probabilistic::Fail::Stopped(record) => {
                        ProbabilityDocumentError::Stopped(record)
                    }
                    crate::exact_probabilistic::Fail::Kernel(stop) => {
                        ProbabilityDocumentError::Kernel(stop)
                    }
                })?,
            optimization,
            fairness,
            timed,
        },
    })
}
);

fn copy_value(exec: &ItemExec<'_>, value: &Rational) -> Result<Q, ProbabilityDocumentError> {
    exec.copy(value).map_err(|failure| match failure {
        crate::exact_probabilistic::Fail::Stopped(record) => {
            ProbabilityDocumentError::Stopped(record)
        }
        crate::exact_probabilistic::Fail::Kernel(stop) => ProbabilityDocumentError::Kernel(stop),
    })
}

fn timed_objective_error(
    refusal: crate::exact_probabilistic::ProductRefusal,
) -> ProbabilityDocumentError {
    use crate::exact_probabilistic::{ProductRefusal, ProductStop};
    use fsl_replay::ExactProbBuildIssue;

    match refusal {
        ProductRefusal::Stopped(ProductStop::Record(record)) => {
            ProbabilityDocumentError::Stopped(record)
        }
        ProductRefusal::Stopped(ProductStop::Cancelled(cause)) => {
            ProbabilityDocumentError::Cancelled(cause)
        }
        ProductRefusal::Stopped(ProductStop::Limit { limit, value }) => {
            ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::Limit { limit, value }))
        }
        ProductRefusal::Stopped(ProductStop::NativeConstruction(stop))
        | ProductRefusal::Expansion(stop) => {
            ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::Expansion(stop)))
        }
        ProductRefusal::Document(error) => *error,
        ProductRefusal::Internal(_) => {
            ProbabilityDocumentError::Build(Box::new(ExactProbBuildIssue::BrokenInvariant))
        }
        _ => ProbabilityDocumentError::Unsupported,
    }
}

enum Measured<'a> {
    Bounded(&'a BoundedMeasure),
    Fraction(&'a filament_checked::model::probabilistic::FractionMeasure),
}

/// FR-196's `[model_node, identifier]` and unit of the claim's reward.
#[implements("FR-940-AC-39")]
fn reward_objective(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    name: &filament_exact::Identifier,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
    storage: &mut u64,
) -> Result<ProbabilityRewardObjective, ProbabilityDocumentError> {
    super::reward_admission::reward_objective(system, claim, name, limits, cancel, exec, storage)
}

test_support_public!(pub(super),
/// FR-196's complete measure product key of a model state: the canonical
/// model bytes `raw`, the measure control and amounts, the pending draw and
/// the reward descriptor, under the identity byte policy and the item's
/// storage.
///
/// # Errors
/// Noncanonical model bytes, a control or reward that is not the measure's,
/// the storage refusal, the identity byte ceiling, or the
/// cancellation cause.
#[allow(clippy::too_many_arguments)]
#[implements("FR-196-AC-6", "FR-196-AC-9")]
fn measure_product_key(
    binding: Option<&ObjectReference>,
    raw: &[u8],
    control: MonitorState,
    accumulator: &Accumulator,
    pending: Option<&[u8]>,
    reward: Option<&ProbabilityRewardObjective>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
    storage: &mut u64,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    poll(cancel)?;
    let context = exec.ctx();
    let mut admission = NativeProbabilityAdmission::new(exec);
    let mut key_budget_adapter = ProbabilisticKeyBudgetAdapter::new(&context);
    let result = {
        let budget = RefCell::new(&mut admission);
        let identity = IdentityLimits::default();
        (|| {
            let model = parse(raw, identity, &budget)?;
            if encode(&model, identity, &budget)? != raw {
                return Err(ProbabilityDocumentError::Unsupported);
            }
            let pending = pending
                .map(|bytes| parse(bytes, identity, &budget))
                .transpose()?;
            let key_budget = RefCell::new(&mut key_budget_adapter);
            let key = MeasureProductKey {
                binding,
                model: model.root(),
                control,
                accumulator,
                pending: pending.as_ref().map(filament_canonical::Document::root),
                reward: reward.map(|reward| RewardKey {
                    model: &reward.model,
                    name: &reward.name,
                    unit: reward.unit.as_ref(),
                }),
                budget: &key_budget,
                max_bytes: identity.input_bytes,
            };
            key.validate()
                .map_err(|_| ProbabilityDocumentError::Unsupported)?;
            encode(&key, identity, &budget).map(ProbabilityProductKey::from_canonical_bytes)
        })()
    };
    // An integer the key writer could not render under the route's bounds
    // reaches the encoder as a denied reservation; its stop is the refusal.
    let key_stop = key_budget_adapter.take_stop();
    result.map_err(|error| match key_stop {
        Some(stop) => super::candidate::stop_error(&context, stop),
        None => error,
    })
}
);

/// A reservation charged to the item's shared admission.
struct Charged<'a, 'b, 'c, 'd>(
    &'a RefCell<&'b mut NativeProbabilityAdmission<'c, 'd>>,
);

impl Reservation for Charged<'_, '_, '_, '_> {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.0
            .borrow_mut()
            .reserve(bytes)
            .map_err(|_| ReservationDenied)
    }
}

fn parse(
    bytes: &[u8],
    identity: IdentityLimits,
    budget: &RefCell<&mut NativeProbabilityAdmission<'_, '_>>,
) -> Result<filament_canonical::Document, ProbabilityDocumentError> {
    filament_canonical::read_with_reservation(bytes, identity.input_bytes, &mut Charged(budget))
        .map_err(|error| match error {
            filament_canonical::ReadError::ReservationDenied { .. } => budget.borrow_mut().denied(),
            filament_canonical::ReadError::Allocation { requested } => {
                ProbabilityDocumentError::KeyEncoding(EncodingRefusal::Allocation { requested })
            }
            filament_canonical::ReadError::Limit(limit) => ProbabilityDocumentError::KeyEncoding(
                EncodingRefusal::Limit(fsl_foundation::diagnostic::LimitExceeded::new(
                    fsl_foundation::Setting::IdentityInputBytes,
                    identity.input_bytes,
                    u128::from(limit.required),
                )),
            ),
            other => ProbabilityDocumentError::KeyEncoding(EncodingRefusal::NoEncoding(
                other.to_string(),
            )),
        })
}

fn encode(
    value: &impl filament_canonical::Encode,
    identity: IdentityLimits,
    budget: &RefCell<&mut NativeProbabilityAdmission<'_, '_>>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    super::keys::encode_charged(value, identity.input_bytes, &mut Charged(budget)).map_err(
        |error| match error {
            filament_canonical::Error::ReservationDenied { .. } => budget.borrow_mut().denied(),
            other => ProbabilityDocumentError::KeyEncoding(EncodingRefusal::of(&other, identity)),
        },
    )
}

test_support_public!(pub(super),
/// FR-1043's rank of a measure control: its `remaining` count while
/// undecided, 0 once decided.
///
/// # Errors
/// `Malformed` for a control that is not a measure or fraction control.
#[implements("FR-1042-AC-12")]
fn measure_rank(control: MonitorState) -> Result<u64, ProbabilityDocumentError> {
    if control.is_decided() {
        return Ok(0);
    }
    match control {
        MonitorState::Measure { remaining, .. } | MonitorState::Fraction { remaining } => {
            Ok(remaining)
        }
        _ => Err(ProbabilityDocumentError::Malformed),
    }
}
);

/// The ranking of `certificate`'s rows, in its order, over `product`'s keys.
fn ranking(
    product: &ProbProduct,
    certificate: &ExactProbabilityCertificate,
    cancel: &Cancel,
) -> Result<Vec<(ProbabilityProductKey, u64)>, ProbabilityDocumentError> {
    let mut ranks = BTreeMap::new();
    for state in &product.states {
        poll(cancel)?;
        let (Some(key), Some(control)) = (state.certificate_state.as_ref(), state.monitor) else {
            return Err(ProbabilityDocumentError::Malformed);
        };
        ranks.insert(key, measure_rank(control)?);
    }
    Ok(certificate
        .values
        .iter()
        .filter_map(|row| ranks.get(&row.state).map(|rank| (row.state.clone(), *rank)))
        .collect())
}

/// The unchecked exact measure document of `certificate`'s values for the
/// payoff `payoff`, ranked from `product`, the product the values were
/// solved over. It solves nothing and grants no acceptance; a partial
/// product's `lower` document is written the same way over the rows it
/// names.
///
/// # Errors
/// As [`measure_objective`], or `Malformed` for a product state without its
/// key or control.
#[allow(clippy::too_many_arguments)]
#[implements("FR-203-AC-29")]
pub(super) fn measure_document(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &ObligationIdentity,
    product: &ProbProduct,
    certificate: &ExactProbabilityCertificate,
    payoff: MeasurePayoffKind,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
) -> Result<MeasureProbabilityDocument, ProbabilityDocumentError> {
    let mut storage = 0;
    let selected = measure_objective(system, claim, payoff, limits, cancel, exec, &mut storage)?;
    Ok(assemble_measure_probability_document(
        item.clone(),
        payoff,
        certificate
            .checked_copy(exec.bounds(), exec.storage())
            .map_err(|stop| ProbabilityDocumentError::Kernel(Box::new(stop)))?
            .values,
        ranking(product, certificate, cancel)?,
        selected.objective,
        false,
    ))
}

/// The value-free `vacuous` quantile document: the `satisfied` objective
/// with no values or ranks. Only the checker proves vacuity.
///
/// # Errors
/// `MalformedMember("mode")` for a claim that is not a quantile, or as
/// [`measure_objective`].
#[implements("FR-203-AC-29")]
pub(super) fn vacuous_measure_document(
    system: &ModelSystem<'_>,
    claim: fsl_replay::ClaimRef<'_>,
    item: &ObligationIdentity,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    exec: &ItemExec<'_>,
) -> Result<MeasureProbabilityDocument, ProbabilityDocumentError> {
    if !matches!(claim.form(), ProbForm::Quantile { .. }) {
        return Err(ProbabilityDocumentError::MalformedMember("mode"));
    }
    let mut storage = 0;
    let selected = measure_objective(
        system,
        claim,
        MeasurePayoffKind::Satisfied,
        limits,
        cancel,
        exec,
        &mut storage,
    )?;
    Ok(assemble_measure_probability_document(
        item.clone(),
        MeasurePayoffKind::Satisfied,
        Vec::new(),
        Vec::new(),
        selected.objective,
        true,
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Rational;
    use fsl_eval::probabilistic::{Amount, MeasurePhase};
    use ix_trace_rs::trace;

    /// A bare FR-101 simulation-state form, members in RFC 8785 order.
    const MODEL: &str = r#"{"bounds":[],"control":[],"memory":[],"observations":[],"queues":[],"roles":[],"semantic":[],"type":"simulation-state"}"#;

    fn limits() -> ProbabilityDocumentLimits {
        ProbabilityDocumentLimits {
            bytes: 1_000_000,
            storage_bytes: 8_000_000,
            states: 128,
            edges: 1024,
            scalar_bits: 128,
        }
    }

    fn key(
        control: MonitorState,
        accumulator: &Accumulator,
    ) -> Result<String, ProbabilityDocumentError> {
        key_with_binding(None, control, accumulator).map(|(key, _)| key)
    }

    fn key_with_binding(
        binding: Option<&ObjectReference>,
        control: MonitorState,
        accumulator: &Accumulator,
    ) -> Result<(String, u64), ProbabilityDocumentError> {
        let cancel = Cancel::new();
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let exec = root.exec();
        let mut storage = 0;
        measure_product_key(
            binding,
            MODEL.as_bytes(),
            control,
            accumulator,
            None,
            None,
            limits(),
            &cancel,
            &exec,
            &mut storage,
        )
        .map(|key| (String::from_utf8(key.as_bytes().to_vec()).unwrap(), storage))
    }

    /// FR-196's eight members for an `on origin` steps measure: null binding,
    /// instance and activation, the state-key form, the `["measure",
    /// remaining, phase]` control, the `["steps", activated, amount]` sums
    /// (a steps amount as its integer) and a null pending draw.
    #[trace("FR-196-AC-6", "FR-1043-AC-1")]
    #[test]
    fn the_measure_key_writes_the_eight_fr196_members() {
        let written = key(
            MonitorState::Measure {
                remaining: 3,
                phase: MeasurePhase::Active,
            },
            &Accumulator::Steps {
                activated: true,
                amount: Amount::Exact(Rational::from_integer(1_i64.into())),
            },
        )
        .unwrap();
        assert_eq!(
            written,
            format!(
                r#"["filament.probability-product-key/v1",null,null,null,["filament.simulation.state-key/v1",{MODEL}],["measure","3","active"],["steps",true,"1"],null]"#
            )
        );
        let censored = key(
            MonitorState::Measure {
                remaining: 0,
                phase: MeasurePhase::Censored,
            },
            &Accumulator::Steps {
                activated: true,
                amount: Amount::Censored,
            },
        )
        .unwrap();
        assert!(
            censored.ends_with(r#"["measure","0","censored"],["steps",true,["censored"]],null]"#),
            "{censored}"
        );
    }

    /// Encoding a bound key through the charged sink must release the model
    /// budget borrow before the sink asks that same budget for output bytes.
    #[trace("FR-196-AC-6")]
    #[test]
    fn bound_measure_key_releases_budget_before_charged_sink_writes() {
        let binding = ObjectReference::new(
            crate::test_ids::universe_id([1]),
            crate::test_ids::effective_id([2]),
            filament_exact::ObjectId::new("c").expect("a key"),
        );
        let control = MonitorState::Measure {
            remaining: 3,
            phase: MeasurePhase::Active,
        };
        let accumulator = Accumulator::Steps {
            activated: true,
            amount: Amount::Exact(Rational::from_integer(1_i64.into())),
        };
        let (written, charged_storage) = key_with_binding(Some(&binding), control, &accumulator)
            .expect("the charged sink can reborrow the budget after key projection");
        let reference = fsl_eval::simulation::model::reference_canonical_text(&binding)
            .expect("the model reference projection");
        assert!(
            charged_storage >= u64::try_from(written.len()).expect("key length fits u64"),
            "the emitted bytes, including the reference at its FR-196 position, are admitted"
        );
        assert_eq!(
            written,
            format!(
                r#"["filament.probability-product-key/v1",{reference},null,null,["filament.simulation.state-key/v1",{MODEL}],["measure","3","active"],["steps",true,"1"],null]"#
            )
        );
    }

    /// A noncanonical model body and a fraction control over steps sums are
    /// refused; no key is written.
    #[trace("FR-196-AC-9")]
    #[test]
    fn the_measure_key_refuses_a_noncanonical_body_and_a_mismatched_control() {
        let cancel = Cancel::new();
        let root = crate::test_context::TestRoot::with_cancel(&cancel);
        let exec = root.exec();
        let steps = Accumulator::Steps {
            activated: false,
            amount: Amount::Exact(Rational::from_integer(0_i64.into())),
        };
        let spaced = br#"{ "bounds":[]}"#;
        assert!(measure_product_key(
            None,
            spaced,
            MonitorState::Measure {
                remaining: 1,
                phase: MeasurePhase::Inactive
            },
            &steps,
            None,
            None,
            limits(),
            &cancel,
            &exec,
            &mut 0,
        )
        .is_err());
        assert!(key(MonitorState::Fraction { remaining: 1 }, &steps).is_err());
    }

    /// FR-1043 "Product and payoff": an undecided control ranks by its
    /// `remaining` count and a decided one ranks 0.
    #[trace("FR-1042-AC-12", "FR-1043-AC-1")]
    #[test]
    fn a_rank_is_the_remaining_count_until_the_control_is_decided() {
        for (control, rank) in [
            (
                MonitorState::Measure {
                    remaining: 4,
                    phase: MeasurePhase::Inactive,
                },
                4,
            ),
            (
                MonitorState::Measure {
                    remaining: 2,
                    phase: MeasurePhase::Active,
                },
                2,
            ),
            (
                MonitorState::Measure {
                    remaining: 2,
                    phase: MeasurePhase::Complete,
                },
                0,
            ),
            (MonitorState::Fraction { remaining: 3 }, 3),
            (MonitorState::Fraction { remaining: 0 }, 0),
        ] {
            assert_eq!(measure_rank(control).unwrap(), rank, "{control:?}");
        }
    }
}

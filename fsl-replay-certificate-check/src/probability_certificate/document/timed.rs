// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-921's independent timed-product certificate admission.

use super::measure;
use super::*;
use crate::probability_certificate::region_key::NativeRegionKey;
use crate::timed::clock_constraints;
use num_integer::Integer as _;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

use filament_exact::{Integer, Rational};
use fsl_eval::simulation::model::{ClockValuation, ModelSimState, TimedState, TimedSystem};
use ix_trace_rs::implements;
use serde_json::{json, Value as JsonValue};

/// A shared test check for constructing exact probability values.
#[cfg(test)]
pub(crate) fn unbounded_probability_check() -> &'static ProbabilityCheck<'static> {
    let limits = crate::probability_certificate::document::tests::limits();
    let bounds: &'static ProbabilityBounds =
        Box::leak(Box::new(ProbabilityBounds::new(&limits, &Cancel::new())));
    Box::leak(Box::new(ProbabilityCheck::start(bounds)))
}

#[cfg(test)]
pub(crate) fn probability_fixture_integer(value: i64) -> Rational {
    unbounded_probability_check()
        .integer(value)
        .expect("fixture integer fits the test check")
}

mod admission;
mod chain;
mod chain_replay;
mod class_race;
mod elapsed;
mod expected_elapsed;
mod source_action;
pub(in crate::probability_certificate) use elapsed::{
    check_general_long_run, first_free_undefined_race, replay_general_long_run,
};
mod mean_bounds;
mod mean_policy;
pub(in crate::probability_certificate) use mean_policy::replay as replay_mean_subsystem;
mod region;
mod residual;
mod run;
pub(in crate::probability_certificate) use run::timed_prefix_without_operation;
mod tail;
mod window;
mod workload_input;
mod workload_race;
#[cfg(feature = "test-support")]
pub(crate) use admission::timed_certificate_route;
pub(in crate::probability_certificate) use window::activation_members;
use workload_input::{admit_workload, workload_weight};
use workload_race::weighted_orderings;

#[implements(
    "FR-921-AC-3",
    "FR-203-AC-30",
    "FR-204-AC-21",
    "FR-921-AC-16",
    "FR-921-AC-17",
    "FR-921-AC-18",
    "FR-921-AC-19",
    "FR-921-AC-20",
    "FR-1051-AC-24"
)]
#[allow(clippy::too_many_arguments)]
#[implements(
    "FR-1042-AC-11",
    "FR-201-AC-81",
    "FR-201-AC-82",
    "FR-201-AC-83",
    "FR-201-AC-84",
    "FR-201-AC-88",
    "FR-201-AC-89"
)]
#[implements("FR-196-AC-9")]
#[implements("FR-920-AC-16")]
pub(super) fn check(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    relation: super::super::ValueRelation,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    if !crate::probability_certificate::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut storage = 0;
        let mut fairness_records = Vec::new();
        let document = read_document_profile(
            bytes,
            limits,
            cancel,
            meter,
            false,
            Some(&mut fairness_records),
            &mut storage,
            None,
        )?;
        if &document.identity != item {
            return Err(ProbabilityDocumentError::IdentityMismatch);
        }
        let claim = bind_claim(claims, item, cancel)?;
        let Some(objective) = document.timed.as_ref() else {
            return Err(ProbabilityDocumentError::MalformedMember("objective"));
        };
        // A refuting chain is evidence against a claim, never a value certificate
        // for it: it is read only by `check_chain_refutation`.
        if objective.chain.is_some() {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        let timed = fsl_eval::simulation::model::TimedSystem::for_subject(
            system,
            claim.subject(),
            &meter.ctx(),
        )
        .map_err(|refusal| timed_refusal(meter, refusal))?;
        let value_free_elapsed = objective.form == TimedProbabilityForm::ElapsedQuantile
            && document.values.is_empty()
            && document.ranking.is_empty()
            && document.targets.is_empty();
        // The route table normally controls certificate admission. A validated
        // value-free elapsed document may use the region enumerator to establish
        // nonactivation even where the table does not admit a numeric certificate.
        let route = match admission::certificate_route(system, &timed, claim, limits, cancel) {
            Ok(route) => route,
            Err(ProbabilityDocumentError::ObjectiveMismatch)
                if value_free_elapsed && objective.route == TimedProbabilityRoute::Region =>
            {
                TimedProbabilityRoute::Region
            }
            Err(error) => return Err(error),
        };
        let scale = certificate_scale(system, &timed, claim, route)?;
        if objective.route != route
            || objective.unit != *timed.source().unit_node()
            || objective.scale != scale
        {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        let deadline = objective.form == TimedProbabilityForm::Deadline;
        if objective.form == TimedProbabilityForm::ExpectedElapsed
            && fsl_semantics::check::claim_reads_clock(claim)
            && (route != TimedProbabilityRoute::Digital
                || !matches!(relation, super::super::ValueRelation::Lower(_)))
        {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        if objective.form == TimedProbabilityForm::ExpectedElapsed
            && matches!(relation, super::super::ValueRelation::Lower(_))
        {
            if document.optimization == ProbabilityObjective::Maximum {
                return mean_policy::check(
                    system,
                    claim,
                    bytes,
                    document,
                    &timed,
                    &mut mean_bounds::Context {
                        route,
                        scale,
                        relation,
                        limits,
                        cancel,
                        meter,
                        storage: &mut storage,
                    },
                );
            }
            return mean_bounds::check(
                system,
                claim,
                bytes,
                document,
                &timed,
                &mut mean_bounds::Context {
                    route,
                    scale,
                    relation,
                    limits,
                    cancel,
                    meter,
                    storage: &mut storage,
                },
            );
        }
        if relation != super::super::ValueRelation::Exact && !deadline {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        if objective.form == TimedProbabilityForm::ExpectedElapsed {
            if fairness_records.is_empty() != claim.fairness().is_empty() {
                return Err(ProbabilityDocumentError::ObjectiveMismatch);
            }
            if !fairness_records.is_empty() {
                let expected =
                    super::fairness::checked(system, claim, limits, cancel, meter, &mut storage)?;
                if !super::fairness::same(
                    &expected,
                    &fairness_records,
                    limits,
                    cancel,
                    meter,
                    &mut storage,
                )? {
                    return Err(ProbabilityDocumentError::ObjectiveMismatch);
                }
            }
            return expected_elapsed::check_expected_elapsed(
                system,
                claim,
                bytes,
                document,
                &timed,
                route,
                scale,
                limits,
                cancel,
                meter,
                &mut storage,
            );
        }
        if !fairness_records.is_empty() || !claim.fairness().is_empty() {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        if objective.form == TimedProbabilityForm::TimeWindowMeasure {
            let mut checked = window::check_with(
                system,
                claim,
                document,
                &timed,
                route,
                scale,
                None,
                None,
                limits,
                cancel,
                meter,
                &mut storage,
            )?
            // Only a witness induces no chain.
            .ok_or(ProbabilityDocumentError::Malformed)?;
            if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut checked {
                accepted.document = Some(bytes.into());
            }
            return Ok(checked);
        }
        if objective.form == TimedProbabilityForm::ElapsedQuantile {
            return elapsed::check(
                system,
                claim,
                bytes,
                document,
                &timed,
                route,
                scale,
                limits,
                cancel,
                meter,
                &mut storage,
            );
        }
        if objective.form == TimedProbabilityForm::BoundedMeasure {
            return elapsed::check_event(
                system,
                claim,
                bytes,
                document,
                &timed,
                route,
                scale,
                limits,
                cancel,
                meter,
                &mut storage,
            );
        }
        if !matches!(
            objective.form,
            TimedProbabilityForm::Deadline | TimedProbabilityForm::BoundedWindow
        ) {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        let grid = grid_scale(&timed, claim, route, objective.scale)?;
        let Some((bound, watch)) = bounded_event(claim, grid, meter)? else {
            // A deadline document for a time-window measure names the wrong form.
            if window::claim_measure(claim).is_some() {
                return Err(ProbabilityDocumentError::ObjectiveMismatch);
            }
            return Err(ProbabilityDocumentError::Unsupported);
        };
        // FR-920: a window monitor's document states `bounded-window` on the
        // region route, every other bounded form `deadline`.
        if !bounded_form_matches(&watch, objective.form, route) {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        // The checker reads every window key the document names with its own
        // reader: the residual's normal form and the model and obligation
        // fraction ranks together, which the shared region key encoder leaves to
        // each side (FR-196 "Timed window monitor key").
        if let Watch::Residual { clause, .. } = &watch {
            let keys = document
                .values
                .iter()
                .map(|value| &value.state)
                .chain(&document.targets);
            for key in keys {
                poll(cancel)?;
                residual::read_window_key(clause, key.as_bytes())
                    .map_err(|_| ProbabilityDocumentError::Malformed)?;
            }
        }
        let optimization = match (&claim.scheduler(), &bound) {
            (filament_checked::model::probabilistic::ProbScheduler::Every, Bound::AtLeast(_)) => {
                ProbabilityObjective::Minimum
            }
            (filament_checked::model::probabilistic::ProbScheduler::Every, Bound::AtMost(_)) => {
                ProbabilityObjective::Maximum
            }
            (ProbScheduler::Workload(_), _) => ProbabilityObjective::Workload,
        };
        let workload_claim = matches!(
            claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        );
        let optimization_admitted = if workload_claim {
            workload_objective(document.optimization)
        } else {
            document.optimization == optimization
        };
        if !optimization_admitted {
            return Err(ProbabilityDocumentError::OptimizationMismatch);
        }
        if !document.ranking.is_empty() {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        if document.cyclic_dtmc
            || document.event.is_some()
            || !document.failures.is_empty()
            || document.reward.is_some()
            || !claim.fairness().is_empty()
        {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        let binding = claim_binding(system, claim, meter.bounds(), meter.storage())
            .map_err(|_| ProbabilityDocumentError::Unsupported)?
            .map(|binding| binding.reference);
        let graph = match route {
            TimedProbabilityRoute::Digital => enumerate_digital_deadline(
                system,
                &timed,
                claim,
                binding.as_ref(),
                None,
                &watch,
                watch.horizon(),
                objective.scale,
                limits,
                cancel,
                meter,
                &mut storage,
                &mut BTreeMap::new(),
                &mut BTreeSet::new(),
                None,
            )?,
            TimedProbabilityRoute::Region => enumerate_region_deadline(
                system,
                &timed,
                claim,
                binding.as_ref(),
                &watch,
                watch.horizon(),
                grid,
                grid,
                limits,
                cancel,
                meter,
                &mut storage,
                &mut BTreeMap::new(),
                &mut BTreeSet::new(),
                tail::tail_maximises(bound),
            )?,
        };
        // A workload resolves a tie by its weights and leaves the scheduler only
        // the delay choices FR-204 names; the checker's own graph says whether
        // any remain, and the document's objective must say the same.
        let optimization = if workload_claim {
            let residual = class_race::residual_choices(&graph, meter)?;
            workload_objective_for(bound, residual)
        } else {
            optimization
        };
        if document.optimization != optimization {
            return Err(ProbabilityDocumentError::OptimizationMismatch);
        }
        let replay_targets = target_keys(&graph);
        if replay_targets != document.targets {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        if graph.states.len() != document.values.len() {
            return document_admission_error(ProbabilityDocumentError::MalformedMember("values"));
        }
        if !formula_keys_admitted(
            &graph,
            &document.values,
            limits,
            cancel,
            meter,
            &mut storage,
        )? {
            return Ok(ExactProbabilityCertificateCheck::Rejected(
                ProbabilityCertificateRejection {
                    rule: ProbabilityCertificateRule::Malformed,
                    at: ProbabilityCertificateLocus::Member("values"),
                },
            ));
        }
        for row in &document.values {
            super::observe_product_key_membership_check();
            if !graph.states.contains_key(&row.state) {
                return document_admission_error(ProbabilityDocumentError::MalformedMember(
                    "values",
                ));
            }
        }
        let certificate = ExactProbabilityCertificate {
            values: document.values,
        };
        let mut checked = class_race::check_values(
            &graph,
            &certificate,
            scheduler_objective(optimization),
            bound,
            relation,
            limits,
            cancel,
            meter,
            &mut storage,
        )?;
        if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut checked {
            accepted.document = Some(bytes.into());
        }
        Ok(checked)
    })
}

#[implements("FR-920-AC-16")]
fn bounded_form_matches(
    watch: &Watch<'_>,
    form: TimedProbabilityForm,
    route: TimedProbabilityRoute,
) -> bool {
    let window = matches!(watch, Watch::Residual { .. });
    !matches!(watch, Watch::Elapsed(_))
        && window == (form == TimedProbabilityForm::BoundedWindow)
        && (!window || route == TimedProbabilityRoute::Region)
}

#[derive(Clone, Copy)]
enum KeyField {
    Formula,
    Pending,
}

#[implements("FR-196-AC-9")]
fn key_fields<const N: usize>(
    key: &ProbabilityProductKey,
    positions: [usize; N],
    kind: KeyField,
    limits: ProbabilityDocumentLimits,
    admission: &mut ProbabilityKeyAdmission<'_, '_>,
) -> Result<Option<[Vec<u8>; N]>, ProbabilityDocumentError> {
    let parsed = filament_canonical::read_with_reservation(key.as_bytes(), limits.bytes, admission)
        .map_err(|error| match error {
            filament_canonical::ReadError::ReservationDenied { .. } => admission.denied(),
            filament_canonical::ReadError::Allocation { requested } => {
                ProbabilityDocumentError::KeyEncoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                )
            }
            filament_canonical::ReadError::Limit(limit) => {
                exceeded(ProbabilityDocumentLimit::Bytes, limit.bound, limit.required)
            }
            _ => ProbabilityDocumentError::MalformedMember("values"),
        })?;
    let filament_canonical::Node::Array(parts) = parsed.root().node() else {
        return Err(ProbabilityDocumentError::MalformedMember("values"));
    };
    let mut selected = [None; N];
    for (index, node) in parts.enumerate() {
        for (slot, position) in selected.iter_mut().zip(positions) {
            if index == position {
                *slot = Some(node);
            }
        }
    }
    let last = selected
        .last()
        .copied()
        .flatten()
        .ok_or(ProbabilityDocumentError::MalformedMember("values"))?;
    match kind {
        KeyField::Formula => {
            let formula = match last.node() {
                filament_canonical::Node::Array(mut fields) => matches!(
                    fields.next().map(|field| field.node()),
                    Some(filament_canonical::Node::String("formula"))
                ),
                _ => false,
            };
            if !formula {
                return Ok(None);
            }
        }
        KeyField::Pending if matches!(last.node(), filament_canonical::Node::Null) => {
            return Ok(None)
        }
        KeyField::Pending => {}
    }
    let mut encoded = std::array::from_fn(|_| Vec::new());
    for (output, field) in encoded.iter_mut().zip(selected) {
        let field = field.ok_or(ProbabilityDocumentError::MalformedMember("values"))?;
        *output =
            writer::encode_admitted(&field, limits.bytes, admission).map_err(
                |error| match error {
                    filament_canonical::Error::ReservationDenied { .. } => admission.denied(),
                    filament_canonical::Error::Allocation { requested } => {
                        ProbabilityDocumentError::KeyEncoding(
                            fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                        )
                    }
                    filament_canonical::Error::Limit(limit) => {
                        exceeded(ProbabilityDocumentLimit::Bytes, limit.bound, limit.required)
                    }
                    _ => ProbabilityDocumentError::MalformedMember("values"),
                },
            )?;
    }
    Ok(Some(encoded))
}

/// Admit structural monitor identities before looking up complete product keys.
#[implements("FR-196-AC-9")]
pub(super) fn formula_keys_admitted(
    graph: &CheckerGraph,
    values: &[ExactProbabilityValue],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<bool, ProbabilityDocumentError> {
    let mut admission = ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
    fields_admitted(
        graph.states.keys(),
        values.iter().map(|row| &row.state),
        [5],
        KeyField::Formula,
        limits,
        &mut admission,
    )
}

/// Admit the source/binding/draw relation without testing full product membership.
#[implements("FR-196-AC-9")]
pub(super) fn pending_keys_admitted<'a, 'b>(
    graph_keys: impl Iterator<Item = &'a ProbabilityProductKey>,
    keys: impl Iterator<Item = &'b ProbabilityProductKey>,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<bool, ProbabilityDocumentError> {
    let mut admission = ProbabilityKeyAdmission::new(meter, storage, limits.storage_bytes, cancel);
    fields_admitted(
        graph_keys,
        keys,
        [1, 4, 7],
        KeyField::Pending,
        limits,
        &mut admission,
    )
}

#[implements("FR-196-AC-9")]
fn fields_admitted<'a, 'b, const N: usize>(
    graph_keys: impl Iterator<Item = &'a ProbabilityProductKey>,
    keys: impl Iterator<Item = &'b ProbabilityProductKey>,
    positions: [usize; N],
    kind: KeyField,
    limits: ProbabilityDocumentLimits,
    admission: &mut ProbabilityKeyAdmission<'_, '_>,
) -> Result<bool, ProbabilityDocumentError> {
    let mut identities: Vec<[Vec<u8>; N]> = Vec::new();
    let mut plain = false;
    for key in graph_keys {
        poll(admission.cancel())?;
        // The parse of one key is working storage freed before the next key;
        // only the identity fields kept in `identities` stay reserved.
        let mark = admission.storage_mark();
        let Some(fields) = key_fields(key, positions, kind, limits, admission)? else {
            admission.release_to(mark);
            plain = true;
            continue;
        };
        let Err(index) = fields_index(&identities, &fields, admission)? else {
            admission.release_to(mark);
            continue;
        };
        let kept = fields.iter().map(Vec::capacity).sum::<usize>();
        admission.release_to(mark.retaining(kept));
        if identities.len() == identities.capacity() {
            // Grow geometrically and reserve only the added capacity, so the
            // reserved total equals the held capacity rather than its sum
            // over every regrowth.
            let capacity = identities.capacity();
            let grown = capacity
                .max(4)
                .checked_mul(2)
                .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
            let requested = grown
                .checked_sub(capacity)
                .and_then(|added| added.checked_mul(std::mem::size_of::<[Vec<u8>; N]>()))
                .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
            admission
                .reserve(requested)
                .map_err(|_| admission.denied())?;
            identities
                .try_reserve_exact(grown - identities.len())
                .map_err(|_| {
                    ProbabilityDocumentError::KeyEncoding(
                        fsl_foundation::diagnostic::EncodingRefusal::Allocation { requested },
                    )
                })?;
        }
        let moved = identities
            .len()
            .saturating_sub(index)
            .checked_mul(std::mem::size_of::<[Vec<u8>; N]>())
            .and_then(|bytes| u64::try_from(bytes).ok())
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        admission.work(moved).map_err(|_| admission.denied())?;
        identities.insert(index, fields);
    }
    for key in keys {
        poll(admission.cancel())?;
        let mark = admission.storage_mark();
        match key_fields(key, positions, kind, limits, admission)? {
            Some(fields) => {
                if fields_index(&identities, &fields, admission)?.is_err() {
                    return Ok(false);
                }
            }
            None if !plain => return Ok(false),
            None => {}
        }
        admission.release_to(mark);
    }
    Ok(true)
}

#[implements("FR-196-AC-9")]
fn fields_index<const N: usize>(
    identities: &[[Vec<u8>; N]],
    key: &[Vec<u8>; N],
    admission: &mut ProbabilityKeyAdmission<'_, '_>,
) -> Result<Result<usize, usize>, ProbabilityDocumentError> {
    use std::cmp::Ordering;
    let mut low = 0;
    let mut high = identities.len();
    while low < high {
        admission.work(1).map_err(|_| admission.denied())?;
        let middle = low + (high - low) / 2;
        let mut order = Ordering::Equal;
        for (other, field) in identities[middle].iter().zip(key) {
            for (left, right) in other.iter().zip(field) {
                admission.work(1).map_err(|_| admission.denied())?;
                order = left.cmp(right);
                if order != Ordering::Equal {
                    break;
                }
            }
            if order == Ordering::Equal {
                admission.work(1).map_err(|_| admission.denied())?;
                order = other.len().cmp(&field.len());
            }
            if order != Ordering::Equal {
                break;
            }
        }
        match order {
            Ordering::Less => low = middle + 1,
            Ordering::Greater => high = middle,
            Ordering::Equal => return Ok(Ok(middle)),
        }
    }
    Ok(Err(low))
}
#[cfg(test)]
mod formula_admission_tests {
    use super::*;
    use filament_exact::CancelCause;
    use ix_trace_rs::trace;

    fn monitor_key(index: usize) -> ProbabilityProductKey {
        ProbabilityProductKey::from_canonical_bytes(
            format!("[0,1,2,3,4,[\"formula\",\"m{index:06}\"],6,7]").into_bytes(),
        )
    }

    fn monitor_field(index: usize) -> usize {
        format!("[\"formula\",\"m{index:06}\"]").len()
    }

    /// Storage reserved after admitting `count` distinct formula keys.
    fn admitted_storage(count: usize, storage_bytes: u64) -> Result<u64, ProbabilityDocumentError> {
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.storage_bytes = storage_bytes;
        let keys = (0..count).map(monitor_key).collect::<Vec<_>>();
        let cancel = Cancel::new();
        let own_bounds = ProbabilityBounds::new(&limits, &Cancel::new());
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let admitted = {
            let mut admission =
                ProbabilityKeyAdmission::new(meter, &mut storage, limits.storage_bytes, &cancel);
            fields_admitted(
                keys.iter(),
                std::iter::empty(),
                [5],
                KeyField::Formula,
                limits,
                &mut admission,
            )?
        };
        assert!(admitted);
        Ok(storage)
    }

    #[trace("FR-196-AC-9")]
    #[test]
    fn distinct_formula_keys_keep_only_their_identity_fields_reserved() {
        let size = std::mem::size_of::<[Vec<u8>; 1]>();
        for count in [64, 256, 1024] {
            let storage = admitted_storage(count, 1 << 40).unwrap();
            let fields = (0..count).map(monitor_field).sum::<usize>() as u64;
            // The identity fields and the vector holding them, at most doubled
            // by geometric growth: linear in the key count, never the parse of
            // every key nor the sum of every regrowth.
            let vector = (2 * count.max(4) * size) as u64;
            assert!(storage >= fields, "{count} keys: {storage} < {fields}");
            assert!(
                storage <= 2 * fields + vector,
                "{count} keys: {storage} exceeds {} retained bytes",
                2 * fields + vector
            );
        }
    }

    #[trace("FR-204-AC-45")]
    #[test]
    fn the_storage_bound_still_refuses_one_byte_under_one_key_parse_peak() {
        let mut limits = crate::probability_certificate::document::tests::limits();
        let key = monitor_key(0);
        let cancel = Cancel::new();
        let own_bounds = ProbabilityBounds::new(&limits, &Cancel::new());
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        {
            let mut admission = ProbabilityKeyAdmission::new(meter, &mut storage, 1 << 40, &cancel);
            key_fields(&key, [5], KeyField::Formula, limits, &mut admission)
                .unwrap()
                .expect("a formula key");
        }
        let peak = storage;
        assert!(peak > 0);
        limits.storage_bytes = peak - 1;
        let own_bounds = ProbabilityBounds::new(&limits, &Cancel::new());
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        let mut storage = 0;
        let mut admission =
            ProbabilityKeyAdmission::new(meter, &mut storage, limits.storage_bytes, &cancel);
        let refused = fields_admitted(
            [key.clone()].iter(),
            std::iter::empty(),
            [5],
            KeyField::Formula,
            limits,
            &mut admission,
        );
        assert!(
            matches!(
                refused,
                Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::StorageBytes,
                    ..
                })
            ),
            "{refused:?}"
        );
        assert!(admitted_storage(1, peak + 1024).is_ok());
    }

    #[trace("FR-196-AC-9")]
    #[test]
    fn formula_key_search_keeps_the_original_visit_prefix_and_cancellation() {
        let monitors = vec![[b"original formula".to_vec()]];
        let key = [b"original formula".to_vec()];
        let cancel = Cancel::new();
        let mut limits = crate::probability_certificate::document::tests::limits();
        limits.state_edge_visits = 1;
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let meter = ProbabilityCheck::start(&own_bounds);
        meter.visit().expect("original caller prefix");
        let mut storage = 0;
        let result = {
            let mut admission = ProbabilityKeyAdmission::new(&meter, &mut storage, 4096, &cancel);
            fields_index(&monitors, &key, &mut admission)
        };
        let Err(ProbabilityDocumentError::Stopped(record)) = result else {
            panic!("the exhausted original count refuses the key search: {result:?}");
        };
        assert_eq!(
            record.setting,
            Some(crate::probability_certificate::MAX_STATE_EDGE_VISITS)
        );
        assert_eq!(record.bound, Some(1));
        assert_eq!(storage, 0);

        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            let limits = crate::probability_certificate::document::tests::limits();
            let own_bounds = ProbabilityBounds::new(&limits, &cancel);
            let meter = ProbabilityCheck::start(&own_bounds);
            meter.visit_edges(2).expect("original caller prefix");
            cancel.cancel(cause);
            let mut storage = 0;
            let result = {
                let mut admission =
                    ProbabilityKeyAdmission::new(&meter, &mut storage, 4096, &cancel);
                fields_index(&monitors, &key, &mut admission)
            };
            assert!(
                matches!(result, Err(ProbabilityDocumentError::Cancelled(actual)) if actual == cause),
                "the same original cancellation refuses key search: {result:?}"
            );
            assert_eq!(cancel.tripped(), Some(cause));
            assert_eq!(storage, 0);
        }
    }
}

/// Check one inner FR-921 timed-window certificate from an activation root.
#[implements("FR-204-AC-57")]
#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
pub(super) fn check_window_from_activation(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    start: fsl_eval::simulation::model::TimedState,
    instance: &filament_exact::ObjectReference,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<(ExactProbabilityCertificateCheck, ProbabilityProductKey), ProbabilityDocumentError> {
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut storage = 0;
        let mut fairness_records = Vec::new();
        let document = read_document_profile(
            bytes,
            limits,
            cancel,
            meter,
            false,
            Some(&mut fairness_records),
            &mut storage,
            None,
        )?;
        if &document.identity != item || !fairness_records.is_empty() {
            return Err(ProbabilityDocumentError::IdentityMismatch);
        }
        let claim = bind_claim(claims, item, cancel)?;
        if !matches!(claim.scheduler(), ProbScheduler::Workload(_)) || !claim.fairness().is_empty()
        {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let timed = TimedSystem::new(system, &claim.subject().alias, &meter.ctx())
            .map_err(|refusal| timed_refusal(meter, refusal))?;
        let objective = document
            .timed
            .as_ref()
            .ok_or(ProbabilityDocumentError::MalformedMember("objective"))?;
        let scale = window_digital_scale(system, &timed, claim, limits, cancel)?;
        if objective.form != TimedProbabilityForm::TimeWindowMeasure
            || objective.route != TimedProbabilityRoute::Digital
            || objective.unit != *timed.source().unit_node()
            || objective.scale != scale
        {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        let neutral_bound = Bound::AtLeast(meter.integer(0)?);
        let (mut checked, initial) = window::check_with_starts_and_initial(
            system,
            claim,
            document,
            &timed,
            TimedProbabilityRoute::Digital,
            scale,
            Some(&neutral_bound),
            limits,
            cancel,
            meter,
            &mut storage,
            Some(std::slice::from_ref(&start)),
            Some(instance),
        )?;
        if let ExactProbabilityCertificateCheck::Accepted(accepted) = &mut checked {
            accepted.document = Some(bytes.into());
        }
        Ok((checked, initial))
    })
}

#[implements("FR-204-AC-57")]
pub(super) fn window_digital_scale(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
) -> Result<u64, ProbabilityDocumentError> {
    // FR-204's route table, not this envelope, picks the route: a claim whose
    // row is the region route or no route is refused before any rebuild.
    if admission::certificate_route(system, timed, claim, limits, cancel)?
        != TimedProbabilityRoute::Digital
    {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    certificate_scale(system, timed, claim, TimedProbabilityRoute::Digital)
}

/// Check a workload quantile's finite-measure certificate over the
/// independently rebuilt timed window. The measure profile owns the
/// conditional pair; this checker supplies its timed graph and verifies each
/// terminal payoff against that graph before evaluating the ratio.
#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
#[implements("FR-204-AC-56", "FR-1043-AC-1", "FR-921-AC-9")]
pub(super) fn check_measure(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    bytes: &[u8],
    document: measure::MeasureProbabilityDocument,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    use measure::{Conditional, MeasurePayoffKind};

    if !matches!(claim.form(), ProbForm::Quantile { .. })
        || claim.activation().is_each()
        || !matches!(claim.scheduler(), ProbScheduler::Workload(_))
        || !claim.fairness().is_empty()
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let timed = TimedSystem::for_subject(system, claim.subject(), &meter.ctx())
        .map_err(|refusal| timed_refusal(meter, refusal))?;
    let route = admission::certificate_route(system, &timed, claim, limits, cancel)?;
    if route != TimedProbabilityRoute::Digital {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let scale = certificate_scale(system, &timed, claim, route)?;
    let Some(window_claim) =
        window::window_claim(system, claim, scale, limits, cancel, storage, meter)?
    else {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    };
    if window_claim.mean {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    // Each plan owns its objective; the chain is absent, so no value is copied.
    let timed_objective = || TimedProbabilityObjective {
        route,
        unit: timed.source().unit_node().clone(),
        scale,
        form: TimedProbabilityForm::TimeWindowMeasure,
        chain: None,
    };
    let mut numerator_plan = measure::plan(
        system,
        claim,
        MeasurePayoffKind::Satisfied,
        limits,
        cancel,
        meter,
        storage,
    )?;
    let mut denominator_plan = measure::plan(
        system,
        claim,
        MeasurePayoffKind::Activated,
        limits,
        cancel,
        meter,
        storage,
    )?;
    for plan in [&mut numerator_plan, &mut denominator_plan] {
        plan.objective.window = window_claim.watch.query.horizon;
        plan.objective.timed = Some(timed_objective());
    }
    if document.payoff != MeasurePayoffKind::Satisfied
        || document.objective != numerator_plan.objective
        || !document.values.is_empty()
        || !document.ranking.is_empty()
    {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    let (graph, _terminal_values, activated) = window::rebuild(
        system,
        claim,
        &window_claim,
        &timed,
        scale,
        limits,
        None,
        cancel,
        meter,
        storage,
        None,
        None,
    )?;
    if !window_claim.watch.undefined.borrow().is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if let Some(conditional) = document.conditional.as_deref() {
        match conditional {
            Conditional::Vacuous => {
                if document.payoff != MeasurePayoffKind::Satisfied
                    || !document.values.is_empty()
                    || !document.ranking.is_empty()
                    || !activated.is_empty()
                {
                    return Err(ProbabilityDocumentError::MalformedMember("mode"));
                }
                Ok(ExactProbabilityCertificateCheck::AcceptedVacuous(
                    ProbabilityValueFreeAcceptance {
                        document: bytes.to_vec().into_boxed_slice(),
                        side: if numerator_plan.strict {
                            ProbabilityBoundSide::AtMost
                        } else {
                            ProbabilityBoundSide::AtLeast
                        },
                    },
                ))
            }
            Conditional::Ratio(numerator, denominator) => {
                if numerator.identity != document.identity
                    || denominator.identity != document.identity
                    || numerator.payoff != MeasurePayoffKind::Satisfied
                    || denominator.payoff != MeasurePayoffKind::Activated
                    || numerator.objective != numerator_plan.objective
                    || denominator.objective != denominator_plan.objective
                    || !document.values.is_empty()
                    || !document.ranking.is_empty()
                {
                    return Err(ProbabilityDocumentError::MalformedMember("conditional"));
                }
                let numerator_values = match window::check_measure_values(
                    &graph,
                    &activated,
                    numerator,
                    MeasurePayoffKind::Satisfied,
                    limits,
                    cancel,
                    meter,
                )? {
                    Ok(values) => values,
                    Err(check) => return Ok(check),
                };
                let denominator_values = match window::check_measure_values(
                    &graph,
                    &activated,
                    denominator,
                    MeasurePayoffKind::Activated,
                    limits,
                    cancel,
                    meter,
                )? {
                    Ok(values) => values,
                    Err(check) => return Ok(check),
                };
                let numerator_value = numerator_values
                    .get(&graph.initial)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let denominator_value = denominator_values
                    .get(&graph.initial)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                if denominator_value.is_zero() {
                    return Ok(ExactProbabilityCertificateCheck::Rejected(
                        ProbabilityCertificateRejection {
                            rule: ProbabilityCertificateRule::InequalityFails,
                            at: ProbabilityCertificateLocus::ProductState(graph.initial),
                        },
                    ));
                }
                let value = super::arithmetic(
                    filament_exact::RationalArithmetic::Divide(numerator_value, denominator_value),
                    meter,
                    cancel,
                )?;
                measure::check_value_bits(&value, limits.scalar_bits)?;
                let threshold = match &claim.form() {
                    ProbForm::Quantile { q, .. } => q,
                    _ => return Err(ProbabilityDocumentError::ObjectiveMismatch),
                };
                let meets = measure::ordered(
                    if numerator_plan.strict {
                        filament_exact::OrderingOperator::Less
                    } else {
                        filament_exact::OrderingOperator::GreaterOrEqual
                    },
                    &value,
                    threshold,
                    meter,
                    cancel,
                )?;
                if !meets {
                    return Ok(ExactProbabilityCertificateCheck::Rejected(
                        ProbabilityCertificateRejection {
                            rule: ProbabilityCertificateRule::ThresholdMissed,
                            at: ProbabilityCertificateLocus::ProductState(graph.initial),
                        },
                    ));
                }
                measure::acceptance(
                    &document,
                    value,
                    if numerator_plan.strict {
                        ProbabilityBoundSide::AtMost
                    } else {
                        ProbabilityBoundSide::AtLeast
                    },
                    bytes,
                    meter,
                )
            }
        }
    } else {
        Err(ProbabilityDocumentError::MalformedMember("conditional"))
    }
}

/// Check a refutation document of an expected-elapsed claim: the checker
/// rebuilds the stated chain, solves its value itself, requires the stated
/// value to equal it and the value to violate the claim's bound (FR-922-AC-6,
/// FR-922-AC-7). The refuting value, on success.
///
/// # Errors
/// [`ProbabilityDocumentError::IdentityMismatch`] for a claim list other than
/// the one `system` was built from, or a document naming another item;
/// [`ProbabilityDocumentError::Chain`] naming why the chain is refused;
/// admission errors as for a value certificate.
#[allow(clippy::too_many_arguments)]
#[implements("FR-922-AC-6", "FR-922-AC-7", "FR-922-AC-15", "FR-1051-AC-24")]
pub(super) fn check_chain_refutation(
    system: &ModelSystem<'_>,
    claims: &[CheckedProbabilisticClaim],
    item: &ObligationIdentity,
    bytes: &[u8],
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<Rational, ProbabilityDocumentError> {
    if !crate::probability_certificate::claims_match_evaluator(system, claims) {
        return Err(ProbabilityDocumentError::IdentityMismatch);
    }
    let own_bounds = ProbabilityBounds::new(&limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let mut storage = 0;
        let document = read_document_profile(
            bytes,
            limits,
            cancel,
            meter,
            false,
            None,
            &mut storage,
            None,
        )?;
        if &document.identity != item {
            return Err(ProbabilityDocumentError::IdentityMismatch);
        }
        let claim = bind_claim(claims, item, cancel)?;
        let Some(objective) = document.timed.as_ref() else {
            return Err(ProbabilityDocumentError::MalformedMember("objective"));
        };
        let Some(chain) = objective.chain.as_ref() else {
            return Err(ProbabilityDocumentError::MalformedMember("chain"));
        };
        let Some((bound, predicate)) = mean_time_query(claim) else {
            return Err(ProbabilityDocumentError::Unsupported);
        };
        if objective.form != TimedProbabilityForm::ExpectedElapsed
            || matches!(
                claim.scheduler(),
                filament_checked::model::probabilistic::ProbScheduler::Workload(_)
            )
            || !claim.fairness().is_empty()
            || !document.targets.is_empty()
            || !document.values.is_empty()
            || !document.ranking.is_empty()
            || document.event.is_some()
            || document.reward.is_some()
            || document.cyclic_dtmc
        {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        // A refutation states its chain and nothing else: failure rows and a
        // policy are evidence of other forms, never read here.
        if !document.failures.is_empty() || document.policy.is_some() {
            return Err(ProbabilityDocumentError::Chain(
                crate::probability_certificate::ChainRefusal::ExtraEvidence,
            ));
        }
        let timed = TimedSystem::for_subject(system, claim.subject(), &meter.ctx())
            .map_err(|refusal| timed_refusal(meter, refusal))?;
        if admission::delays_of(system, claim)? != fsl_eval::simulation::model::DelayClass::Free {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let route = admission::certificate_route(system, &timed, claim, limits, cancel)?;
        // A chain states exact delays: its scale is the plain FR-196 LCD, with no
        // region refinement.
        let scale = certificate_scale(system, &timed, claim, TimedProbabilityRoute::Digital)?;
        if objective.route != route
            || objective.unit != *timed.source().unit_node()
            || objective.scale != scale
        {
            return Err(ProbabilityDocumentError::ObjectiveMismatch);
        }
        let optimization = match bound {
            Bound::AtLeast(_) => ProbabilityObjective::Minimum,
            Bound::AtMost(_) => ProbabilityObjective::Maximum,
        };
        if document.optimization != optimization {
            return Err(ProbabilityDocumentError::OptimizationMismatch);
        }
        let binding = claim_binding(system, claim, meter.bounds(), meter.storage())
            .map_err(|_| ProbabilityDocumentError::Unsupported)?
            .map(|binding| binding.reference);
        let value = chain_replay::solve(
            system,
            &timed,
            predicate,
            binding.as_ref(),
            chain,
            limits,
            cancel,
            meter,
        )?;
        if value != chain.value {
            return Err(ProbabilityDocumentError::Chain(
                crate::probability_certificate::ChainRefusal::ValueDiffers,
            ));
        }
        let refutes = match &bound {
            Bound::AtLeast(threshold) => meter.lt(&value, threshold)?,
            Bound::AtMost(threshold) => meter.gt(&value, threshold)?,
        };
        if !refutes {
            return Err(ProbabilityDocumentError::Chain(
                crate::probability_certificate::ChainRefusal::DoesNotRefute,
            ));
        }
        Ok(value)
    })
}

/// The verdict on a document over a graph some policy reaches almost surely
/// and whose reached non-target state is quiescent: a value-free document
/// claims infinity, which is false, so it is `Malformed`; a document with
/// values is a finite claim the checker does not derive, so `Unsupported`.
fn quiescent_finite_verdict(
    initial: ProbabilityProductKey,
    document: &ProbabilityCertificateDocument,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    if document.values.is_empty() && document.ranking.is_empty() {
        return Ok(rejected(ProbabilityCertificateRule::Malformed, initial));
    }
    Err(ProbabilityDocumentError::Unsupported)
}

/// The checker's expected-elapsed graph.
struct MeanTimeGraph {
    graph: CheckerGraph,
    costs: RegionPolicyWeights,
    /// First-hit boundaries on actual observation edges, including key-preserving steps.
    goal_hits: BTreeMap<ProbabilityProductKey, Vec<Vec<bool>>>,
    /// Whether a reached non-target state is quiescent.
    quiescent: bool,
}

/// The states from which some policy reaches a target with probability one,
/// by the nested attractor over the checker's own graph: the greatest set `s`
/// whose members reach a target through choices that never leave `s`.
fn some_policy_reaches_almost_surely<'g>(
    graph: &'g CheckerGraph,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<BTreeSet<&'g ProbabilityProductKey>, ProbabilityDocumentError> {
    let mut surviving: BTreeSet<_> = graph.states.keys().collect();
    loop {
        let mut reaching: BTreeSet<_> = graph
            .states
            .iter()
            .filter(|(_, state)| state.terminal == Some(true))
            .map(|(key, _)| key)
            .collect();
        loop {
            let mut grew = false;
            for (key, state) in &graph.states {
                charge_work(meter, cancel, 1)?;
                poll(cancel)?;
                if reaching.contains(key) {
                    continue;
                }
                let progresses = state.choices.iter().any(|choice| {
                    choice.iter().all(|edge| surviving.contains(&edge.target))
                        && choice.iter().any(|edge| reaching.contains(&edge.target))
                });
                if progresses {
                    reaching.insert(key);
                    grew = true;
                }
            }
            if !grew {
                break;
            }
        }
        if reaching.len() == surviving.len() {
            return Ok(reaching);
        }
        surviving = reaching;
    }
}

/// Admit the certificate of an infinite least expected time: it holds an `>=`
/// bound and carries no value or rank, there being no finite one.
#[implements("FR-204-AC-25", "FR-921-AC-6")]
fn check_infinite_mean_time(
    initial: ProbabilityProductKey,
    bytes: &[u8],
    document: &ProbabilityCertificateDocument,
    bound: &Bound,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    if !matches!(bound, Bound::AtLeast(_)) {
        return Ok(rejected(
            ProbabilityCertificateRule::ThresholdMissed,
            initial,
        ));
    }
    if !document.values.is_empty() || !document.ranking.is_empty() {
        return Ok(rejected(ProbabilityCertificateRule::Malformed, initial));
    }
    Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(
        ProbabilityValueFreeAcceptance {
            document: bytes.into(),
            side: super::super::ProbabilityBoundSide::AtLeast,
        },
    ))
}

#[implements("FR-204-AC-23")]
#[allow(clippy::too_many_arguments)]
fn check_mean_time_values(
    graph: &CheckerGraph,
    costs: &BTreeMap<ProbabilityProductKey, Vec<Vec<Rational>>>,
    document: &ProbabilityCertificateDocument,
    objective: ProbabilityObjective,
    bound: &Bound,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<ExactProbabilityCertificateCheck, ProbabilityDocumentError> {
    let mut values = BTreeMap::new();
    for row in &document.values {
        poll(cancel)?;
        check_scalar(&row.value, limits)?;
        if is_negative(&row.value) {
            return Err(ProbabilityDocumentError::Malformed);
        }
        values.insert(row.state.clone(), meter.copy(&row.value)?);
    }
    if values.len() != graph.states.len()
        || graph.states.keys().any(|key| !values.contains_key(key))
    {
        return Ok(rejected(
            ProbabilityCertificateRule::Malformed,
            graph.initial.clone(),
        ));
    }
    if document.ranking.is_empty() {
        return Ok(malformed_ranking());
    }
    let mut ranks = BTreeMap::new();
    for (key, rank) in &document.ranking {
        poll(cancel)?;
        if !graph.states.contains_key(key) || ranks.insert(key.clone(), *rank).is_some() {
            return Ok(rejected(
                ProbabilityCertificateRule::RankMissing,
                key.clone(),
            ));
        }
    }
    if ranks.len() != graph.states.len() {
        let at = graph
            .states
            .keys()
            .find(|key| !ranks.contains_key(*key))
            .cloned()
            .unwrap_or_else(|| graph.initial.clone());
        return Ok(rejected(ProbabilityCertificateRule::RankMissing, at));
    }
    let components = super::super::nonprogressive_end_components_by_kind(
        graph,
        cancel,
        Some(costs),
        &mut super::super::GraphWork::unmetered(meter),
    )?;
    let mut component_of = BTreeMap::new();
    for (component, (_, members)) in components.iter().enumerate() {
        for key in members {
            component_of.insert(key.clone(), component);
        }
    }
    for (kind, members) in &components {
        poll(cancel)?;
        let member_set = members.iter().cloned().collect::<BTreeSet<_>>();
        let mut exits = Vec::new();
        let mut positive_internal_cost = false;
        for key in members {
            let state = graph
                .states
                .get(key)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let action_costs = costs.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
            if action_costs.len() != state.choices.len() {
                return Err(ProbabilityDocumentError::Malformed);
            }
            for (choice_index, choice) in state.choices.iter().enumerate() {
                let edge_costs = action_costs
                    .get(choice_index)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                if edge_costs.len() != choice.len() {
                    return Err(ProbabilityDocumentError::Malformed);
                }
                let mut mass = meter.integer(0)?;
                let mut internal = meter.integer(0)?;
                let mut reward = meter.integer(0)?;
                for (edge, cost) in choice.iter().zip(edge_costs) {
                    poll(cancel)?;
                    check_scalar(cost, limits)?;
                    mass = arithmetic(
                        filament_exact::RationalArithmetic::Add(&mass, &edge.probability),
                        meter,
                        cancel,
                    )?;
                    let term = if member_set.contains(&edge.target) {
                        if !cost.is_zero() {
                            positive_internal_cost = true;
                        }
                        internal = arithmetic(
                            filament_exact::RationalArithmetic::Add(&internal, &edge.probability),
                            meter,
                            cancel,
                        )?;
                        meter.integer(0)?
                    } else {
                        meter.copy(
                            values
                                .get(&edge.target)
                                .ok_or(ProbabilityDocumentError::Malformed)?,
                        )?
                    };
                    let step_value = arithmetic(
                        filament_exact::RationalArithmetic::Add(cost, &term),
                        meter,
                        cancel,
                    )?;
                    let weighted = arithmetic(
                        filament_exact::RationalArithmetic::Multiply(
                            &edge.probability,
                            &step_value,
                        ),
                        meter,
                        cancel,
                    )?;
                    reward = arithmetic(
                        filament_exact::RationalArithmetic::Add(&reward, &weighted),
                        meter,
                        cancel,
                    )?;
                }
                if mass != meter.integer(1)? {
                    return Err(ProbabilityDocumentError::Malformed);
                }
                let denominator = meter.sub(&meter.integer(1)?, &internal)?;
                if !denominator.is_zero() {
                    let value = meter.div(&reward, &denominator)?;
                    exits.push((key.clone(), choice_index, value));
                }
            }
        }
        if exits.is_empty() && positive_internal_cost {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let minimum = match objective {
            ProbabilityObjective::Minimum => true,
            ProbabilityObjective::Maximum => false,
            ProbabilityObjective::Workload
            | ProbabilityObjective::WorkloadMinimum
            | ProbabilityObjective::WorkloadMaximum => {
                return Err(ProbabilityDocumentError::Unsupported);
            }
        };
        let mut expected: Option<Rational> = None;
        for exit in &exits {
            expected = Some(match &expected {
                None => meter.copy(&exit.2)?,
                Some(held) if minimum => meter.min(held, &exit.2)?,
                Some(held) => meter.max(held, &exit.2)?,
            });
        }
        let expected = match expected {
            Some(expected) => expected,
            None => meter.integer(0)?,
        };
        for key in members {
            if values.get(key) != Some(&expected) {
                return Ok(rejected(
                    ProbabilityCertificateRule::InequalityFails,
                    key.clone(),
                ));
            }
        }
        if !mean_time_component_policy_valid(
            graph,
            &member_set,
            &exits,
            &expected,
            costs,
            &values,
            &ranks,
            cancel,
            meter,
            *kind,
        )? {
            return Ok(rejected(
                ProbabilityCertificateRule::RankBroken,
                members[0].clone(),
            ));
        }
    }
    for (key, state) in &graph.states {
        poll(cancel)?;
        if component_of.contains_key(key) {
            continue;
        }
        let value = values.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let rank = ranks.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        let action_costs = costs.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
        if state.terminal == Some(true) {
            if value != &meter.integer(0)? || *rank != 0 {
                return Ok(rejected(
                    ProbabilityCertificateRule::RankBroken,
                    key.clone(),
                ));
            }
            continue;
        }
        if *rank == 0 || state.choices.is_empty() || action_costs.len() != state.choices.len() {
            return Ok(rejected(
                ProbabilityCertificateRule::RankBroken,
                key.clone(),
            ));
        }
        let mut best: Option<Rational> = None;
        let mut progress = match objective {
            ProbabilityObjective::Maximum => true,
            ProbabilityObjective::Minimum => false,
            ProbabilityObjective::Workload
            | ProbabilityObjective::WorkloadMinimum
            | ProbabilityObjective::WorkloadMaximum => {
                return Err(ProbabilityDocumentError::Unsupported);
            }
        };
        for (choice_index, choice) in state.choices.iter().enumerate() {
            let edge_costs = action_costs
                .get(choice_index)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if edge_costs.len() != choice.len() {
                return Err(ProbabilityDocumentError::Malformed);
            }
            let mut sum = meter.integer(0)?;
            let mut mass = meter.integer(0)?;
            let mut descends = false;
            for (edge, cost) in choice.iter().zip(edge_costs) {
                poll(cancel)?;
                check_scalar(cost, limits)?;
                let successor = values
                    .get(&edge.target)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let next_cost = arithmetic(
                    filament_exact::RationalArithmetic::Add(cost, successor),
                    meter,
                    cancel,
                )?;
                let weighted = arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&edge.probability, &next_cost),
                    meter,
                    cancel,
                )?;
                sum = arithmetic(
                    filament_exact::RationalArithmetic::Add(&sum, &weighted),
                    meter,
                    cancel,
                )?;
                mass = arithmetic(
                    filament_exact::RationalArithmetic::Add(&mass, &edge.probability),
                    meter,
                    cancel,
                )?;
                if is_positive(&edge.probability)
                    && ranks
                        .get(&edge.target)
                        .is_some_and(|target_rank| target_rank < rank)
                {
                    descends = true;
                }
            }
            if mass != meter.integer(1)? {
                return Err(ProbabilityDocumentError::Malformed);
            }
            best = Some(match best {
                None => meter.copy(&sum)?,
                Some(previous) => match objective {
                    ProbabilityObjective::Minimum => meter.min(&previous, &sum)?,
                    ProbabilityObjective::Maximum => meter.max(&previous, &sum)?,
                    ProbabilityObjective::Workload
                    | ProbabilityObjective::WorkloadMinimum
                    | ProbabilityObjective::WorkloadMaximum => {
                        return Err(ProbabilityDocumentError::Unsupported);
                    }
                },
            });
            match objective {
                ProbabilityObjective::Maximum => progress &= descends,
                ProbabilityObjective::Minimum if sum == *value => progress |= descends,
                ProbabilityObjective::Minimum => {}
                ProbabilityObjective::Workload
                | ProbabilityObjective::WorkloadMinimum
                | ProbabilityObjective::WorkloadMaximum => {
                    return Err(ProbabilityDocumentError::Unsupported);
                }
            }
        }
        if best.as_ref() != Some(value) {
            return Ok(rejected(
                ProbabilityCertificateRule::InequalityFails,
                key.clone(),
            ));
        }
        if !progress {
            return Ok(rejected(
                ProbabilityCertificateRule::RankBroken,
                key.clone(),
            ));
        }
    }
    let initial = values
        .get(&graph.initial)
        .ok_or(ProbabilityDocumentError::Malformed)?;
    check_scalar(
        match bound {
            Bound::AtLeast(value) | Bound::AtMost(value) => value,
        },
        limits,
    )?;
    let meets = match bound {
        Bound::AtLeast(threshold) => meter.ge(initial, threshold)?,
        Bound::AtMost(threshold) => meter.le(initial, threshold)?,
    };
    if !meets {
        return Ok(rejected(
            ProbabilityCertificateRule::ThresholdMissed,
            graph.initial.clone(),
        ));
    }
    Ok(ExactProbabilityCertificateCheck::Accepted(Box::new(
        ExactProbabilityAcceptance {
            initial_values: None,
            bound: None,
            policy: Vec::new(),
            value: meter.copy(initial)?,
            side: match bound {
                Bound::AtLeast(_) => ProbabilityBoundSide::AtLeast,
                Bound::AtMost(_) => ProbabilityBoundSide::AtMost,
            },
            certificate: ExactProbabilityCertificate {
                values: super::refutation::copy_values(&document.values, meter)?,
            },
            document: None,
        },
    )))
}

#[cfg(test)]
mod missing_ranking_tests {
    use super::*;
    use crate::probability_certificate::document::tests::{document, fixture_key, limits};
    use ix_trace_rs::trace;

    #[trace("TC-639", "FR-204-AC-23")]
    #[test]
    fn missing_ranking_is_malformed_at_certificate_member() {
        let initial = fixture_key(0);
        let graph = CheckerGraph {
            initial: initial.clone(),
            initial_states: vec![initial.clone()],
            actions_by_state: None,
            states: BTreeMap::from([(
                initial.clone(),
                CheckerState {
                    terminal: None,
                    choices: vec![vec![ProbabilityEdge {
                        target: initial.clone(),
                        probability: rational(1),
                    }]],
                },
            )]),
            scheduler_actions: Default::default(),
        };
        let mut certificate = document();
        certificate.values = vec![ExactProbabilityValue {
            state: initial,
            value: rational(5),
        }];
        certificate.ranking.clear();
        let limits = limits();
        let cancel = Cancel::new();
        let own_bounds = ProbabilityBounds::new(&limits, &cancel);
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;

        let ExactProbabilityCertificateCheck::Rejected(rejection) = check_mean_time_values(
            &graph,
            &BTreeMap::new(),
            &certificate,
            ProbabilityObjective::Maximum,
            &Bound::AtMost(rational(3)),
            limits,
            &cancel,
            meter,
        )
        .expect("the certificate is classified") else {
            panic!("an omitted ranking member is malformed");
        };
        assert_eq!(rejection.rule, ProbabilityCertificateRule::Malformed);
        assert_eq!(rejection.at, ProbabilityCertificateLocus::Member("ranking"));
    }
}

/// Check a checker-derived shortest-path policy from a component member to
/// an objective-best exit. This independently validates the macro state's
/// exit closure instead of trusting member values alone.
#[allow(
    clippy::too_many_arguments,
    reason = "timed certificate checks bind the subject and claim with independent scale, accounting, storage, and cancellation limits"
)]
fn mean_time_component_policy_valid(
    graph: &CheckerGraph,
    members: &BTreeSet<ProbabilityProductKey>,
    exits: &[(ProbabilityProductKey, usize, Rational)],
    expected: &Rational,
    costs: &BTreeMap<ProbabilityProductKey, Vec<Vec<Rational>>>,
    values: &BTreeMap<ProbabilityProductKey, Rational>,
    ranks: &BTreeMap<ProbabilityProductKey, u64>,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    kind: super::super::ComponentKind,
) -> Result<bool, ProbabilityDocumentError> {
    let keys = graph.states.keys().cloned().collect::<Vec<_>>();
    let indices = keys
        .iter()
        .enumerate()
        .map(|(index, key)| (key.clone(), index))
        .collect::<BTreeMap<_, _>>();
    let candidate = members
        .iter()
        .map(|key| {
            indices
                .get(key)
                .copied()
                .ok_or(ProbabilityDocumentError::Malformed)
        })
        .collect::<Result<BTreeSet<_>, _>>()?;
    let zero = meter.integer(0)?;
    for (owner, owner_choice, exit_value) in exits {
        poll(cancel)?;
        if exit_value != expected {
            continue;
        }
        let mut distance = members
            .iter()
            .map(|key| (key.clone(), None))
            .collect::<BTreeMap<_, Option<usize>>>();
        *distance
            .get_mut(owner)
            .ok_or(ProbabilityDocumentError::Malformed)? = Some(0);
        loop {
            let mut changed = false;
            for key in members {
                poll(cancel)?;
                if distance.get(key).copied().flatten().is_some() {
                    continue;
                }
                let state = graph
                    .states
                    .get(key)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let action_costs = costs.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
                let mut nearest: Option<usize> = None;
                for (choice_index, choice) in state.choices.iter().enumerate() {
                    let edge_costs = action_costs
                        .get(choice_index)
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    if !super::super::internal_nonprogressive_choice(
                        key,
                        choice,
                        Some(edge_costs),
                        super::super::ComponentView {
                            candidate: &candidate,
                            indices: &indices,
                        },
                        &zero,
                        kind,
                        &super::super::GraphWork::unmetered(meter),
                    )? {
                        continue;
                    }
                    for edge in choice {
                        if meter.le(&edge.probability, &zero)? {
                            continue;
                        }
                        if let Some(next) = distance.get(&edge.target).copied().flatten() {
                            let candidate_distance = next + 1;
                            nearest = Some(nearest.map_or(candidate_distance, |current| {
                                current.min(candidate_distance)
                            }));
                        }
                    }
                }
                if let Some(nearest) = nearest {
                    *distance
                        .get_mut(key)
                        .ok_or(ProbabilityDocumentError::Malformed)? = Some(nearest);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        if members
            .iter()
            .any(|key| distance.get(key).copied().flatten().is_none())
        {
            continue;
        }
        let mut valid = true;
        for key in members {
            poll(cancel)?;
            let state = graph
                .states
                .get(key)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let action_costs = costs.get(key).ok_or(ProbabilityDocumentError::Malformed)?;
            let selected = if key == owner {
                *owner_choice
            } else {
                let current = distance.get(key).copied().flatten().unwrap_or(0);
                let mut selected = None;
                for (choice_index, choice) in state.choices.iter().enumerate() {
                    let edge_costs = action_costs
                        .get(choice_index)
                        .ok_or(ProbabilityDocumentError::Malformed)?;
                    if !super::super::internal_nonprogressive_choice(
                        key,
                        choice,
                        Some(edge_costs),
                        super::super::ComponentView {
                            candidate: &candidate,
                            indices: &indices,
                        },
                        &zero,
                        kind,
                        &super::super::GraphWork::unmetered(meter),
                    )? {
                        continue;
                    }
                    let mut closer = false;
                    for edge in choice {
                        if meter.gt(&edge.probability, &zero)?
                            && distance
                                .get(&edge.target)
                                .copied()
                                .flatten()
                                .is_some_and(|next| next < current)
                        {
                            closer = true;
                            break;
                        }
                    }
                    if closer {
                        selected = Some(choice_index);
                        break;
                    }
                }
                let Some(choice_index) = selected else {
                    valid = false;
                    break;
                };
                choice_index
            };
            let Some(choice) = state.choices.get(selected) else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            let Some(edge_costs) = action_costs.get(selected) else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            let mut sum = meter.copy(&zero)?;
            let mut descends = false;
            for (edge, cost) in choice.iter().zip(edge_costs) {
                poll(cancel)?;
                let successor = values
                    .get(&edge.target)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let next_value = arithmetic(
                    filament_exact::RationalArithmetic::Add(cost, successor),
                    meter,
                    cancel,
                )?;
                let weighted = arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&edge.probability, &next_value),
                    meter,
                    cancel,
                )?;
                sum = arithmetic(
                    filament_exact::RationalArithmetic::Add(&sum, &weighted),
                    meter,
                    cancel,
                )?;
                descends |= meter.gt(&edge.probability, &zero)?
                    && ranks
                        .get(&edge.target)
                        .zip(ranks.get(key))
                        .is_some_and(|(next, current)| next < current);
            }
            if sum != *expected || !descends {
                valid = false;
                break;
            }
        }
        if valid {
            return Ok(true);
        }
    }
    Ok(false)
}

fn mean_time_query(
    claim: &CheckedProbabilisticClaim,
) -> Option<(
    &Bound,
    &filament_checked::model::probabilistic::CheckedPredicate,
)> {
    let filament_checked::model::probabilistic::ProbForm::MeanTime { bound, until } = &claim.form()
    else {
        return None;
    };
    Some((bound, until))
}

/// Exact weights of each region-product state's policy choices.
type RegionPolicyWeights = BTreeMap<ProbabilityProductKey, Vec<Vec<Rational>>>;

#[derive(Clone)]
struct MeanRegionState {
    timed: TimedState,
    target: bool,
    tail: DigitalTail,
    /// The corner named by the product key, in full-scale tick units.
    corner: Vec<u64>,
}

#[allow(clippy::too_many_arguments)]
#[implements(
    "FR-1042-AC-11",
    "FR-201-AC-81",
    "FR-201-AC-82",
    "FR-201-AC-88",
    "FR-922-AC-16"
)]
fn enumerate_region_mean_time(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    binding: Option<&filament_exact::ObjectReference>,
    predicate: &filament_checked::model::probabilistic::CheckedPredicate,
    scale: u64,
    route: TimedProbabilityRoute,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    expand: Option<&BTreeSet<ProbabilityProductKey>>,
    absorb_targets: bool,
) -> Result<MeanTimeGraph, ProbabilityDocumentError> {
    // The existing complete non-clock checker needs no observation-edge
    // representation; keep its graph and storage accounting unchanged.
    let track_goals = expand.is_some() || !absorb_targets;
    let limits = if expand.is_some() {
        ProbabilityDocumentLimits {
            states: usize::MAX,
            ..limits
        }
    } else {
        limits
    };
    let (base_scale, subdivisions) = match route {
        TimedProbabilityRoute::Region => region_scale_parts(timed, claim, scale)?,
        TimedProbabilityRoute::Digital => (scale, 1),
    };
    let mut caps = place_caps(timed, scale)?;
    for part in predicate.clock_parts().into_iter().flatten() {
        for constraint in part.clocks() {
            let bound = time_units(constraint.bound(), scale)
                .ok_or(ProbabilityDocumentError::Unsupported)?;
            for (place, cap) in timed.places().iter().zip(&mut caps) {
                if place.clock() == constraint.clock() {
                    *cap = (*cap).max(
                        bound
                            .checked_add(1)
                            .ok_or(ProbabilityDocumentError::Unsupported)?,
                    );
                }
            }
        }
    }
    let mut initial = timed
        .initial(&meter.ctx())
        .map_err(|stop| expansion_stop(meter, stop))?;
    if initial.len() != 1 {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let initial = initial.pop().ok_or(ProbabilityDocumentError::Unsupported)?;
    let first_clocks = quantized_clocks(&initial, &caps, scale, meter)?;
    let first = MeanRegionState {
        target: mean_target(timed, predicate, binding, &initial, meter)?,
        tail: DigitalTail::Running,
        timed: TimedState::new(
            initial.discrete().clone(),
            ClockValuation::new(
                copies(meter, &first_clocks)?,
                meter.bounds(),
                meter.storage(),
            )
            .map_err(|stop| meter.stop_error(stop))?,
        ),
        corner: first_clocks
            .iter()
            .map(|value| time_units(value, scale).ok_or(ProbabilityDocumentError::Unsupported))
            .collect::<Result<_, _>>()?,
    };
    let first_key = mean_region_key(
        system,
        timed,
        binding,
        &first,
        &caps,
        base_scale,
        subdivisions,
        scale,
        route,
        meter,
    )?;
    reserve_storage(
        storage,
        first_key
            .as_bytes()
            .len()
            .saturating_add(std::mem::size_of::<(ProbabilityProductKey, MeanRegionState)>()),
        limits,
    )?;
    let mut pending = VecDeque::from([first_key.clone()]);
    let mut reached = BTreeMap::from([(first_key.clone(), first)]);
    let mut states = BTreeMap::new();
    let mut costs = BTreeMap::new();
    let mut goal_hits = BTreeMap::new();
    let mut scheduler_actions = BTreeMap::new();
    let mut edges = 0_u64;
    let mut quiescent = false;
    let given =
        admission::delays_of(system, claim)? == fsl_eval::simulation::model::DelayClass::Given;
    while let Some(key) = pending.pop_front() {
        charge_work(meter, cancel, 1)?;
        poll(cancel)?;
        let current = reached
            .get(&key)
            .cloned()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        if expand.is_some_and(|named| !named.contains(&key)) {
            if track_goals {
                insert_mean_goal_hits(&mut goal_hits, &key, Vec::new(), limits, storage)?;
            }
            insert_checker_state(
                key.clone(),
                CheckerState {
                    terminal: current.target.then_some(true),
                    choices: Vec::new(),
                },
                &mut states,
                storage,
                limits,
            )?;
            costs.insert(key, Vec::new());
            continue;
        }
        if current.target && absorb_targets {
            if track_goals {
                insert_mean_goal_hits(&mut goal_hits, &key, Vec::new(), limits, storage)?;
            }
            costs.insert(key.clone(), Vec::new());
            insert_checker_state(
                key,
                CheckerState {
                    terminal: Some(true),
                    choices: Vec::new(),
                },
                &mut states,
                storage,
                limits,
            )?;
            continue;
        }
        // Quiescent means no time invariant and not urgent; steps still fire
        // there (FR-231). The state keeps its delay and steps, derived below
        // by this pass; the flag only bars a finite value the checker has not
        // derived for a state that may idle without end.
        if timed
            .is_quiescent(current.timed.discrete(), &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?
        {
            quiescent = true;
        }
        let mut choices = Vec::new();
        let mut choice_costs = Vec::new();
        let mut choice_goals = Vec::new();
        let mut aliases = Vec::new();
        let delay_moves = if given {
            Vec::new()
        } else {
            next_mean_region_delay(
                system,
                timed,
                predicate,
                binding,
                &current,
                &caps,
                base_scale,
                subdivisions,
                scale,
                route,
                cancel,
                meter,
            )?
        };
        for (delayed_key, delayed, delay_cost) in delay_moves {
            aliases.push(vec![match (current.tail, delayed.tail) {
                (DigitalTail::Running, DigitalTail::Running) => crate::ProductAction::UnitDelay,
                (DigitalTail::Running, _) => crate::ProductAction::EnterIdleDelay,
                _ => crate::ProductAction::IdleDelay,
            }]);
            admit_mean_region_state(
                delayed_key.clone(),
                delayed,
                &mut reached,
                &mut pending,
                limits,
                storage,
            )?;
            choices.push(vec![ProbabilityEdge {
                target: delayed_key,
                probability: meter.integer(1)?,
            }]);
            choice_costs.push(vec![delay_cost]);
            if track_goals {
                reserve_storage(
                    storage,
                    std::mem::size_of::<Vec<bool>>() + std::mem::size_of::<bool>(),
                    limits,
                )?;
                choice_goals.push(vec![false]);
            }
            edges = edges.saturating_add(1);
            charge_work(meter, cancel, 1)?;
        }
        if route == TimedProbabilityRoute::Digital && current.tail == DigitalTail::IdleDelayed {
            let observed = MeanRegionState {
                tail: DigitalTail::IdleReady,
                target: mean_target(timed, predicate, binding, &current.timed, meter)?,
                ..current.clone()
            };
            let observed_key = mean_region_key(
                system,
                timed,
                binding,
                &observed,
                &caps,
                base_scale,
                subdivisions,
                scale,
                route,
                meter,
            )?;
            let goal = observed.target;
            admit_mean_region_state(
                observed_key.clone(),
                observed,
                &mut reached,
                &mut pending,
                limits,
                storage,
            )?;
            choices.push(vec![ProbabilityEdge {
                target: observed_key,
                probability: meter.integer(1)?,
            }]);
            aliases.push(vec![crate::ProductAction::IdleObserve]);
            choice_costs.push(vec![meter.integer(0)?]);
            if track_goals {
                reserve_storage(
                    storage,
                    std::mem::size_of::<Vec<bool>>() + std::mem::size_of::<bool>(),
                    limits,
                )?;
                choice_goals.push(vec![goal]);
            }
            edges = edges.saturating_add(1);
            charge_work(meter, cancel, 1)?;
        }
        let clocked_steps = timed
            .steps(&current.timed, &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?;
        let actions = system
            .actions(current.timed.discrete(), &mut meter.ctx_mut())
            .map_err(|stop| expansion_stop(meter, stop))?
            .map_err(|_| ProbabilityDocumentError::Unsupported)?;
        admit_workload(system, claim, &actions)?;
        for action in actions
            .into_iter()
            .filter(|_| current.tail == DigitalTail::Running && !given)
        {
            charge_work(meter, cancel, 1)?;
            let schedule = crate::Schedule::of(system, &action.identity)
                .map_err(|_| ProbabilityDocumentError::Unsupported)?;
            let mut choice: Vec<ProbabilityEdge> = Vec::new();
            if track_goals {
                reserve_storage(storage, std::mem::size_of::<Vec<bool>>(), limits)?;
            }
            let mut goals = Vec::new();
            let mut enabled = true;
            for draw in action.draws {
                if draw.successors.len() != 1 {
                    return Err(ProbabilityDocumentError::Unsupported);
                }
                let (transition, discrete_post) = &draw.successors[0];
                let Some((step, timed_post)) =
                    matching_step(system, &clocked_steps, transition, discrete_post, meter)?
                else {
                    enabled = false;
                    break;
                };
                let post = TimedState::new(
                    timed_post.discrete().clone(),
                    ClockValuation::new(
                        quantized_clocks(timed_post, &caps, scale, meter)?,
                        meter.bounds(),
                        meter.storage(),
                    )
                    .map_err(|stop| meter.stop_error(stop))?,
                );
                let corner =
                    mean_region_corner_after_step(&current, step, timed_post, &caps, scale, meter)?;
                let target = MeanRegionState {
                    target: mean_target(timed, predicate, binding, &post, meter)?,
                    tail: DigitalTail::Running,
                    timed: post,
                    corner,
                };
                let target_key = mean_region_key(
                    system,
                    timed,
                    binding,
                    &target,
                    &caps,
                    base_scale,
                    subdivisions,
                    scale,
                    route,
                    meter,
                )?;
                let goal = target.target;
                admit_mean_region_state(
                    target_key.clone(),
                    target,
                    &mut reached,
                    &mut pending,
                    limits,
                    storage,
                )?;
                if let Some(index) = choice.iter().enumerate().position(|(index, edge)| {
                    edge.target == target_key && (!track_goals || goals.get(index) == Some(&goal))
                }) {
                    choice[index].probability =
                        meter.add(&choice[index].probability, &draw.probability)?;
                } else {
                    if track_goals {
                        reserve_storage(storage, std::mem::size_of::<bool>(), limits)?;
                        goals.push(goal);
                    }
                    choice.push(ProbabilityEdge {
                        target: target_key,
                        probability: meter.copy(&draw.probability)?,
                    });
                }
                edges = edges.saturating_add(1);
                charge_work(meter, cancel, 1)?;
            }
            if enabled && !choice.is_empty() {
                aliases.push(vec![crate::ProductAction::Identity(schedule)]);
                choice_costs.push(zeros(meter, choice.len())?);
                if track_goals {
                    choice_goals.push(goals);
                }
                choices.push(choice);
            }
        }
        if given {
            let race = mean_given_choice(
                &mut GivenMeanContext {
                    system,
                    timed,
                    claim,
                    predicate,
                    binding,
                    caps: &caps,
                    base_scale,
                    subdivisions,
                    scale,
                    route,
                    limits,
                    cancel,
                    track_goals,
                    meter,
                    storage: &mut *storage,
                    reached: &mut reached,
                    pending: &mut pending,
                },
                &current,
            )?;
            if let Some(race) = race {
                edges = edges.saturating_add(u64::try_from(race.edges.len()).unwrap_or(u64::MAX));
                aliases.push(vec![crate::ProductAction::Identity(race.identity)]);
                choice_costs.push(race.costs);
                if track_goals {
                    choice_goals.push(race.goals);
                }
                choices.push(race.edges);
            }
        }
        if edges > u64::try_from(limits.edges).unwrap_or(u64::MAX) {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::Edges,
                bound: u64::try_from(limits.edges).unwrap_or(u64::MAX),
                actual: edges,
            });
        }
        insert_checker_state(
            key.clone(),
            CheckerState {
                terminal: if current.target {
                    Some(true)
                } else {
                    choices.is_empty().then_some(false)
                },
                choices,
            },
            &mut states,
            storage,
            limits,
        )?;
        reserve_storage(
            storage,
            key.as_bytes().len().saturating_add(std::mem::size_of::<(
                ProbabilityProductKey,
                Vec<Vec<crate::ProductAction>>,
            )>()),
            limits,
        )?;
        for actions in &aliases {
            reserve_storage(
                storage,
                std::mem::size_of::<Vec<crate::ProductAction>>(),
                limits,
            )?;
            for action in actions {
                charge_work(meter, cancel, 1)?;
                let bytes = action
                    .to_bytes()
                    .map_err(|_| ProbabilityDocumentError::Malformed)?;
                reserve_storage(
                    storage,
                    std::mem::size_of::<crate::ProductAction>().saturating_add(bytes.len()),
                    limits,
                )?;
            }
        }
        scheduler_actions.insert(key.clone(), aliases);
        if track_goals {
            insert_mean_goal_hits(&mut goal_hits, &key, choice_goals, limits, storage)?;
        }
        costs.insert(key, choice_costs);
    }
    Ok(MeanTimeGraph {
        graph: CheckerGraph {
            initial_states: vec![first_key.clone()],
            initial: first_key,
            states,
            scheduler_actions,
            actions_by_state: None,
        },
        costs,
        goal_hits,
        quiescent,
    })
}

#[implements("FR-201-AC-88")]
fn insert_mean_goal_hits(
    hits: &mut BTreeMap<ProbabilityProductKey, Vec<Vec<bool>>>,
    key: &ProbabilityProductKey,
    choices: Vec<Vec<bool>>,
    limits: ProbabilityDocumentLimits,
    storage: &mut u64,
) -> Result<(), ProbabilityDocumentError> {
    reserve_storage(
        storage,
        key.as_bytes()
            .len()
            .saturating_add(std::mem::size_of::<(ProbabilityProductKey, Vec<Vec<bool>>)>()),
        limits,
    )?;
    hits.insert(key.clone(), choices);
    Ok(())
}

#[implements("FR-1042-AC-11", "FR-201-AC-81")]
fn mean_target(
    timed: &TimedSystem<'_, '_>,
    predicate: &filament_checked::model::probabilistic::CheckedPredicate,
    binding: Option<&filament_exact::ObjectReference>,
    state: &TimedState,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    meter.poll()?;
    let readings = timed
        .claim_readings(state, &[(predicate, binding)], &mut meter.ctx_mut())
        .map_err(|stop| expansion_stop(meter, stop))?;
    match readings.as_slice() {
        [reading] => match reading
            .at(state.clocks(), &meter.ctx())
            .map_err(|stop| meter.stop_error(stop))?
        {
            fsl_eval::simulation::model::PredicateReading::True => Ok(true),
            fsl_eval::simulation::model::PredicateReading::False => Ok(false),
            _ => Err(ProbabilityDocumentError::Unsupported),
        },
        _ => Err(ProbabilityDocumentError::Unsupported),
    }
}

/// One clock of a mean-time state on the interim grid.
struct MeanClock {
    identity: JsonValue,
    value: u64,
    cap: u64,
}

#[allow(
    clippy::too_many_arguments,
    reason = "timed certificate checks bind the subject and claim with independent scale, accounting, storage, and cancellation limits"
)]
#[implements("FR-922-AC-5")]
#[implements("FR-1042-AC-11", "FR-201-AC-81")]
fn mean_region_key(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    binding: Option<&filament_exact::ObjectReference>,
    state: &MeanRegionState,
    caps: &[u64],
    base_scale: u64,
    subdivisions: u64,
    scale: u64,
    route: TimedProbabilityRoute,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let discrete_bytes = discrete_key(system, state.timed.discrete(), meter)?;
    let discrete: JsonValue =
        serde_json::from_slice(&discrete_bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
    let binding: Option<JsonValue> = binding
        .map(|reference| {
            let text = fsl_eval::simulation::model::reference_canonical_text(reference)
                .map_err(|_| ProbabilityDocumentError::Unsupported)?;
            serde_json::from_str(&text).map_err(|_| ProbabilityDocumentError::Malformed)
        })
        .transpose()?;
    let unit = json!([
        "declared",
        fsl_foundation::node_wire::node_key_to_json(
            timed.source().unit_node(),
            meter.bounds(),
            meter.storage()
        )
        .map_err(|stop| meter.stop_error(stop))?
    ]);
    let mut clocks = Vec::with_capacity(timed.places().len());
    for ((place, value), cap) in timed
        .places()
        .iter()
        .zip(state.timed.clocks().values())
        .zip(caps)
    {
        let field = timed
            .model()
            .clock(place.clock())
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        let owner = field.owner();
        let owner = owner.original();
        let declaring = fsl_semantics::model::key::model_node_key(
            owner.package(),
            "model",
            "object_type",
            owner.node(),
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|stop| meter.stop_error(stop))?;
        let declaring = fsl_foundation::node_wire::node_key_to_json(
            &declaring,
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|stop| meter.stop_error(stop))?;
        let receiver = fsl_eval::simulation::model::reference_canonical_text(place.object())
            .map_err(|_| ProbabilityDocumentError::Unsupported)?;
        let receiver: JsonValue =
            serde_json::from_str(&receiver).map_err(|_| ProbabilityDocumentError::Malformed)?;
        clocks.push(MeanClock {
            identity: json!([declaring, field.name(), receiver]),
            value: time_units(value, scale).ok_or(ProbabilityDocumentError::Unsupported)?,
            cap: *cap,
        });
    }
    if route == TimedProbabilityRoute::Digital {
        return crate::digital_probability_product_key(crate::DigitalProductKeyInput {
            binding,
            discrete,
            unit,
            scale: base_scale,
            clocks: clocks
                .into_iter()
                .map(|clock| DigitalClockKey {
                    identity: clock.identity,
                    value: clock.value,
                    cap: clock.cap,
                })
                .collect(),
            deadline: None,
            elapsed: None,
            window: None,
            tail: state.tail,
            monitor: None,
            accumulator: None,
            pending: None,
        })
        .map_err(ProbabilityDocumentError::Graph);
    }
    let values: Vec<u64> = clocks.iter().map(|clock| clock.value).collect();
    let places = mean_region_places(&values, caps, subdivisions)?;
    crate::RegionKey {
        binding,
        discrete,
        unit,
        scale: base_scale,
        clocks: clocks
            .into_iter()
            .zip(places)
            .map(|(clock, place)| crate::RegionClock {
                identity: clock.identity,
                cap: clock.cap.div_ceil(subdivisions),
                place,
            })
            .collect(),
        claim_clocks: Vec::new(),
        tail: crate::DigitalTail::Running,
        monitor: None,
        accumulator: None,
        pending: None,
        corner: Some(crate::Corner {
            coordinates: state.corner.clone(),
            ticks_per_unit: subdivisions,
        }),
    }
    .encode()
    .map_err(ProbabilityDocumentError::Graph)
}

#[implements("FR-922-AC-5")]
fn mean_region_places(
    values: &[u64],
    caps: &[u64],
    subdivisions: u64,
) -> Result<Vec<crate::ClockPlace>, ProbabilityDocumentError> {
    if values.len() != caps.len() || subdivisions == 0 {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let fractions: BTreeSet<u64> = values
        .iter()
        .zip(caps)
        .filter(|(value, cap)| *value < *cap)
        .map(|(value, _)| *value % subdivisions)
        .filter(|fraction| *fraction > 0)
        .collect();
    values
        .iter()
        .zip(caps)
        .map(|(value, cap)| {
            if value >= cap {
                Ok(crate::ClockPlace::Saturated)
            } else if value % subdivisions == 0 {
                Ok(crate::ClockPlace::Integer(value / subdivisions))
            } else {
                Ok(crate::ClockPlace::Open {
                    integer: value / subdivisions,
                    class: u32::try_from(fractions.range(..=value % subdivisions).count())
                        .map_err(|_| ProbabilityDocumentError::Unsupported)?,
                })
            }
        })
        .collect()
}

#[implements("FR-922-AC-5")]
fn mean_region_corner_after_step(
    current: &MeanRegionState,
    step: &fsl_eval::simulation::model::GuardedStep,
    post: &TimedState,
    caps: &[u64],
    scale: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<u64>, ProbabilityDocumentError> {
    let after = quantized_clocks(post, caps, scale, meter)?;
    if current.corner.len() != caps.len() || after.len() != caps.len() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let reset_values = step
        .resets()
        .iter()
        .map(|(place, _)| {
            after
                .get(*place)
                .and_then(|value| time_units(value, scale))
                .map(|value| (*place, value))
                .ok_or(ProbabilityDocumentError::Unsupported)
        })
        .collect::<Result<Vec<_>, _>>()?;
    mean_region_corner_after_effects(
        &current.corner,
        &after
            .iter()
            .map(|value| time_units(value, scale).ok_or(ProbabilityDocumentError::Unsupported))
            .collect::<Result<Vec<_>, _>>()?,
        &reset_values,
        step.carries(),
    )
}

#[implements("FR-922-AC-5")]
fn mean_region_corner_after_effects(
    source: &[u64],
    after: &[u64],
    resets: &[(usize, u64)],
    carries: &[(usize, usize)],
) -> Result<Vec<u64>, ProbabilityDocumentError> {
    if source.len() != after.len() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let mut reached = source.to_vec();
    for (to, from) in carries {
        let value = source
            .get(*from)
            .copied()
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        *reached
            .get_mut(*to)
            .ok_or(ProbabilityDocumentError::Unsupported)? = value;
    }
    for (place, value) in resets {
        *reached
            .get_mut(*place)
            .ok_or(ProbabilityDocumentError::Unsupported)? = *value;
    }
    Ok(reached)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-922-AC-5")]
#[implements("FR-1042-AC-11", "FR-201-AC-81", "FR-201-AC-82")]
fn next_mean_region_delay(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    _predicate: &filament_checked::model::probabilistic::CheckedPredicate,
    binding: Option<&filament_exact::ObjectReference>,
    current: &MeanRegionState,
    caps: &[u64],
    base_scale: u64,
    subdivisions: u64,
    scale: u64,
    route: TimedProbabilityRoute,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<(ProbabilityProductKey, MeanRegionState, Rational)>, ProbabilityDocumentError> {
    if route == TimedProbabilityRoute::Region {
        return next_mean_region_corner_delays(
            system,
            timed,
            binding,
            current,
            caps,
            base_scale,
            subdivisions,
            scale,
            cancel,
            meter,
        );
    }
    let current_key = mean_region_key(
        system,
        timed,
        binding,
        current,
        caps,
        base_scale,
        subdivisions,
        scale,
        route,
        meter,
    )?;
    let delta = rational_units(1, scale, meter)?;
    let max_steps = if route == TimedProbabilityRoute::Digital {
        1
    } else {
        caps.iter()
            .copied()
            .max()
            .unwrap_or(0)
            .saturating_add(subdivisions.saturating_mul(2))
            .saturating_add(1)
    };
    let mut state = current.timed.clone();
    for elapsed in 1..=max_steps {
        poll(cancel)?;
        let Some(delayed) = timed
            .delay(&state, &delta, &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?
        else {
            return Ok(Vec::new());
        };
        let quantized = quantized_clocks(&delayed, caps, scale, meter)?;
        let reached = MeanRegionState {
            target: current.target,
            tail: match current.tail {
                DigitalTail::IdleReady => DigitalTail::IdleDelayed,
                other => other,
            },
            timed: TimedState::new(
                delayed.discrete().clone(),
                ClockValuation::new(copies(meter, &quantized)?, meter.bounds(), meter.storage())
                    .map_err(|stop| meter.stop_error(stop))?,
            ),
            corner: quantized
                .iter()
                .map(|value| time_units(value, scale).ok_or(ProbabilityDocumentError::Unsupported))
                .collect::<Result<_, _>>()?,
        };
        let key = mean_region_key(
            system,
            timed,
            binding,
            &reached,
            caps,
            base_scale,
            subdivisions,
            scale,
            route,
            meter,
        )?;
        if elapsed == max_steps {
            let cost = rational_units(elapsed, scale, meter)?;
            let mut result = Vec::new();
            if key != current_key || current.tail != DigitalTail::Running {
                result.push((key, reached.clone(), meter.copy(&cost)?));
            }
            if current.tail == DigitalTail::Running
                && timed
                    .is_quiescent(current.timed.discrete(), &mut meter.ctx_mut())
                    .map_err(|stop| timed_stop_error(meter, stop))?
            {
                let entered = MeanRegionState {
                    tail: DigitalTail::IdleDelayed,
                    ..reached
                };
                let entered_key = mean_region_key(
                    system,
                    timed,
                    binding,
                    &entered,
                    caps,
                    base_scale,
                    subdivisions,
                    scale,
                    route,
                    meter,
                )?;
                result.push((entered_key, entered, cost));
            }
            return Ok(result);
        }
        state = delayed;
    }
    Err(ProbabilityDocumentError::Unsupported)
}

/// The one choice a Given race offers at a mean-time state: its edges, each
/// edge's elapsed cost and goal flag, and the scheduled identity that fires.
struct GivenMeanChoice {
    edges: Vec<ProbabilityEdge>,
    costs: Vec<Rational>,
    goals: Vec<bool>,
    identity: crate::Schedule,
}

/// What `mean_given_choice` reads and writes besides the state it races at:
/// the claim's subject, the enumeration's tables and its work and storage
/// accounts.
struct GivenMeanContext<'a, 'b, 'c> {
    system: &'a ModelSystem<'b>,
    timed: &'a TimedSystem<'b, 'b>,
    claim: &'a CheckedProbabilisticClaim,
    predicate: &'a filament_checked::model::probabilistic::CheckedPredicate,
    binding: Option<&'a filament_exact::ObjectReference>,
    caps: &'a [u64],
    base_scale: u64,
    subdivisions: u64,
    scale: u64,
    route: TimedProbabilityRoute,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    track_goals: bool,
    meter: &'a ProbabilityCheck<'c>,
    storage: &'a mut u64,
    reached: &'a mut BTreeMap<ProbabilityProductKey, MeanRegionState>,
    pending: &'a mut VecDeque<ProbabilityProductKey>,
}

/// FR-922-AC-16: the mean-time state's Given race, rebuilt from the declared
/// law. The checker represents the one case with a single racer: the discrete
/// state enables exactly one operation and that operation has a `discrete`
/// law. Each support point is a delay; a point whose delayed state breaks a
/// time invariant, or leaves the operation without its draws enabled, is
/// conditioned away; the remaining masses renormalize and the operation fires
/// at the drawn delay. Several racers, a law-free racer, a quiescent state, or
/// a state where no atom fires (the continuation after a unit delay is not
/// rebuilt here) is `Unsupported`, never a guess. Work and storage are charged
/// as the race grows.
#[implements("FR-922-AC-16")]
fn mean_given_choice(
    context: &mut GivenMeanContext<'_, '_, '_>,
    current: &MeanRegionState,
) -> Result<Option<GivenMeanChoice>, ProbabilityDocumentError> {
    let GivenMeanContext {
        system,
        timed,
        claim,
        predicate,
        binding,
        caps,
        base_scale,
        subdivisions,
        scale,
        route,
        limits,
        cancel,
        track_goals,
        meter,
        ..
    } = *context;
    if current.tail != DigitalTail::Running
        || matches!(
            claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        )
        || timed
            .is_quiescent(current.timed.discrete(), &mut context.meter.ctx_mut())
            .map_err(|stop| timed_stop_error(context.meter, stop))?
    {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let actions = system
        .actions(current.timed.discrete(), &mut meter.ctx_mut())
        .map_err(|stop| expansion_stop(meter, stop))?
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    let action = match actions.as_slice() {
        [] => return Ok(None),
        [action] => action,
        _ => return Err(ProbabilityDocumentError::Unsupported),
    };
    let support = discrete_delay(system, &action.identity.operation)
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    let mut outcomes = Vec::new();
    for (delay, probability) in support {
        charge_work(context.meter, cancel, 1)?;
        let ticks = time_units(delay, scale).ok_or(ProbabilityDocumentError::Unsupported)?;
        if probability.is_zero() {
            continue;
        }
        let Some(delayed) = timed
            .delay(&current.timed, delay, &mut context.meter.ctx_mut())
            .map_err(|stop| timed_stop_error(context.meter, stop))?
        else {
            continue;
        };
        let quantized = quantized_clocks(&delayed, caps, scale, context.meter)?;
        let delayed = TimedState::new(
            delayed.discrete().clone(),
            ClockValuation::new(
                copies(context.meter, &quantized)?,
                context.meter.bounds(),
                context.meter.storage(),
            )
            .map_err(|stop| context.meter.stop_error(stop))?,
        );
        let corner = quantized
            .iter()
            .map(|value| time_units(value, scale).ok_or(ProbabilityDocumentError::Unsupported))
            .collect::<Result<Vec<_>, _>>()?;
        let clocked_steps = timed
            .steps(&delayed, &mut context.meter.ctx_mut())
            .map_err(|stop| timed_stop_error(context.meter, stop))?;
        let after_delay = MeanRegionState {
            target: current.target,
            tail: DigitalTail::Running,
            timed: delayed,
            corner,
        };
        let mut posts = Vec::new();
        let mut enabled = true;
        for draw in &action.draws {
            charge_work(context.meter, cancel, 1)?;
            let [(transition, discrete_post)] = draw.successors.as_slice() else {
                return Err(ProbabilityDocumentError::Unsupported);
            };
            let expected = discrete_key(system, discrete_post, context.meter)?;
            let mut found = None;
            for (step, post) in &clocked_steps {
                if step.transition() != transition {
                    continue;
                }
                if discrete_key(system, post.discrete(), context.meter)? == expected {
                    found = Some((step, post));
                    break;
                }
            }
            let Some((step, timed_post)) = found else {
                enabled = false;
                break;
            };
            reserve_storage(
                context.storage,
                std::mem::size_of::<(TimedState, Vec<u64>, Rational)>(),
                limits,
            )?;
            let post = TimedState::new(
                timed_post.discrete().clone(),
                ClockValuation::new(
                    quantized_clocks(timed_post, caps, scale, context.meter)?,
                    context.meter.bounds(),
                    context.meter.storage(),
                )
                .map_err(|stop| context.meter.stop_error(stop))?,
            );
            let post_corner = mean_region_corner_after_step(
                &after_delay,
                step,
                timed_post,
                caps,
                scale,
                context.meter,
            )?;
            posts.push((post, post_corner, context.meter.copy(&draw.probability)?));
        }
        if enabled {
            outcomes.push((ticks, context.meter.copy(probability)?, posts));
        }
    }
    let outcomes = condition_on_window(outcomes, |_, _| Ok(true), context.meter)?;
    if outcomes.is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    if track_goals {
        reserve_storage(context.storage, std::mem::size_of::<Vec<bool>>(), limits)?;
    }
    let mut edges: Vec<ProbabilityEdge> = Vec::new();
    let mut costs: Vec<Rational> = Vec::new();
    let mut goals: Vec<bool> = Vec::new();
    for (ticks, weight, posts) in outcomes {
        let delay = rational_units(ticks, scale, context.meter)?;
        for (post, corner, draw_probability) in posts {
            charge_work(context.meter, cancel, 1)?;
            let target = MeanRegionState {
                target: mean_target(timed, predicate, binding, &post, meter)?,
                tail: DigitalTail::Running,
                timed: post,
                corner,
            };
            let key = mean_region_key(
                system,
                timed,
                binding,
                &target,
                caps,
                base_scale,
                subdivisions,
                scale,
                route,
                context.meter,
            )?;
            let goal = target.target;
            admit_mean_region_state(
                key.clone(),
                target,
                context.reached,
                context.pending,
                limits,
                context.storage,
            )?;
            let probability = context.meter.mul(&weight, &draw_probability)?;
            let same = edges.iter().enumerate().position(|(at, edge)| {
                edge.target == key && costs[at] == delay && goals[at] == goal
            });
            match same {
                Some(at) => {
                    edges[at].probability =
                        context.meter.add(&edges[at].probability, &probability)?;
                }
                None => {
                    reserve_storage(
                        context.storage,
                        std::mem::size_of::<(ProbabilityEdge, Rational, bool)>(),
                        limits,
                    )?;
                    edges.push(ProbabilityEdge {
                        target: key,
                        probability,
                    });
                    costs.push(context.meter.copy(&delay)?);
                    goals.push(goal);
                }
            }
        }
    }
    let identity = crate::Schedule::of(system, &action.identity)
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    Ok(Some(GivenMeanChoice {
        edges,
        costs,
        goals,
        identity,
    }))
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-922-AC-5")]
fn next_mean_region_corner_delays(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    binding: Option<&filament_exact::ObjectReference>,
    current: &MeanRegionState,
    caps: &[u64],
    base_scale: u64,
    subdivisions: u64,
    scale: u64,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<(ProbabilityProductKey, MeanRegionState, Rational)>, ProbabilityDocumentError> {
    let current_values: Vec<u64> = current
        .timed
        .clocks()
        .values()
        .iter()
        .zip(caps)
        .map(|(value, cap)| {
            time_units(value, scale)
                .map(|value| value.min(*cap))
                .ok_or(ProbabilityDocumentError::Unsupported)
        })
        .collect::<Result<_, _>>()?;
    let places = mean_region_places(&current_values, caps, subdivisions)?;
    let region_caps: Vec<u64> = caps.iter().map(|cap| cap.div_ceil(&subdivisions)).collect();
    let region = region::CheckerRegion::from_places(&region_caps, &places)
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let next = region.successor();
    let representative_values: Vec<u64> = next
        .places()
        .iter()
        .zip(caps)
        .map(|(place, cap)| match *place {
            crate::ClockPlace::Integer(integer) => integer.saturating_mul(subdivisions),
            crate::ClockPlace::Open { integer, class } => integer
                .saturating_mul(subdivisions)
                .saturating_add(u64::from(class)),
            crate::ClockPlace::Saturated => *cap,
        })
        .collect();
    if representative_values.len() != current_values.len() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    let representative = MeanRegionState {
        target: current.target,
        tail: current.tail,
        timed: TimedState::new(
            current.timed.discrete().clone(),
            ClockValuation::new(
                representative_values
                    .iter()
                    .map(|value| rational_units(*value, scale, meter))
                    .collect::<Result<_, _>>()?,
                meter.bounds(),
                meter.storage(),
            )
            .map_err(|stop| meter.stop_error(stop))?,
        ),
        corner: current.corner.clone(),
    };
    let urgent = timed
        .is_urgent(representative.timed.discrete(), &mut meter.ctx_mut())
        .map_err(|stop| timed_stop_error(meter, stop))?;
    if urgent {
        return Ok(Vec::new());
    }
    let broken = timed
        .broken_invariant(&representative.timed, &mut meter.ctx_mut())
        .map_err(|stop| timed_stop_error(meter, stop))?
        .is_some();
    if broken {
        return Ok(Vec::new());
    }

    if next == region {
        let key = mean_region_key(
            system,
            timed,
            binding,
            &representative,
            caps,
            base_scale,
            subdivisions,
            scale,
            TimedProbabilityRoute::Region,
            meter,
        )?;
        return Ok(vec![(
            key,
            representative,
            rational_units(subdivisions, scale, meter)?,
        )]);
    }

    let mut delays = Vec::new();
    for (corner, elapsed_ticks) in
        mean_region_corner_delays(&next, &current.corner, &places, subdivisions)
    {
        poll(cancel)?;
        let reached = MeanRegionState {
            corner,
            ..representative.clone()
        };
        let key = mean_region_key(
            system,
            timed,
            binding,
            &reached,
            caps,
            base_scale,
            subdivisions,
            scale,
            TimedProbabilityRoute::Region,
            meter,
        )?;
        delays.push((key, reached, rational_units(elapsed_ticks, scale, meter)?));
    }
    Ok(delays)
}

#[implements("FR-922-AC-5")]
fn mean_region_corner_delays(
    next: &region::CheckerRegion,
    source_corner: &[u64],
    source_places: &[crate::ClockPlace],
    subdivisions: u64,
) -> Vec<(Vec<u64>, u64)> {
    if subdivisions == 0 || source_corner.len() != source_places.len() {
        return Vec::new();
    }
    let target_places = next.places();
    next.closure_vertices()
        .into_iter()
        .filter_map(|vertex| {
            let corner: Vec<u64> = vertex
                .into_iter()
                .map(|value| value.saturating_mul(subdivisions))
                .collect();
            if corner.len() != source_corner.len() {
                return None;
            }
            let mut delta = None;
            let mut lower = 0_u64;
            for (index, (from, to)) in source_corner.iter().zip(&corner).enumerate() {
                if source_places.get(index) == Some(&crate::ClockPlace::Saturated) {
                    continue;
                }
                if target_places.get(index) == Some(&crate::ClockPlace::Saturated) {
                    // This corner forgets the excess of a newly saturated
                    // clock. Reaching its lower boundary constrains delay
                    // from below; the remaining live clocks fix the delay.
                    lower = lower.max(to.saturating_sub(*from));
                    continue;
                }
                let elapsed = to.checked_sub(*from)?;
                if delta.is_some_and(|previous| previous != elapsed) {
                    return None;
                }
                delta = Some(elapsed);
            }
            let elapsed = delta.unwrap_or(lower);
            (elapsed >= lower).then_some((corner, elapsed))
        })
        .collect()
}

#[cfg(test)]
mod mean_region_corner_delay_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-922-AC-5")]
    #[test]
    fn checker_delays_use_each_compatible_successor_closure_corner() {
        let places = [
            crate::ClockPlace::Open {
                integer: 0,
                class: 1,
            },
            crate::ClockPlace::Open {
                integer: 0,
                class: 2,
            },
        ];
        let current = region::CheckerRegion::from_places(&[3, 3], &places)
            .expect("the two open fraction ranks form a region");
        let next = current.successor();

        assert_eq!(
            mean_region_corner_delays(&next, &[0, 0], &places, 3),
            vec![(vec![3, 3], 3)],
            "the lower source corner reaches only the equal-delay upper vertex",
        );
        assert_eq!(
            mean_region_corner_delays(&next, &[0, 3], &places, 3),
            vec![(vec![0, 3], 0)],
            "the upper source corner retains its equal-delay boundary vertex",
        );
    }

    #[trace("FR-922-AC-5")]
    #[test]
    fn a_newly_saturated_clock_preserves_both_delay_limits() {
        let places = [crate::ClockPlace::Integer(1), crate::ClockPlace::Integer(1)];
        let current = region::CheckerRegion::from_places(&[2, 3], &places)
            .expect("x has largest comparison 1 and y has largest comparison 2");
        let next = current.successor();
        assert_eq!(
            next.places(),
            vec![
                crate::ClockPlace::Saturated,
                crate::ClockPlace::Open {
                    integer: 1,
                    class: 1
                }
            ]
        );
        assert_eq!(
            mean_region_corner_delays(&next, &[3, 3], &places, 3),
            vec![(vec![3, 6], 3), (vec![3, 3], 0)],
            "after x=y=1, both the lower limit 1 and upper limit 2 remain available, even if y<2 prevents visiting its boundary region",
        );
        assert_eq!(
            mean_region_corner_delays(&next.successor(), &[6, 3], &next.places(), 3),
            vec![(vec![3, 6], 3)],
            "an already saturated source coordinate does not constrain the next delay",
        );
    }

    #[trace("FR-922-AC-5")]
    #[test]
    fn entering_an_all_saturated_region_keeps_its_lower_delay_limit() {
        let places = [crate::ClockPlace::Integer(1), crate::ClockPlace::Integer(2)];
        let current = region::CheckerRegion::from_places(&[2, 3], &places)
            .expect("both clocks are at their last comparison integers");
        assert_eq!(
            mean_region_corner_delays(&current.successor(), &[3, 6], &places, 3),
            vec![(vec![3, 6], 0)],
            "when no coordinate remains live, the largest saturation lower bound determines entry",
        );
    }

    #[trace("FR-922-AC-5")]
    #[test]
    fn checker_reset_updates_corner_even_when_representative_value_is_unchanged() {
        assert_eq!(
            mean_region_corner_after_effects(&[3, 3], &[0, 3], &[(0, 0)], &[])
                .expect("the reset place exists"),
            vec![0, 3],
            "resetting x to its existing representative value moves its old x=1 corner to x=0; y keeps its x=1 corner",
        );
    }
}

fn admit_mean_region_state(
    key: ProbabilityProductKey,
    state: MeanRegionState,
    reached: &mut BTreeMap<ProbabilityProductKey, MeanRegionState>,
    pending: &mut VecDeque<ProbabilityProductKey>,
    limits: ProbabilityDocumentLimits,
    storage: &mut u64,
) -> Result<(), ProbabilityDocumentError> {
    if reached.contains_key(&key) {
        return Ok(());
    }
    let required = u64::try_from(reached.len())
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    if required > u64::try_from(limits.states).unwrap_or(u64::MAX) {
        return Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::States,
            bound: u64::try_from(limits.states).unwrap_or(u64::MAX),
            actual: required,
        });
    }
    reserve_storage(
        storage,
        key.as_bytes()
            .len()
            .saturating_add(std::mem::size_of::<(ProbabilityProductKey, MeanRegionState)>()),
        limits,
    )?;
    reached.insert(key.clone(), state);
    pending.push_back(key);
    Ok(())
}

fn deadline_event(
    claim: &CheckedProbabilisticClaim,
) -> Option<(
    &Bound,
    &filament_checked::model::probabilistic::CheckedPredicate,
)> {
    let filament_checked::model::probabilistic::ProbForm::Probability { bound, event } =
        &claim.form()
    else {
        return None;
    };
    let filament_checked::model::probabilistic::Event::Formula {
        formula,
        timed_horizon: Some(_),
        ..
    } = event
    else {
        return None;
    };
    let root = formula.formula().root();
    let filament_checked::model::temporal::FormulaNode::Unary {
        operator: filament_checked::model::temporal::UnaryTemporal::Eventually,
        interval: Some(filament_checked::model::temporal::CheckedInterval::Timed(interval)),
        operand,
    } = formula.formula().nodes().get(root.index())?
    else {
        return None;
    };
    if !interval.lower().is_zero() || !interval.lower_closed() || !interval.upper_closed() {
        return None;
    }
    let filament_checked::model::temporal::FormulaNode::Holds =
        formula.formula().nodes().get(operand.index())?
    else {
        return None;
    };
    Some((bound, formula.condition(operand.index())?))
}

/// Whether `claim` is a bounded-window formula other than a plain deadline,
/// which FR-196's window monitor reads (FR-204 "Form shapes").
fn window_claim(claim: &CheckedProbabilisticClaim) -> bool {
    elapsed::query(claim).is_none()
        && !plain_deadline_form(claim)
        && matches!(
            &claim.form(),
            filament_checked::model::probabilistic::ProbForm::Probability {
                event: filament_checked::model::probabilistic::Event::Formula {
                    timed_horizon: Some(_),
                    ..
                },
                ..
            }
        )
}

/// The checker's own reading of a checked formula node as a window formula
/// (FR-196 "Timed window monitor key"), with each `holds` atom's predicate
/// pushed to `predicates`. Every interval is a timed one with an upper end,
/// in `base` units per unit.
#[implements("FR-204-AC-21")]
fn window_written<'a>(
    formula: &'a filament_checked::model::probabilistic::CheckedTemporalFormula,
    index: usize,
    base: u64,
    predicates: &mut Vec<&'a filament_checked::model::probabilistic::CheckedPredicate>,
) -> Option<residual::Written> {
    use filament_checked::model::temporal::BinaryTemporal;
    use filament_checked::model::temporal::CheckedInterval;
    use filament_checked::model::temporal::FormulaNode;
    use filament_checked::model::temporal::UnaryTemporal;
    use residual::{Span, Written};
    let span = |interval: &filament_semantic_value::bound::TimedInterval| {
        Some(Span {
            from: time_units(interval.lower(), base)?,
            from_included: interval.lower_closed(),
            to: time_units(interval.upper()?, base)?,
            to_included: interval.upper_closed(),
        })
    };
    enum Build {
        Not,
        And,
        Or,
        Implies,
        Eventually(Span),
        Always(Span),
        Until(Span),
    }
    enum Task {
        Visit(usize),
        Build(Build),
    }
    let mut pending = vec![Task::Visit(index)];
    let mut results = Vec::new();
    while let Some(task) = pending.pop() {
        match task {
            Task::Visit(index) => match formula.formula().nodes().get(index)? {
                FormulaNode::Constant(value) => results.push(Written::Truth(*value)),
                FormulaNode::Holds => {
                    predicates.push(formula.condition(index)?);
                    results.push(Written::Predicate {
                        index: predicates.len() - 1,
                        reads_clock: false,
                    });
                }
                FormulaNode::Not(inner) => {
                    pending.extend([Task::Build(Build::Not), Task::Visit(inner.index())])
                }
                FormulaNode::And(left, right)
                | FormulaNode::Or(left, right)
                | FormulaNode::Implies(left, right) => {
                    let build = match &formula.formula().nodes()[index] {
                        FormulaNode::And(..) => Build::And,
                        FormulaNode::Or(..) => Build::Or,
                        _ => Build::Implies,
                    };
                    pending.extend([
                        Task::Build(build),
                        Task::Visit(right.index()),
                        Task::Visit(left.index()),
                    ]);
                }
                FormulaNode::Unary {
                    operator: operator @ (UnaryTemporal::Eventually | UnaryTemporal::Always),
                    interval: Some(CheckedInterval::Timed(interval)),
                    operand,
                } => {
                    let span = span(interval)?;
                    let build = if *operator == UnaryTemporal::Eventually {
                        Build::Eventually(span)
                    } else {
                        Build::Always(span)
                    };
                    pending.extend([Task::Build(build), Task::Visit(operand.index())]);
                }
                FormulaNode::Binary {
                    operator: BinaryTemporal::Until,
                    interval: Some(CheckedInterval::Timed(interval)),
                    left,
                    right,
                } => {
                    let span = span(interval)?;
                    pending.extend([
                        Task::Build(Build::Until(span)),
                        Task::Visit(right.index()),
                        Task::Visit(left.index()),
                    ]);
                }
                _ => return None,
            },
            Task::Build(build) => {
                let last = Box::new(results.pop().expect("last window operand was read"));
                let written = match build {
                    Build::Not => Written::Not(last),
                    Build::Eventually(span) => Written::Eventually(span, last),
                    Build::Always(span) => Written::Always(span, last),
                    binary => {
                        let first = Box::new(results.pop().expect("first window operand was read"));
                        match binary {
                            Build::And => Written::And(first, last),
                            Build::Or => Written::Or(first, last),
                            Build::Implies => Written::Implies(first, last),
                            Build::Until(span) => Written::Until(span, first, last),
                            _ => unreachable!("unary frames were handled above"),
                        }
                    }
                };
                results.push(written);
            }
        }
    }
    results.pop()
}

#[cfg(test)]
mod window_written_tests;

/// Whether the formula is a plain form: one `eventually`, `always` or
/// `until` over state predicates whose window opens at zero. Its monitor is
/// the `["deadline",kind,phase]` one with its own tail table (FR-196-AC-22);
/// every other bounded-window formula takes the window monitor.
fn plain_window(formula: &filament_checked::model::probabilistic::CheckedTemporalFormula) -> bool {
    use filament_checked::model::temporal::BinaryTemporal;
    use filament_checked::model::temporal::CheckedInterval;
    use filament_checked::model::temporal::FormulaNode;
    use filament_checked::model::temporal::UnaryTemporal;
    let nodes = formula.formula().nodes();
    let holds = |id: &filament_checked::model::temporal::FormulaNodeId| {
        matches!(nodes.get(id.index()), Some(FormulaNode::Holds))
    };
    // One closed `[0, D]` window: an open end or a later start is a window
    // formula (FR-204 "Form shapes").
    let closed_from_zero = |interval: &filament_semantic_value::bound::TimedInterval| {
        interval.lower().is_zero()
            && interval.lower_closed()
            && interval.upper_closed()
            && interval.upper().is_some()
    };
    match nodes.get(formula.formula().root().index()) {
        Some(FormulaNode::Unary {
            operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
            interval: Some(CheckedInterval::Timed(interval)),
            operand,
        }) => holds(operand) && closed_from_zero(interval),
        Some(FormulaNode::Binary {
            operator: BinaryTemporal::Until,
            interval: Some(CheckedInterval::Timed(interval)),
            left,
            right,
        }) => holds(left) && holds(right) && closed_from_zero(interval),
        _ => false,
    }
}

/// The checker's FR-196 window monitor for `claim`, when its formula is a
/// bounded-window formula other than a plain one: spans in base units,
/// `scale` being the ticks per base unit.
#[implements("FR-204-AC-21")]
fn window_event(claim: &CheckedProbabilisticClaim, scale: u64) -> Option<(&Bound, Watch<'_>)> {
    let filament_checked::model::probabilistic::ProbForm::Probability {
        bound,
        event:
            filament_checked::model::probabilistic::Event::Formula {
                formula,
                timed_horizon: Some(_),
                ..
            },
    } = &claim.form()
    else {
        return None;
    };
    if plain_window(formula) {
        return None;
    }
    let mut predicates = Vec::new();
    let written = window_written(
        formula,
        formula.formula().root().index(),
        scale,
        &mut predicates,
    )?;
    let clause = residual::Clause::new(&written);
    let horizon = clause.horizon().checked_add(1)?;
    Some((
        bound,
        Watch::Residual {
            clause,
            predicates,
            horizon,
        },
    ))
}

/// The independently checked FR-204 bounded monitor shape. A plain
/// `eventually`, `always` or `until` from zero keeps the deadline monitor;
/// every other bounded-window formula is read by the window monitor.
///
/// # Errors
///
/// The check's stop record when a measure's threshold reaches a bound.
#[implements("FR-204-AC-21")]
fn bounded_event<'c>(
    claim: &'c CheckedProbabilisticClaim,
    scale: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<(&'c Bound, Watch<'c>)>, ProbabilityDocumentError> {
    if let Some(window) = window_event(claim, scale) {
        return Ok(Some(window));
    }
    // A bounded-window formula that is not plain has the window monitor or
    // none: it never falls back to a deadline monitor and its key.
    if let filament_checked::model::probabilistic::ProbForm::Probability {
        event: filament_checked::model::probabilistic::Event::Formula { formula, .. },
        ..
    } = &claim.form()
    {
        if !plain_window(formula) {
            return Ok(None);
        }
    }
    use filament_checked::model::probabilistic::BoundedMeasure;
    use filament_checked::model::probabilistic::Event;
    use filament_checked::model::probabilistic::ProbForm;
    let measure_bound_value = |bound: &'c Bound| match bound {
        Bound::AtLeast(value) | Bound::AtMost(value) => value,
    };
    if let ProbForm::Probability {
        bound,
        event: Event::Compare {
            measure,
            bound: measure_bound,
        },
    } = &claim.form()
    {
        return match measure {
            BoundedMeasure::Elapsed { from, until, .. } => {
                let Some(threshold) = time_units(measure_bound_value(measure_bound), scale) else {
                    return Ok(None);
                };
                Ok(Some((
                    bound,
                    Watch::Elapsed(ElapsedWatch {
                        from,
                        until,
                        q: meter.integer(0)?,
                        threshold,
                        strict: false,
                        event_at_least: Some(matches!(measure_bound, Bound::AtLeast(_))),
                    }),
                )))
            }
            BoundedMeasure::Steps {
                from,
                until,
                timed_within: Some(within),
                ..
            } => {
                let Some(horizon) = time_units(within, scale) else {
                    return Ok(None);
                };
                Ok(Some((
                    bound,
                    Watch::Steps(StepsWatch {
                        from,
                        until,
                        threshold: meter.copy(measure_bound_value(measure_bound))?,
                        at_least: matches!(measure_bound, Bound::AtLeast(_)),
                        horizon,
                    }),
                )))
            }
            _ => Ok(None),
        };
    }
    Ok(operator_event(claim, scale))
}

/// The FR-204 single timed operator monitor of a plain bounded formula.
#[implements("FR-204-AC-21")]
fn operator_event(claim: &CheckedProbabilisticClaim, scale: u64) -> Option<(&Bound, Watch<'_>)> {
    use filament_checked::model::probabilistic::ProbForm;
    let ProbForm::Probability {
        bound,
        event:
            filament_checked::model::probabilistic::Event::Formula {
                formula,
                timed_horizon: Some(timed_horizon),
                ..
            },
    } = &claim.form()
    else {
        return None;
    };
    let checked = formula.formula();
    use filament_checked::model::temporal::CheckedInterval;
    use filament_checked::model::temporal::FormulaNode;
    use filament_checked::model::temporal::UnaryTemporal;
    use fsl_eval::probabilistic::{DeadlineKind, DeadlinePhase, TimedOperatorState};

    let root_index = checked.root().index();
    let root = checked.nodes().get(root_index)?;
    let horizon = time_units(timed_horizon, scale)?;
    let condition = |index: usize| formula.condition(index);
    let direct_holds = |index: usize| {
        matches!(checked.nodes().get(index), Some(FormulaNode::Holds))
            .then(|| condition(index))
            .flatten()
    };
    let timed_operator =
        |occurrence: usize,
         kind: DeadlineKind,
         interval: &filament_semantic_value::bound::TimedInterval| {
            let lower = time_units(interval.lower(), scale)?;
            let upper = time_units(interval.upper()?, scale)?;
            Some(TimedOperatorState {
                occurrence: u64::try_from(occurrence).ok()?,
                kind,
                lower,
                upper,
                elapsed: 0,
                phase: DeadlinePhase::Pending,
            })
        };

    let (kind, interval, predicates) = match root {
        FormulaNode::Unary {
            operator: UnaryTemporal::Eventually,
            interval: Some(CheckedInterval::Timed(interval)),
            operand,
        } => (
            DeadlineKind::Eventually,
            interval,
            vec![direct_holds(operand.index())?],
        ),
        FormulaNode::Unary {
            operator: UnaryTemporal::Always,
            interval: Some(CheckedInterval::Timed(interval)),
            operand,
        } => (
            DeadlineKind::Always,
            interval,
            vec![direct_holds(operand.index())?],
        ),
        FormulaNode::Binary {
            operator: filament_checked::model::temporal::BinaryTemporal::Until,
            interval: Some(CheckedInterval::Timed(interval)),
            left,
            right,
        } => (
            DeadlineKind::Until,
            interval,
            vec![direct_holds(left.index())?, direct_holds(right.index())?],
        ),
        _ => return None,
    };
    let root = timed_operator(root_index, kind, interval)?;
    Some((
        bound,
        Watch::Bounded {
            root,
            predicates,
            horizon,
        },
    ))
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum Phase {
    Pending,
    Accepted,
    Rejected,
    /// An elapsed measure before `A` held.
    Inactive,
    /// An elapsed measure after `A`, before `B`.
    Active,
    /// `B` ended an activated elapsed measure.
    Complete,
    /// The elapsed clock passed the window first.
    Censored,
    /// A timed Steps measure before `A` has held.
    StepsInactive,
    /// A timed Steps measure after `A`, before `B`; carries discrete steps.
    StepsActive(u64),
    /// `B` ended a timed Steps measure; carries its discrete step count.
    StepsComplete(u64),
    /// The time horizon passed before `B`; carries steps reached so far.
    StepsCensored(u64),
    /// An unbounded `until` whose predicate has held at no position.
    Unmeasured,
    /// An unbounded `until` whose predicate holds at this position.
    Reached,
    /// An unbounded `until` whose predicate held at an earlier position of
    /// the same product step.
    Passed,
    /// One checked timed operator occurrence.
    Bounded(fsl_eval::probabilistic::TimedOperatorState),
    /// FR-196's window residual, each obligation marked with the exact age of
    /// its clock in the model's time unit.
    Residual(residual::Owed<residual::Age>),
    /// A time-window measure's window clock and monitor (FR-920).
    Window(Box<window::Keyed>),
}

impl Phase {
    #[implements("FR-204-AC-21")]
    fn decided(&self) -> bool {
        match self {
            Self::Pending
            | Self::Inactive
            | Self::Active
            | Self::StepsInactive
            | Self::StepsActive(_)
            | Self::Unmeasured => false,
            Self::Bounded(operator) => {
                operator.phase != fsl_eval::probabilistic::DeadlinePhase::Pending
            }
            Self::Residual(owed) => owed.settled().is_some(),
            Self::Window(keyed) => !keyed.window.open(),
            _ => true,
        }
    }
}

#[implements("FR-204-AC-21")]
fn phase_value(phase: &Phase) -> Option<bool> {
    use fsl_eval::probabilistic::DeadlinePhase as MonitorPhase;
    match phase {
        Phase::Accepted | Phase::Reached | Phase::Passed => Some(true),
        Phase::Rejected => Some(false),
        Phase::Bounded(operator) => match operator.phase {
            MonitorPhase::Accept => Some(true),
            MonitorPhase::Reject => Some(false),
            MonitorPhase::Pending => None,
        },
        Phase::Residual(owed) => owed.settled(),
        _ => None,
    }
}

/// How the checker reads a run that ends at a time-lock with its event
/// still pending (FSpec FR-416 "How claims read a time-lock", ADR-038
/// RL-7): the declared mapping from the operator's kind, looked up here from
/// the checker's own reading of the phase. A plain deadline event is an
/// `eventually` (rejected). A window residual reads each pending obligation
/// by its kind: `always` and `release` hold, `eventually` and `until` do not.
#[implements("FR-924-AC-5")]
fn locked_terminal(phase: &Phase) -> bool {
    use fsl_eval::probabilistic::{DeadlineKind, MonitorVerdict};
    use fsl_eval::simulation::model::LOCKED_RUN_TERMINAL;
    if let Phase::Residual(owed) = phase {
        return residual::at_time_lock(owed);
    }
    let kind = match phase {
        Phase::Pending => Some(DeadlineKind::Eventually),
        Phase::Bounded(operator) => Some(operator.kind),
        _ => None,
    };
    kind.and_then(|kind| {
        LOCKED_RUN_TERMINAL
            .iter()
            .find(|(locked, _)| *locked == kind)
    })
    .is_some_and(|(_, verdict)| *verdict == MonitorVerdict::Accept)
}

#[implements("FR-204-AC-21")]
fn monitor_json(phase: &Phase) -> JsonValue {
    use fsl_eval::probabilistic::{DeadlineKind, DeadlinePhase};
    let kind_name = |kind| match kind {
        DeadlineKind::Eventually => "eventually",
        DeadlineKind::Always => "always",
        DeadlineKind::Until => "until",
    };
    let phase_name = |phase| match phase {
        DeadlinePhase::Pending => "pending",
        DeadlinePhase::Accept => "accept",
        DeadlinePhase::Reject => "reject",
    };
    match phase {
        // A plain form's `["deadline", kind, phase]`; every other bounded
        // window keys its `["window", residual]` in `region_key`.
        Phase::Bounded(operator) => {
            json!([
                "deadline",
                kind_name(operator.kind),
                phase_name(operator.phase)
            ])
        }
        Phase::Pending => json!(["deadline", "eventually", "pending"]),
        Phase::Accepted => json!(["deadline", "eventually", "accept"]),
        Phase::Rejected => json!(["deadline", "eventually", "reject"]),
        Phase::StepsInactive => json!(["measure", 0, "inactive"]),
        Phase::StepsActive(steps) => json!(["measure", steps, "active"]),
        Phase::StepsComplete(steps) => json!(["measure", steps, "complete"]),
        Phase::StepsCensored(steps) => json!(["measure", steps, "censored"]),
        _ => JsonValue::Null,
    }
}

/// FR-877's elapsed measure and its quantile transform, as the checker
/// reads them from the checked claim.
struct ElapsedWatch<'a> {
    from: &'a filament_checked::model::probabilistic::CheckedPredicate,
    until: &'a filament_checked::model::probabilistic::CheckedPredicate,
    q: Rational,
    threshold: u64,
    strict: bool,
    /// An event comparison's direction; absent for a quantile transform.
    event_at_least: Option<bool>,
}

struct StepsWatch<'a> {
    from: &'a filament_checked::model::probabilistic::CheckedPredicate,
    until: &'a filament_checked::model::probabilistic::CheckedPredicate,
    threshold: Rational,
    at_least: bool,
    horizon: u64,
}

/// What the enumerator observes along a run: FR-204's deadline event, or
/// FR-877's elapsed measure.
enum Watch<'a> {
    /// Model-only continuation dynamics; no claim predicate or absorbing phase.
    Source,
    Deadline(&'a filament_checked::model::probabilistic::CheckedPredicate),
    Bounded {
        root: fsl_eval::probabilistic::TimedOperatorState,
        predicates: Vec<&'a filament_checked::model::probabilistic::CheckedPredicate>,
        horizon: u64,
    },
    /// FR-196's window monitor: the checker's negation normal form, its
    /// predicates by index and the horizon past which every residual is
    /// decided, in ticks.
    Residual {
        clause: residual::Clause,
        predicates: Vec<&'a filament_checked::model::probabilistic::CheckedPredicate>,
        horizon: u64,
    },
    Elapsed(ElapsedWatch<'a>),
    /// A timed Steps measure; `Phase::Steps*` retains the discrete count.
    Steps(StepsWatch<'a>),
    /// An unbounded `until`, read at every position and never closed.
    Until(&'a filament_checked::model::probabilistic::CheckedPredicate),
    /// The activation guard for one explicitly bound `on each` instance.
    Activation {
        guard: Option<&'a filament_checked::model::probabilistic::CheckedPredicate>,
        references: Vec<filament_exact::ObjectReference>,
    },
    /// A time-window measure (FR-204 "Time-window measures"), read only on
    /// the digital route.
    Window(&'a window::WindowWatch<'a>),
}

impl Watch<'_> {
    /// The window monitor's negation normal form, when this is one.
    fn clause(&self) -> Option<&residual::Clause> {
        match self {
            Self::Residual { clause, .. } => Some(clause),
            _ => None,
        }
    }

    #[implements("FR-204-AC-21")]
    #[implements("FR-877-AC-12", "FR-877-AC-17")]
    fn start(&self) -> Phase {
        match self {
            Self::Deadline(_) => Phase::Pending,
            Self::Bounded { root, .. } => Phase::Bounded(*root),
            // Not yet read: `observe` at position zero gives `S` of the
            // formula.
            Self::Residual { .. } => Phase::Pending,
            Self::Elapsed(_) => Phase::Inactive,
            Self::Steps(_) => Phase::StepsInactive,
            Self::Until(_) => Phase::Unmeasured,
            Self::Activation { .. } => Phase::Unmeasured,
            Self::Source => Phase::Unmeasured,
            // A window measure starts from its own first reading.
            Self::Window(_) => Phase::Pending,
        }
    }

    #[implements("FR-204-AC-21")]
    fn horizon(&self) -> u64 {
        match self {
            Self::Bounded { horizon, .. } | Self::Residual { horizon, .. } => *horizon,
            Self::Steps(watch) => watch.horizon,
            Self::Window(watch) => watch.query.horizon,
            _ => 0,
        }
    }

    /// The phase and the clock after a delay that reaches `state` with the
    /// clock at `elapsed`. A delay is not a predicate position (ADR-026
    /// TS-3), so a single operator's event reads nothing and only closes once
    /// the clock is past its window. A window residual does not move here: it
    /// ages with the clocks it is placed with. An
    /// elapsed measure's reading cannot change while no discrete step
    /// happens.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-204-AC-21")]
    #[implements("FR-877-AC-12", "FR-877-AC-17")]
    fn delay(
        &self,
        system: &ModelSystem<'_>,
        binding: Option<&filament_exact::ObjectReference>,
        state: &ModelSimState,
        previous: Phase,
        elapsed: u64,
        deadline: u64,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<(Phase, u64), ProbabilityDocumentError> {
        match self {
            Self::Deadline(_) => {
                let phase = match previous {
                    Phase::Pending if elapsed > deadline => Phase::Rejected,
                    other => other,
                };
                Ok((phase, elapsed))
            }
            Self::Bounded { root, .. } => Ok((
                Phase::Bounded(bounded_at(previous, *root, elapsed)),
                elapsed,
            )),
            // A delay changes no discrete state, so no reading changes.
            Self::Source | Self::Until(_) | Self::Activation { .. } => Ok((previous, 0)),
            // The window residual ages with the clocks it is placed with, which
            // a bare phase does not hold: [`next_window_delay`] and
            // [`window_state_after_delay`] move it.
            Self::Residual { .. } => Err(ProbabilityDocumentError::Malformed),
            Self::Steps(_) => {
                let phase = match previous {
                    Phase::StepsActive(steps) if elapsed > deadline => Phase::StepsCensored(steps),
                    other => other,
                };
                Ok((phase, elapsed))
            }
            Self::Window(watch) => match &previous {
                Phase::Window(keyed) => watch.delay(keyed),
                _ => Err(ProbabilityDocumentError::Malformed),
            },
            Self::Elapsed(_) => self.observe(
                system, binding, state, previous, elapsed, deadline, false, meter,
            ),
        }
    }

    /// The phase and the clock at the idle observation of `state`, a
    /// predicate position reached with no discrete step.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-204-AC-21")]
    #[implements("FR-877-AC-12", "FR-877-AC-17")]
    fn idle_observation(
        &self,
        system: &ModelSystem<'_>,
        binding: Option<&filament_exact::ObjectReference>,
        state: &ModelSimState,
        previous: Phase,
        elapsed: u64,
        deadline: u64,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<(Phase, u64), ProbabilityDocumentError> {
        match self {
            Self::Source => Ok((Phase::Unmeasured, 0)),
            Self::Deadline(_)
            | Self::Bounded { .. }
            | Self::Residual { .. }
            | Self::Elapsed(_)
            | Self::Steps(_)
            | Self::Until(_)
            | Self::Activation { .. } => self.observe(
                system, binding, state, previous, elapsed, deadline, false, meter,
            ),
            // Entering the idle tail decides every admitted window measure.
            Self::Window(_) => Err(ProbabilityDocumentError::Unsupported),
        }
    }

    /// The phase and the clock after reading the predicate position `state`,
    /// `previous` being the phase before the move and `elapsed` the clock
    /// after it. A decided event stays decided.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-204-AC-21", "FR-204-AC-39", "FR-204-AC-57")]
    #[implements("FR-877-AC-12", "FR-877-AC-17")]
    #[implements("FR-921-AC-29")]
    fn observe(
        &self,
        system: &ModelSystem<'_>,
        binding: Option<&filament_exact::ObjectReference>,
        state: &ModelSimState,
        previous: Phase,
        elapsed: u64,
        deadline: u64,
        stepped: bool,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<(Phase, u64), ProbabilityDocumentError> {
        let watch = match self {
            Self::Source => return Ok((Phase::Unmeasured, 0)),
            Self::Deadline(predicate) => {
                let phase = match previous {
                    Phase::Accepted | Phase::Rejected => previous,
                    _ => phase_at(system, predicate, binding, state, elapsed, deadline, meter)?,
                };
                return Ok((phase, elapsed));
            }
            Self::Bounded {
                root, predicates, ..
            } => {
                let mut operator = bounded_at(previous, *root, elapsed);
                if operator.phase == fsl_eval::probabilistic::DeadlinePhase::Pending {
                    let truths = read_truths(system, predicates, binding, state, meter)?;
                    operator.phase = deadline_read(
                        operator.kind,
                        operator.phase,
                        &truths,
                        elapsed,
                        operator.lower,
                    );
                }
                return Ok((Phase::Bounded(operator), elapsed));
            }
            Self::Residual {
                clause, predicates, ..
            } => {
                let truths = read_truths(system, predicates, binding, state, meter)?;
                let truth = |index: usize| truths.get(index).copied().unwrap_or(false);
                // A new obligation starts at age 0; the clocks it is placed with
                // are read where a key or a delay needs the places.
                let age = residual::held(meter, meter.integer(0)?)?;
                let owed = match previous {
                    Phase::Residual(owed) if owed.settled().is_some() => owed,
                    Phase::Residual(owed) => {
                        residual::at_position(clause, &mut [], &owed, &truth, &age)
                    }
                    _ => residual::at_origin(clause, &mut [], &truth, &age),
                };
                return Ok((Phase::Residual(owed), elapsed));
            }
            Self::Until(predicate) => {
                let readings = system
                    .state_predicates(state, &[(*predicate, binding)], &mut meter.ctx_mut())
                    .map_err(|stop| expansion_stop(meter, stop))?;
                let phase = match (readings.as_slice(), previous) {
                    ([fsl_eval::simulation::model::PredicateReading::True], _) => Phase::Reached,
                    (
                        [fsl_eval::simulation::model::PredicateReading::False],
                        Phase::Reached | Phase::Passed,
                    ) => Phase::Passed,
                    ([fsl_eval::simulation::model::PredicateReading::False], _) => {
                        Phase::Unmeasured
                    }
                    _ => return Err(expansion_error(meter.bounds().cancel())),
                };
                return Ok((phase, 0));
            }
            Self::Activation { guard, references } => {
                let Some(guard) = guard else {
                    return Ok((Phase::Reached, 0));
                };
                let values = references
                    .iter()
                    .cloned()
                    .map(filament_exact::Value::Reference)
                    .collect();
                let readings = system
                    .state_predicates_bound(state, &[(*guard, None, values)], &mut meter.ctx_mut())
                    .map_err(|stop| expansion_stop(meter, stop))?;
                let phase = match (readings.as_slice(), previous) {
                    ([fsl_eval::simulation::model::PredicateReading::True], _) => Phase::Reached,
                    (
                        [fsl_eval::simulation::model::PredicateReading::False],
                        Phase::Reached | Phase::Passed,
                    ) => Phase::Passed,
                    ([fsl_eval::simulation::model::PredicateReading::False], _) => {
                        Phase::Unmeasured
                    }
                    _ => return Err(ProbabilityDocumentError::Unsupported),
                };
                return Ok((phase, 0));
            }
            Self::Elapsed(watch) => watch,
            Self::Steps(watch) => {
                let holds = |predicate| -> Result<bool, ProbabilityDocumentError> {
                    let readings = system
                        .state_predicates(state, &[(predicate, binding)], &mut meter.ctx_mut())
                        .map_err(|stop| expansion_stop(meter, stop))?;
                    match readings.as_slice() {
                        [fsl_eval::simulation::model::PredicateReading::True] => Ok(true),
                        [fsl_eval::simulation::model::PredicateReading::False] => Ok(false),
                        _ => Err(ProbabilityDocumentError::Unsupported),
                    }
                };
                let next = match previous {
                    Phase::StepsInactive if !holds(watch.from)? => Phase::StepsInactive,
                    Phase::StepsInactive if holds(watch.until)? => Phase::StepsComplete(0),
                    Phase::StepsInactive => Phase::StepsActive(0),
                    Phase::StepsActive(steps) if elapsed > deadline => Phase::StepsCensored(steps),
                    Phase::StepsActive(steps) => {
                        let steps = steps.saturating_add(u64::from(stepped));
                        if holds(watch.until)? {
                            Phase::StepsComplete(steps)
                        } else {
                            Phase::StepsActive(steps)
                        }
                    }
                    other => other,
                };
                return Ok((next, elapsed));
            }
            // A window measure reads a discrete step with its reward
            // (`fire`); no other reading of it is admitted.
            Self::Window(_) => return Err(ProbabilityDocumentError::Unsupported),
        };
        let holds = |predicate| -> Result<bool, ProbabilityDocumentError> {
            let readings = system
                .state_predicates(state, &[(predicate, binding)], &mut meter.ctx_mut())
                .map_err(|stop| expansion_stop(meter, stop))?;
            match readings.as_slice() {
                [fsl_eval::simulation::model::PredicateReading::True] => Ok(true),
                [fsl_eval::simulation::model::PredicateReading::False] => Ok(false),
                _ => Err(ProbabilityDocumentError::Unsupported),
            }
        };
        Ok(match previous {
            Phase::Inactive => {
                if !holds(watch.from)? {
                    (Phase::Inactive, 0)
                } else if holds(watch.until)? {
                    (Phase::Complete, 0)
                } else {
                    (Phase::Active, 0)
                }
            }
            Phase::Active => {
                if elapsed > deadline {
                    (Phase::Censored, deadline.saturating_add(1))
                } else if holds(watch.until)? {
                    (Phase::Complete, elapsed)
                } else {
                    (Phase::Active, elapsed)
                }
            }
            other => (other, elapsed),
        })
    }

    /// The phase and the clock after a discrete step to `state` whose draw
    /// has `rewards`: a window measure weighs the step by its reward; every
    /// other watch reads the position as [`Self::observe`] does.
    #[allow(clippy::too_many_arguments)]
    fn fire(
        &self,
        system: &ModelSystem<'_>,
        binding: Option<&filament_exact::ObjectReference>,
        state: &ModelSimState,
        previous: Phase,
        elapsed: u64,
        deadline: u64,
        rewards: &[(filament_exact::Identifier, filament_exact::Value)],
        meter: &ProbabilityCheck<'_>,
    ) -> Result<(Phase, u64), ProbabilityDocumentError> {
        match (self, &previous) {
            (Self::Window(watch), Phase::Window(keyed)) => {
                watch.fire(system, binding, keyed, state, rewards, meter)
            }
            (Self::Window(_), _) => Err(ProbabilityDocumentError::Malformed),
            (Self::Steps(_), _) => self.observe(
                system, binding, state, previous, elapsed, deadline, true, meter,
            ),
            _ => self.observe(
                system, binding, state, previous, elapsed, deadline, false, meter,
            ),
        }
    }

    /// FR-877's terminal reward `[M <= c] - q` (`[M < c] - q` when strict) of
    /// a decided elapsed measure; a censored measure exceeds every threshold.
    ///
    /// # Errors
    ///
    /// The check's stop record when exact arithmetic reaches a bound.
    #[implements("FR-204-AC-21")]
    fn reward(
        &self,
        phase: &Phase,
        elapsed: u64,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Option<(Rational, bool)>, ProbabilityDocumentError> {
        if let Self::Steps(watch) = self {
            let holds = match phase {
                Phase::StepsComplete(steps) => {
                    let count = meter.from_integer(&Integer::from(*steps))?;
                    if watch.at_least {
                        meter.ge(&count, &watch.threshold)?
                    } else {
                        meter.le(&count, &watch.threshold)?
                    }
                }
                Phase::StepsCensored(_) | Phase::Rejected => false,
                Phase::Accepted => true,
                _ => return Ok(None),
            };
            return Ok(Some((meter.integer(i64::from(holds))?, holds)));
        }
        let Self::Elapsed(watch) = self else {
            return Ok(None);
        };
        if let Some(at_least) = watch.event_at_least {
            let holds = match phase {
                Phase::Accepted => true,
                Phase::Rejected | Phase::Censored => false,
                Phase::Complete if at_least => elapsed >= watch.threshold,
                Phase::Complete => elapsed <= watch.threshold,
                _ => return Ok(None),
            };
            return Ok(Some((meter.integer(i64::from(holds))?, holds)));
        }
        let within = match phase {
            Phase::Complete if watch.strict => elapsed < watch.threshold,
            Phase::Complete => elapsed <= watch.threshold,
            Phase::Censored => false,
            _ => return Ok(None),
        };
        let hit = meter.integer(i64::from(within))?;
        Ok(Some((meter.sub(&hit, &watch.q)?, within)))
    }

    /// # Errors
    ///
    /// The check's stop record when exact arithmetic reaches a bound.
    #[implements("FR-204-AC-21")]
    fn event_outcome(
        &self,
        phase: &Phase,
        elapsed: u64,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<Option<bool>, ProbabilityDocumentError> {
        match self {
            Self::Elapsed(watch) if watch.event_at_least.is_some() => {
                Ok(self.reward(phase, elapsed, meter)?.map(|(_, holds)| holds))
            }
            Self::Steps(_) => Ok(self.reward(phase, elapsed, meter)?.map(|(_, holds)| holds)),
            _ => Ok(None),
        }
    }
}

/// A bounded operator `previous` holds, or `root` before its first position,
/// with its clock at `elapsed`: a pending one is decided once the clock is
/// past its window.
#[implements("FR-204-AC-21")]
fn bounded_at(
    previous: Phase,
    root: fsl_eval::probabilistic::TimedOperatorState,
    elapsed: u64,
) -> fsl_eval::probabilistic::TimedOperatorState {
    let mut operator = match previous {
        Phase::Bounded(operator) => operator,
        _ => root,
    };
    if operator.phase == fsl_eval::probabilistic::DeadlinePhase::Pending && elapsed > operator.upper
    {
        operator.phase = deadline_timeout(operator.kind);
    }
    operator.elapsed = elapsed.min(operator.upper);
    operator
}

fn read_truths(
    system: &ModelSystem<'_>,
    predicates: &[&filament_checked::model::probabilistic::CheckedPredicate],
    binding: Option<&filament_exact::ObjectReference>,
    state: &ModelSimState,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<bool>, ProbabilityDocumentError> {
    let readings = predicates
        .iter()
        .map(|predicate| (*predicate, binding))
        .collect::<Vec<_>>();
    system
        .state_predicates(state, &readings, &mut meter.ctx_mut())
        .map_err(|stop| expansion_stop(meter, stop))?
        .into_iter()
        .map(|reading| match reading {
            fsl_eval::simulation::model::PredicateReading::True => Ok(true),
            fsl_eval::simulation::model::PredicateReading::False => Ok(false),
            fsl_eval::simulation::model::PredicateReading::Undefined { .. }
            | fsl_eval::simulation::model::PredicateReading::Refused(_) => {
                Err(ProbabilityDocumentError::Unsupported)
            }
        })
        .collect()
}

fn deadline_read(
    kind: fsl_eval::probabilistic::DeadlineKind,
    phase: fsl_eval::probabilistic::DeadlinePhase,
    truths: &[bool],
    elapsed: u64,
    lower: u64,
) -> fsl_eval::probabilistic::DeadlinePhase {
    use fsl_eval::probabilistic::{DeadlineKind as Kind, DeadlinePhase as Phase};
    if phase != Phase::Pending {
        return phase;
    }
    match (kind, truths) {
        (Kind::Eventually, [target]) if elapsed >= lower && *target => Phase::Accept,
        (Kind::Always, [target]) if elapsed >= lower && !*target => Phase::Reject,
        (Kind::Until, [from, until]) => {
            if elapsed >= lower && *until {
                Phase::Accept
            } else if !*from {
                Phase::Reject
            } else {
                Phase::Pending
            }
        }
        _ => Phase::Pending,
    }
}

fn deadline_timeout(
    kind: fsl_eval::probabilistic::DeadlineKind,
) -> fsl_eval::probabilistic::DeadlinePhase {
    match kind {
        fsl_eval::probabilistic::DeadlineKind::Always => {
            fsl_eval::probabilistic::DeadlinePhase::Accept
        }
        fsl_eval::probabilistic::DeadlineKind::Eventually
        | fsl_eval::probabilistic::DeadlineKind::Until => {
            fsl_eval::probabilistic::DeadlinePhase::Reject
        }
    }
}

struct RegionState {
    timed: TimedState,
    elapsed: u64,
    phase: Phase,
    tail: DigitalTail,
    /// At a tie decision state (FR-204 "Ties under every scheduler"), the
    /// tied identities not yet applied that are still enabled; empty
    /// elsewhere.
    tied: Vec<fsl_eval::simulation::model::ScheduledIdentity>,
}

impl RegionState {
    /// A bounded copy of the state: its tied identities' values are copied
    /// under the check.
    ///
    /// # Errors
    ///
    /// The check's stop record when a copy reaches a bound.
    fn copy(&self, meter: &ProbabilityCheck<'_>) -> Result<Self, ProbabilityDocumentError> {
        Ok(Self {
            timed: self.timed.clone(),
            elapsed: self.elapsed,
            phase: self.phase.clone(),
            tail: self.tail,
            tied: copy_identities(self.tied.iter(), meter)?,
        })
    }
}

/// Bounded copies of `identities`, reserved before they are made.
///
/// # Errors
///
/// The check's stop record when a copy reaches a bound.
pub(super) fn copy_identities<'i>(
    identities: impl ExactSizeIterator<Item = &'i fsl_eval::simulation::model::ScheduledIdentity>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<fsl_eval::simulation::model::ScheduledIdentity>, ProbabilityDocumentError> {
    let mut copies = Vec::new();
    copies
        .try_reserve_exact(identities.len())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for identity in identities {
        copies.push(super::refutation::copy_scheduled(identity, meter)?);
    }
    Ok(copies)
}

#[implements("FR-204-AC-21")]
fn single_digital_initial_state(
    timed: &TimedSystem<'_, '_>,
    starts: Option<&[fsl_eval::simulation::model::TimedState]>,
    meter: &ProbabilityCheck<'_>,
) -> Result<fsl_eval::simulation::model::TimedState, ProbabilityDocumentError> {
    let mut initial = match starts {
        Some(states) => states.to_vec(),
        None => timed
            .initial(&meter.ctx())
            .map_err(|stop| expansion_stop(meter, stop))?,
    };
    if initial.len() != 1 {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    initial.pop().ok_or(ProbabilityDocumentError::Unsupported)
}

#[allow(
    clippy::too_many_arguments,
    reason = "timed certificate checks bind the subject and claim with independent scale, accounting, storage, and cancellation limits"
)]
#[implements("FR-204-AC-21")]
#[implements("FR-921-AC-16", "FR-924-AC-5")]
#[implements("FR-204-AC-31", "FR-204-AC-57")]
#[implements("FR-921-AC-29")]
fn enumerate_digital_deadline(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    binding: Option<&filament_exact::ObjectReference>,
    starts: Option<&[fsl_eval::simulation::model::TimedState]>,
    watch: &Watch<'_>,
    deadline: u64,
    key_scale: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    terminals: &mut BTreeMap<ProbabilityProductKey, (Rational, bool)>,
    activated: &mut BTreeSet<ProbabilityProductKey>,
    mut activation_roots: Option<
        &mut BTreeMap<ProbabilityProductKey, fsl_eval::simulation::model::TimedState>,
    >,
) -> Result<CheckerGraph, ProbabilityDocumentError> {
    // FR-204 "Form shapes": a window formula is decided over the region MDP
    // only.
    if matches!(watch, Watch::Residual { .. }) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let caps = place_caps(timed, key_scale)?;
    let state = single_digital_initial_state(timed, starts, meter)?;
    let (phase, elapsed) = match watch {
        Watch::Window(window) => window.first(system, binding, state.discrete(), meter)?,
        _ => watch.observe(
            system,
            binding,
            state.discrete(),
            watch.start(),
            0,
            deadline,
            false,
            meter,
        )?,
    };
    let first = RegionState {
        timed: state,
        elapsed,
        phase,
        tail: DigitalTail::Running,
        tied: Vec::new(),
    };
    let first_key = digital_key(
        system,
        timed,
        binding,
        &first,
        &caps,
        key_scale,
        deadline,
        Some(&mut window::Arithmetic {
            limits,
            meter,
            storage,
            cancel,
        }),
        meter,
    )?;
    reserve_storage(
        storage,
        first_key
            .as_bytes()
            .len()
            .saturating_add(std::mem::size_of::<(ProbabilityProductKey, RegionState)>()),
        limits,
    )?;
    let mut pending = VecDeque::from([first_key.clone()]);
    let mut reached = BTreeMap::from([(first_key.clone(), first)]);
    let mut states = BTreeMap::new();
    let mut scheduler_actions = BTreeMap::new();
    let mut edges = 0_u64;
    while let Some(key) = pending.pop_front() {
        charge_work(meter, cancel, 1)?;
        if let Some(cause) = cancel.tripped() {
            return Err(ProbabilityDocumentError::Cancelled(cause));
        }
        let current = reached
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?
            .copy(meter)?;
        if matches!(watch, Watch::Until(_) | Watch::Activation { .. })
            && current.phase == Phase::Reached
        {
            if let Some(roots) = activation_roots.as_deref_mut() {
                roots.insert(key.clone(), current.timed.clone());
            }
        }
        if let (Watch::Window(window), Phase::Window(keyed)) = (watch, &current.phase) {
            if window::activated(keyed) {
                activated.insert(key.clone());
            }
            // FR-920: a decided window state is terminal with its payoff; an
            // open one keeps its time-lock value for the lock pre-pass.
            {
                if window::undefined_payoff(
                    keyed,
                    &mut window::Arithmetic {
                        limits,
                        meter,
                        storage,
                        cancel,
                    },
                )? {
                    // No value: the item reads an undefined fraction here, which
                    // only the undefined-path replay accepts.
                    window.undefined.borrow_mut().insert(key.clone());
                    insert_checker_state(
                        key,
                        CheckerState {
                            terminal: Some(false),
                            choices: Vec::new(),
                        },
                        &mut states,
                        storage,
                        limits,
                    )?;
                    continue;
                }
            }
            if let Some((value, accepting)) = window::settled(
                keyed,
                &mut window::Arithmetic {
                    limits,
                    meter,
                    storage,
                    cancel,
                },
            )? {
                terminals.insert(key.clone(), (value, accepting));
                insert_checker_state(
                    key,
                    CheckerState {
                        terminal: Some(accepting),
                        choices: Vec::new(),
                    },
                    &mut states,
                    storage,
                    limits,
                )?;
                continue;
            }
            // The value may be undefined (a window of total weight 0 at its
            // end), which refuses the item only if this state is locked.
            window.open.borrow_mut().insert(
                key.clone(),
                window::open_payoff(
                    keyed,
                    &mut window::Arithmetic {
                        limits,
                        meter,
                        storage,
                        cancel,
                    },
                )?,
            );
        }
        if matches!(
            current.phase,
            Phase::Active | Phase::Complete | Phase::Censored
        ) {
            activated.insert(key.clone());
        }
        if matches!(&current.phase, Phase::Window(keyed) if window::activated(keyed)) {
            activated.insert(key.clone());
        }
        if let Some(value) = phase_value(&current.phase) {
            insert_checker_state(
                key,
                CheckerState {
                    terminal: Some(value),
                    choices: Vec::new(),
                },
                &mut states,
                storage,
                limits,
            )?;
            continue;
        }
        match current.phase.clone() {
            Phase::Accepted => {
                insert_checker_state(
                    key,
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                    &mut states,
                    storage,
                    limits,
                )?;
                continue;
            }
            Phase::Rejected => {
                insert_checker_state(
                    key,
                    CheckerState {
                        terminal: Some(false),
                        choices: Vec::new(),
                    },
                    &mut states,
                    storage,
                    limits,
                )?;
                continue;
            }
            Phase::Complete
            | Phase::Censored
            | Phase::StepsComplete(_)
            | Phase::StepsCensored(_) => {
                if let Some(reward) = watch.reward(&current.phase, current.elapsed, meter)? {
                    terminals.insert(key.clone(), reward);
                }
                insert_checker_state(
                    key,
                    CheckerState {
                        terminal: Some(
                            watch
                                .event_outcome(&current.phase, current.elapsed, meter)?
                                .unwrap_or(false),
                        ),
                        choices: Vec::new(),
                    },
                    &mut states,
                    storage,
                    limits,
                )?;
                continue;
            }
            Phase::Pending
            | Phase::Unmeasured
            | Phase::Reached
            | Phase::Passed
            | Phase::Inactive
            | Phase::Active
            | Phase::StepsInactive
            | Phase::StepsActive(_)
            | Phase::Bounded(_)
            | Phase::Residual(_)
            | Phase::Window(_) => {}
        }
        if !current.tied.is_empty() {
            let (picks, admitted_edges) = digital_tie_choices(DigitalTieChoicesRequest {
                system,
                timed,
                claim,
                watch,
                binding,
                current: &current,
                caps: &caps,
                scale: key_scale,
                deadline,
                limits,
                cancel,
                meter,
                storage,
                reached: &mut reached,
                pending: &mut pending,
                key_of: &|state, work| {
                    digital_key(
                        system,
                        timed,
                        binding,
                        state,
                        &caps,
                        key_scale,
                        deadline,
                        Some(&mut *work),
                        meter,
                    )
                },
            })?;
            edges = edges.saturating_add(admitted_edges);
            if picks.is_empty() {
                return Err(ProbabilityDocumentError::Malformed);
            }
            let (identities, choices): (Vec<_>, Vec<_>) = picks.into_iter().unzip();
            if matches!(watch, Watch::Window(_)) {
                let actions = identities
                    .iter()
                    .map(|identity| identity_action(system, identity).map(|action| vec![action]))
                    .collect::<Result<Vec<_>, _>>()?;
                scheduler_actions.insert(key.clone(), actions);
            }
            insert_checker_state(
                key,
                CheckerState {
                    terminal: choices.is_empty().then(|| locked_terminal(&current.phase)),
                    choices,
                },
                &mut states,
                storage,
                limits,
            )?;
            continue;
        }
        if current.tail != DigitalTail::Running {
            let mut choices = Vec::new();
            if let Some((target, delayed)) = digital_idle_delay(
                system,
                timed,
                watch,
                binding,
                &current,
                &caps,
                key_scale,
                deadline,
                &mut window::Arithmetic {
                    limits,
                    meter,
                    storage,
                    cancel,
                },
            )? {
                admit_region_state(
                    target.clone(),
                    delayed,
                    &mut reached,
                    &mut pending,
                    limits,
                    storage,
                )?;
                choices.push(vec![ProbabilityEdge {
                    target,
                    probability: meter.integer(1)?,
                }]);
                edges = edges.saturating_add(1);
            }
            if current.tail == DigitalTail::IdleDelayed {
                let mut observed = current.copy(meter)?;
                observed.tail = DigitalTail::IdleReady;
                (observed.phase, observed.elapsed) = watch.idle_observation(
                    system,
                    binding,
                    observed.timed.discrete(),
                    current.phase.clone(),
                    current.elapsed,
                    deadline,
                    meter,
                )?;
                let target = digital_key(
                    system,
                    timed,
                    binding,
                    &observed,
                    &caps,
                    key_scale,
                    deadline,
                    Some(&mut window::Arithmetic {
                        limits,
                        meter,
                        storage,
                        cancel,
                    }),
                    meter,
                )?;
                admit_region_state(
                    target.clone(),
                    observed,
                    &mut reached,
                    &mut pending,
                    limits,
                    storage,
                )?;
                choices.push(vec![ProbabilityEdge {
                    target,
                    probability: meter.integer(1)?,
                }]);
                edges = edges.saturating_add(1);
            }
            insert_checker_state(
                key,
                CheckerState {
                    terminal: None,
                    choices,
                },
                &mut states,
                storage,
                limits,
            )?;
            continue;
        }
        let actions = digital_actions(system, &current.timed, claim, meter)?;
        let enabled = digital_enabled_actions(system, timed, &current.timed, claim, meter)?;
        if matches!(
            claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        ) {
            let run = WorkloadRun {
                meter,
                system,
                timed,
                claim,
                watch,
                binding,
                caps: &caps,
                scale: key_scale,
                deadline,
                limits,
                cancel,
            };
            let (choices, actions) = digital_workload_choices(
                &run,
                &current,
                &enabled,
                meter,
                storage,
                &mut reached,
                &mut pending,
            )?;
            if actions.iter().any(|aliases| !aliases.is_empty()) {
                scheduler_actions.insert(key.clone(), actions);
            }
            edges = edges.saturating_add(
                choices
                    .iter()
                    .map(|choice| u64::try_from(choice.len()).unwrap_or(u64::MAX))
                    .fold(0_u64, u64::saturating_add),
            );
            if edges > u64::try_from(limits.edges).unwrap_or(u64::MAX) {
                return Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::Edges,
                    bound: u64::try_from(limits.edges).unwrap_or(u64::MAX),
                    actual: edges,
                });
            }
            if choices.is_empty() && current.phase == Phase::Active {
                return Err(ProbabilityDocumentError::Unsupported);
            }
            if let (true, Phase::Window(keyed)) = (choices.is_empty(), &current.phase) {
                // A time-lock: no step and no delay. FR-920 reads it from the
                // state's own window clock and monitor.
                let (value, accepting) = window::locked_value(
                    keyed,
                    &mut window::Arithmetic {
                        limits,
                        meter,
                        storage,
                        cancel,
                    },
                )?;
                terminals.insert(key.clone(), (value, accepting));
                insert_checker_state(
                    key,
                    CheckerState {
                        terminal: Some(accepting),
                        choices,
                    },
                    &mut states,
                    storage,
                    limits,
                )?;
                continue;
            }
            insert_checker_state(
                key,
                CheckerState {
                    terminal: choices.is_empty().then(|| locked_terminal(&current.phase)),
                    choices,
                },
                &mut states,
                storage,
                limits,
            )?;
            continue;
        }
        let delta = rational_units(1, key_scale, meter)?;

        let can_delay = timed
            .delay(&current.timed, &delta, &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?
            .is_some();
        let mut given_draws = Vec::with_capacity(actions.len());
        for action in &actions {
            given_draws.push(match discrete_delay(system, &action.identity.operation) {
                Some(support) => Some(digital_given_draws(
                    system, timed, claim, watch, binding, &current, action, support, &caps,
                    key_scale, deadline, cancel, meter,
                )?),
                None => None,
            });
        }
        let racing = given_draws
            .iter()
            .filter(|draws| draws.as_ref().is_some_and(|draws| !draws.is_empty()))
            .count();
        let mut race = None;
        // The identity that names the race's one choice: its first racer.
        let mut first_racer = None;
        let mut given_choices = Vec::with_capacity(actions.len());
        if racing > 1 {
            given_choices.extend(
                given_draws
                    .iter()
                    .map(|draws| draws.as_ref().map(|_| Vec::new())),
            );
            let mut racers: Vec<GivenRacer<'_>> = Vec::new();
            racers
                .try_reserve_exact(racing)
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            for (action, draws) in actions.iter().zip(given_draws) {
                if let Some(draws) = draws.filter(|draws| !draws.is_empty()) {
                    racers.push((&action.identity, draws));
                }
            }
            let (choice, admitted_edges) =
                digital_conditioned_race(DigitalConditionedRaceRequest {
                    positive_targets: None,
                    system,
                    timed,
                    claim,
                    watch,
                    binding,
                    racers: &racers,
                    caps: &caps,
                    scale: key_scale,
                    deadline,
                    limits,
                    cancel,
                    meter,
                    storage,
                    reached: &mut reached,
                    pending: &mut pending,
                    key_of: &|state, work| {
                        digital_key(
                            system,
                            timed,
                            binding,
                            state,
                            &caps,
                            key_scale,
                            deadline,
                            Some(&mut *work),
                            meter,
                        )
                    },
                })?;
            edges = edges.saturating_add(admitted_edges);
            first_racer = racers
                .first()
                .map(|(identity, _)| super::refutation::copy_scheduled(identity, meter))
                .transpose()?;
            race = Some(choice);
        } else {
            for (action, draws) in actions.iter().zip(given_draws) {
                let Some(draws) = draws else {
                    given_choices.push(None);
                    continue;
                };
                let (choice, admitted_edges) =
                    digital_discrete_delay_choice(DigitalDiscreteDelayChoiceRequest {
                        system,
                        timed,
                        claim,
                        watch,
                        binding,
                        action,
                        outcomes: draws,
                        caps: &caps,
                        scale: key_scale,
                        deadline,
                        limits,
                        cancel,
                        meter,
                        storage,
                        reached: &mut reached,
                        pending: &mut pending,
                    })?;
                edges = edges.saturating_add(admitted_edges);
                given_choices.push(Some(choice));
            }
        }
        let given_actions = given_choices
            .iter()
            .filter(|choice| {
                choice
                    .as_ref()
                    .is_some_and(|rows| rows.iter().any(|(_, edges)| !edges.is_empty()))
            })
            .count()
            + usize::from(race.as_ref().is_some_and(|choice| !choice.is_empty()));
        let has_free_action = enabled
            .iter()
            .any(|action| discrete_delay(system, &action.identity.operation).is_none());
        // A time-locked window state is valued below, from its own clock and
        // monitor.
        let window_state = matches!(current.phase, Phase::Window(_));
        if given_actions == 0 && !has_free_action && !can_delay && !window_state {
            if current.phase == Phase::Active {
                // A time-lock under a running measure has no specified reward.
                return Err(ProbabilityDocumentError::Unsupported);
            }
            insert_checker_state(
                key,
                CheckerState {
                    terminal: Some(locked_terminal(&current.phase)),
                    choices: Vec::new(),
                },
                &mut states,
                storage,
                limits,
            )?;
            continue;
        }
        let mut choices = Vec::new();
        // The action a witness names each of `choices` by.
        let mut named = Vec::new();
        if let (Some(identity), Some(choice)) =
            (first_racer, race.filter(|choice| !choice.is_empty()))
        {
            named.push(Named::Fire(identity));
            choices.push(choice);
        }
        if given_actions == 0 {
            for (time, choice) in digital_time_choices(
                system,
                timed,
                watch,
                binding,
                &current,
                &caps,
                key_scale,
                deadline,
                limits,
                cancel,
                meter,
                storage,
                &mut reached,
                &mut pending,
                true,
            )? {
                edges = edges.saturating_add(1);
                named.push(Named::Time(time));
                choices.push(choice);
            }
        }
        let clocked_steps = timed
            .steps(&current.timed, &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?;
        for (action, given_choice) in actions.into_iter().zip(given_choices) {
            charge_work(meter, cancel, 1)?;
            if let Some(rows) = given_choice {
                for (identity, row) in rows {
                    if !row.is_empty() {
                        named.push(Named::Fire(identity));
                        choices.push(row);
                    }
                }
                continue;
            }
            let mut choice: Vec<ProbabilityEdge> = Vec::new();
            let mut enabled = true;
            for draw in action.draws {
                if draw.successors.len() != 1 {
                    return Err(ProbabilityDocumentError::Unsupported);
                }
                let (transition, discrete_post) = &draw.successors[0];
                let Some((_, timed_post)) =
                    matching_step(system, &clocked_steps, transition, discrete_post, meter)?
                else {
                    enabled = false;
                    break;
                };
                let clocks = reached_clocks(watch, timed_post, &caps, key_scale, meter)?;
                let post = TimedState::new(
                    timed_post.discrete().clone(),
                    ClockValuation::new(clocks, meter.bounds(), meter.storage())
                        .map_err(|stop| meter.stop_error(stop))?,
                );
                // A window measure weighs the step by its own reward.
                let (phase, elapsed) = if window_state {
                    watch.fire(
                        system,
                        binding,
                        post.discrete(),
                        current.phase.clone(),
                        current.elapsed,
                        deadline,
                        &draw.rewards,
                        meter,
                    )?
                } else {
                    watch.observe(
                        system,
                        binding,
                        post.discrete(),
                        current.phase.clone(),
                        current.elapsed,
                        deadline,
                        true,
                        meter,
                    )?
                };
                let reached_state = RegionState {
                    timed: post,
                    elapsed,
                    phase,
                    tail: DigitalTail::Running,
                    tied: Vec::new(),
                };
                let target = digital_key(
                    system,
                    timed,
                    binding,
                    &reached_state,
                    &caps,
                    key_scale,
                    deadline,
                    Some(&mut window::Arithmetic {
                        limits,
                        meter,
                        storage,
                        cancel,
                    }),
                    meter,
                )?;
                admit_region_state(
                    target.clone(),
                    reached_state,
                    &mut reached,
                    &mut pending,
                    limits,
                    storage,
                )?;
                if let Some(edge) = choice.iter_mut().find(|edge| edge.target == target) {
                    edge.probability = meter.add(&edge.probability, &draw.probability)?;
                } else {
                    choice.push(ProbabilityEdge {
                        target,
                        probability: meter.copy(&draw.probability)?,
                    });
                }
                edges = edges.saturating_add(1);
                charge_work(meter, cancel, 1)?;
            }
            if enabled && !choice.is_empty() {
                named.push(Named::Fire(super::refutation::copy_scheduled(
                    &action.identity,
                    meter,
                )?));
                choices.push(choice);
            }
        }
        if edges > u64::try_from(limits.edges).unwrap_or(u64::MAX) {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::Edges,
                bound: u64::try_from(limits.edges).unwrap_or(u64::MAX),
                actual: edges,
            });
        }
        if choices.is_empty() && current.phase == Phase::Active {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        let mut terminal = choices.is_empty().then(|| locked_terminal(&current.phase));
        if let (true, Phase::Window(keyed)) = (choices.is_empty(), &current.phase) {
            // A time-lock: no step and no delay, as under a workload.
            let (value, accepting) = window::locked_value(
                keyed,
                &mut window::Arithmetic {
                    limits,
                    meter,
                    storage,
                    cancel,
                },
            )?;
            terminals.insert(key.clone(), (value, accepting));
            terminal = Some(accepting);
        }
        if window_state && !choices.is_empty() {
            let actions = named
                .into_iter()
                .map(|named| named.action(system).map(|action| vec![action]))
                .collect::<Result<Vec<_>, _>>()?;
            scheduler_actions.insert(key.clone(), actions);
        }
        insert_checker_state(
            key,
            CheckerState { terminal, choices },
            &mut states,
            storage,
            limits,
        )?;
    }
    Ok(CheckerGraph {
        initial_states: vec![first_key.clone()],
        initial: first_key,
        states,
        scheduler_actions,
        actions_by_state: None,
    })
}

/// Rebuild the digital workload prefix up to the first `on each` activation.
/// The returned graph remains cyclic where activation may never occur; its
/// exact reachability rows therefore retain the nonactivation probability.
#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
#[implements("FR-204-AC-57")]
pub(super) fn activation_prefix(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    initial: fsl_eval::simulation::model::TimedState,
    key_binding: &filament_exact::ObjectReference,
    references: Vec<filament_exact::ObjectReference>,
    scale: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
) -> Result<
    (
        CheckerGraph,
        BTreeMap<ProbabilityProductKey, fsl_eval::simulation::model::TimedState>,
    ),
    ProbabilityDocumentError,
> {
    if !matches!(claim.scheduler(), ProbScheduler::Workload(_)) || !claim.fairness().is_empty() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let mut roots = BTreeMap::new();
    let mut graph = enumerate_digital_deadline(
        system,
        timed,
        claim,
        Some(key_binding),
        Some(std::slice::from_ref(&initial)),
        &Watch::Activation {
            guard: claim.activation().guard(),
            references,
        },
        0,
        scale,
        limits,
        cancel,
        meter,
        storage,
        &mut BTreeMap::new(),
        &mut BTreeSet::new(),
        Some(&mut roots),
    )?;
    // FR-196: the instance is the key's instance member, not its binding.
    let on_each_alone = claim.activation().is_each() && claim.over().is_none();
    if on_each_alone {
        // The first state at which the guard holds is the activation root, active;
        // every state before it is waiting.
        let activating = roots.keys().cloned().collect::<BTreeSet<_>>();
        let rekey = |key: &ProbabilityProductKey| {
            window::instance_window_key(key, key_binding, activating.contains(key))
        };
        window::rekey_graph(&mut graph, &rekey)?;
        roots = roots
            .into_iter()
            .map(|(key, start)| Ok((rekey(&key)?, start)))
            .collect::<Result<_, ProbabilityDocumentError>>()?;
    }
    Ok((graph, roots))
}

/// Rebuild and verify FR-196's reset process for the activated timed-window
/// products. Inner values are supplied only after their FR-921 documents have
/// been checked independently; all pre-activation choices remain in this
/// single checker graph.
#[allow(
    clippy::too_many_arguments,
    reason = "each parameter is a distinct input of this one call; a bundling struct would only rename them"
)]
#[implements("FR-196-AC-16", "FR-204-AC-57")]
pub(super) fn check_window_reset(
    mut graph: CheckerGraph,
    activation_values: &BTreeMap<ProbabilityProductKey, Rational>,
    certified_value: Option<&Rational>,
    value_rows: &[ExactProbabilityValue],
    policy_rows: &BTreeMap<ProbabilityProductKey, (u32, Vec<u8>)>,
    ranks: &BTreeMap<ProbabilityProductKey, u64>,
    objective: ProbabilityObjective,
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
) -> Result<Option<Rational>, ProbabilityDocumentError> {
    let active = graph
        .states
        .iter()
        .filter_map(|(key, state)| (state.terminal == Some(true)).then_some(key.clone()))
        .collect::<BTreeSet<_>>();
    if active != activation_values.keys().cloned().collect::<BTreeSet<_>>() {
        return Err(ProbabilityDocumentError::Malformed);
    }
    if active.is_empty() {
        if certified_value.is_some()
            || !value_rows.is_empty()
            || !policy_rows.is_empty()
            || !ranks.is_empty()
        {
            return Err(ProbabilityDocumentError::Malformed);
        }
        return Ok(None);
    }

    // Every graph pass of the reset check charges the item's meter (FR-203):
    // the reaches-activation fixpoint rescans the graph once per round.
    let edge_count = graph
        .states
        .values()
        .map(|state| state.choices.iter().map(Vec::len).sum::<usize>())
        .sum::<usize>();
    let mut work = super::super::GraphWork::metered(meter);
    let mut reaches_activation = active.clone();
    loop {
        work.charge(cancel, edge_count.saturating_add(graph.states.len()))
            .map_err(|error| window::graph_failure(&mut work, error))?;
        let mut changed = false;
        for (key, state) in &graph.states {
            poll(cancel)?;
            if reaches_activation.contains(key) {
                continue;
            }
            if state.choices.iter().any(|choice| {
                choice.iter().any(|edge| {
                    is_positive(&edge.probability) && reaches_activation.contains(&edge.target)
                })
            }) {
                reaches_activation.insert(key.clone());
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    let dead = graph
        .states
        .keys()
        .filter(|key| !active.contains(*key) && !reaches_activation.contains(*key))
        .cloned()
        .collect::<BTreeSet<_>>();
    for key in &dead {
        graph.states.insert(
            key.clone(),
            CheckerState {
                terminal: None,
                choices: vec![vec![ProbabilityEdge {
                    target: graph.initial.clone(),
                    probability: meter.integer(1)?,
                }]],
            },
        );
    }
    let waiting_components = match end_components(
        &graph,
        cancel,
        None,
        super::super::ComponentKind::Closed,
        &mut work,
    ) {
        Ok(components) => components,
        Err(error) => return Err(window::graph_failure(&mut work, error)),
    };
    let mut reset_choices = BTreeMap::new();
    for component in waiting_components {
        for key in component {
            if active.contains(&key) || dead.contains(&key) {
                continue;
            }
            let state = graph
                .states
                .get_mut(&key)
                .ok_or(ProbabilityDocumentError::Malformed)?;
            let choice = u32::try_from(state.choices.len())
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            state.choices.push(vec![ProbabilityEdge {
                target: graph.initial.clone(),
                probability: meter.integer(1)?,
            }]);
            reset_choices.insert(key, choice);
        }
    }

    let mut values = BTreeMap::new();
    for row in value_rows {
        if values
            .insert(row.state.clone(), meter.copy(&row.value)?)
            .is_some()
        {
            return Err(ProbabilityDocumentError::Malformed);
        }
    }
    if values.keys().ne(graph.states.keys())
        || policy_rows.keys().ne(graph
            .states
            .iter()
            .filter_map(|(key, state)| state.terminal.is_none().then_some(key)))
        || ranks.keys().ne(graph
            .states
            .iter()
            .filter_map(|(key, state)| state.terminal.is_none().then_some(key)))
    {
        return Err(ProbabilityDocumentError::Malformed);
    }
    for (key, expected) in activation_values {
        if values.get(key) != Some(expected)
            || is_negative(expected)
            || meter.gt(expected, &meter.integer(1)?)?
        {
            return Err(ProbabilityDocumentError::Malformed);
        }
    }
    let initial_value = values
        .get(&graph.initial)
        .ok_or(ProbabilityDocumentError::Malformed)?;
    if certified_value != Some(initial_value) {
        return Err(ProbabilityDocumentError::Malformed);
    }

    for (key, state) in &graph.states {
        poll(cancel)?;
        let Some(value) = values.get(key) else {
            return Err(ProbabilityDocumentError::Malformed);
        };
        if state.terminal.is_some() {
            continue;
        }
        if state.choices.is_empty() {
            return Err(ProbabilityDocumentError::Malformed);
        }
        let (choice_index, action_bytes) = policy_rows
            .get(key)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let choice_index =
            usize::try_from(*choice_index).map_err(|_| ProbabilityDocumentError::Malformed)?;
        let selected = state
            .choices
            .get(choice_index)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let action = crate::ProductAction::parse(action_bytes, meter.bounds(), meter.storage())
            .map_err(|stop| meter.stop_error(stop))?
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        let is_reset = dead.contains(key)
            || reset_choices
                .get(key)
                .is_some_and(|choice| usize::try_from(*choice).ok() == Some(choice_index));
        if matches!(action, crate::ProductAction::Reset) != is_reset {
            return Err(ProbabilityDocumentError::Malformed);
        }
        let current_rank = ranks.get(key).copied().unwrap_or(0);
        let progresses = selected.iter().any(|edge| {
            if !is_positive(&edge.probability) {
                return false;
            }
            if graph
                .states
                .get(&edge.target)
                .is_some_and(|target| target.terminal.is_some())
            {
                return current_rank > 0;
            }
            ranks
                .get(&edge.target)
                .is_some_and(|rank| *rank < current_rank)
        });
        if current_rank == 0 || !progresses {
            return Err(ProbabilityDocumentError::Malformed);
        }
        for (index, choice) in state.choices.iter().enumerate() {
            let mut expected = meter.integer(0)?;
            for edge in choice {
                let successor = values
                    .get(&edge.target)
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let weighted = super::arithmetic(
                    filament_exact::RationalArithmetic::Multiply(&edge.probability, successor),
                    meter,
                    cancel,
                )?;
                expected = super::arithmetic(
                    filament_exact::RationalArithmetic::Add(&expected, &weighted),
                    meter,
                    cancel,
                )?;
            }
            let valid = match objective {
                ProbabilityObjective::Minimum | ProbabilityObjective::WorkloadMinimum => {
                    meter.le(value, &expected)?
                }
                ProbabilityObjective::Maximum | ProbabilityObjective::WorkloadMaximum => {
                    meter.ge(value, &expected)?
                }
                ProbabilityObjective::Workload => {
                    return Err(ProbabilityDocumentError::Unsupported)
                }
            };
            if !valid || (index == choice_index && value != &expected) {
                return Err(ProbabilityDocumentError::Malformed);
            }
        }
    }
    Ok(Some(meter.copy(initial_value)?))
}

#[allow(
    clippy::too_many_arguments,
    reason = "timed certificate checks bind the subject and claim with independent scale, accounting, storage, and cancellation limits"
)]
#[implements("FR-204-AC-21", "FR-922-AC-10")]
#[implements("FR-204-AC-47")]
#[implements("FR-204-AC-9", "FR-204-AC-11")]
fn enumerate_region_deadline(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    binding: Option<&filament_exact::ObjectReference>,
    watch: &Watch<'_>,
    deadline: u64,
    key_scale: u64,
    scale: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    terminals: &mut BTreeMap<ProbabilityProductKey, (Rational, bool)>,
    activated: &mut BTreeSet<ProbabilityProductKey>,
    tail_maximises: bool,
) -> Result<CheckerGraph, ProbabilityDocumentError> {
    // An elapsed or steps measure over a region has no product to check: the
    // symbolic elapsed route decides the quantile, and the event and the steps
    // forms settle `not_yet` (FR-204 "Pending QSL-3683").
    if matches!(watch, Watch::Elapsed(_) | Watch::Steps(_)) {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let (base_scale, subdivisions) = region_scale_parts(timed, claim, scale)?;
    let caps = place_caps(timed, key_scale)?;
    let mut initial = timed
        .initial(&meter.ctx())
        .map_err(|stop| expansion_stop(meter, stop))?;
    if initial.len() != 1 {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let state = initial.pop().ok_or(ProbabilityDocumentError::Unsupported)?;
    let (phase, elapsed) = watch.observe(
        system,
        binding,
        state.discrete(),
        watch.start(),
        0,
        deadline,
        false,
        meter,
    )?;
    let first = RegionState {
        timed: state,
        elapsed,
        phase,
        tail: DigitalTail::Running,
        tied: Vec::new(),
    };
    let first_key = region_key(
        system,
        timed,
        watch.clause(),
        binding,
        &first,
        &caps,
        base_scale,
        subdivisions,
        key_scale,
        deadline,
        meter,
    )?;
    reserve_storage(
        storage,
        first_key
            .as_bytes()
            .len()
            .saturating_add(std::mem::size_of::<(ProbabilityProductKey, RegionState)>()),
        limits,
    )?;
    let mut pending = VecDeque::from([first_key.clone()]);
    let mut reached = BTreeMap::from([(first_key.clone(), first)]);
    let mut states = BTreeMap::new();
    let mut scheduler_actions = BTreeMap::new();
    let mut edges = 0_u64;
    // FR-196 item 6: the states every tail search counted, on top of the
    // product's own.
    let mut tail_states = 0_u64;
    while let Some(key) = pending.pop_front() {
        charge_work(meter, cancel, 1)?;
        if let Some(cause) = cancel.tripped() {
            return Err(ProbabilityDocumentError::Cancelled(cause));
        }
        let current = reached
            .get(&key)
            .ok_or(ProbabilityDocumentError::Malformed)?
            .copy(meter)?;
        // A window state's tail entry is decided by the checker's own tail
        // search over the key (FR-196 items 2 to 6), never a stated value.
        if current.tail == DigitalTail::IdleEntry && matches!(watch, Watch::Residual { .. }) {
            let product = u64::try_from(reached.len()).unwrap_or(u64::MAX);
            let bound = u64::try_from(limits.states).unwrap_or(u64::MAX);
            let room = bound.saturating_sub(product.saturating_add(tail_states));
            let value = match window_tail_value(
                system,
                watch,
                binding,
                &current,
                &caps,
                tail_maximises,
                key_scale,
                room,
                meter,
            )? {
                residual::TailEnd::Value {
                    accepts, states, ..
                } => {
                    tail_states = tail_states.saturating_add(states);
                    accepts
                }
                residual::TailEnd::OverLimit { states } => {
                    return Err(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::States,
                        bound,
                        actual: product.saturating_add(tail_states).saturating_add(states),
                    });
                }
            };
            insert_checker_state(
                key,
                CheckerState {
                    terminal: Some(value),
                    choices: Vec::new(),
                },
                &mut states,
                storage,
                limits,
            )?;
            continue;
        }
        // A tail-entry state is decided: its value is the checker's own
        // table reading of the key (FR-196-AC-22), never a stated value.
        if current.tail == DigitalTail::IdleEntry {
            let value = tail_entry_value(
                system,
                watch,
                binding,
                &current,
                deadline,
                tail_maximises,
                meter,
            )?
            .ok_or(ProbabilityDocumentError::Malformed)?;
            insert_checker_state(
                key,
                CheckerState {
                    terminal: Some(value),
                    choices: Vec::new(),
                },
                &mut states,
                storage,
                limits,
            )?;
            continue;
        }
        if let Some(value) = phase_value(&current.phase) {
            insert_checker_state(
                key,
                CheckerState {
                    terminal: Some(value),
                    choices: Vec::new(),
                },
                &mut states,
                storage,
                limits,
            )?;
            continue;
        }
        match current.phase.clone() {
            Phase::Accepted => {
                insert_checker_state(
                    key,
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                    &mut states,
                    storage,
                    limits,
                )?;
                continue;
            }
            Phase::Rejected => {
                insert_checker_state(
                    key,
                    CheckerState {
                        terminal: Some(false),
                        choices: Vec::new(),
                    },
                    &mut states,
                    storage,
                    limits,
                )?;
                continue;
            }
            Phase::Complete
            | Phase::Censored
            | Phase::StepsComplete(_)
            | Phase::StepsCensored(_) => {
                activated.insert(key.clone());
                if let Some(reward) = watch.reward(&current.phase, current.elapsed, meter)? {
                    terminals.insert(key.clone(), reward);
                }
                insert_checker_state(
                    key,
                    CheckerState {
                        terminal: Some(
                            watch
                                .event_outcome(&current.phase, current.elapsed, meter)?
                                .unwrap_or(false),
                        ),
                        choices: Vec::new(),
                    },
                    &mut states,
                    storage,
                    limits,
                )?;
                continue;
            }
            // A time-window measure is decided on the digital route only.
            Phase::Window(_) => return Err(ProbabilityDocumentError::Unsupported),
            Phase::Pending
            | Phase::Unmeasured
            | Phase::Reached
            | Phase::Passed
            | Phase::Inactive
            | Phase::Active
            | Phase::StepsInactive
            | Phase::StepsActive(_)
            | Phase::Bounded(_)
            | Phase::Residual(_) => {
                if current.phase == Phase::Active {
                    activated.insert(key.clone());
                }
            }
        }
        if !current.tied.is_empty() {
            let (picks, admitted_edges) = digital_tie_choices(DigitalTieChoicesRequest {
                system,
                timed,
                claim,
                watch,
                binding,
                current: &current,
                caps: &caps,
                scale: key_scale,
                deadline,
                limits,
                cancel,
                meter,
                storage,
                reached: &mut reached,
                pending: &mut pending,
                key_of: &|state, _work| {
                    region_key(
                        system,
                        timed,
                        watch.clause(),
                        binding,
                        state,
                        &caps,
                        base_scale,
                        subdivisions,
                        key_scale,
                        deadline,
                        meter,
                    )
                },
            })?;
            edges = edges.saturating_add(admitted_edges);
            if picks.is_empty() {
                return Err(ProbabilityDocumentError::Malformed);
            }
            let (identities, choices): (Vec<_>, Vec<_>) = picks.into_iter().unzip();
            let aliases = identities
                .iter()
                .map(|identity| identity_action(system, identity).map(|action| vec![action]))
                .collect::<Result<Vec<_>, _>>()?;
            scheduler_actions.insert(key.clone(), aliases);
            insert_checker_state(
                key,
                CheckerState {
                    terminal: None,
                    choices,
                },
                &mut states,
                storage,
                limits,
            )?;
            continue;
        }
        // Mixed rows are rebuilt from symbolic classes before the legacy
        // all-given expansion, which has no free-delay assignments.
        let mixed_actions = system
            .actions(current.timed.discrete(), &mut meter.ctx_mut())
            .map_err(|stop| expansion_stop(meter, stop))?
            .map_err(|_| ProbabilityDocumentError::Unsupported)?;
        let has_given = mixed_actions
            .iter()
            .any(|action| discrete_delay(system, &action.identity.operation).is_some());
        let has_free = mixed_actions
            .iter()
            .any(|action| discrete_delay(system, &action.identity.operation).is_none());
        if has_free
            && (has_given
                || matches!(
                    claim.scheduler(),
                    filament_checked::model::probabilistic::ProbScheduler::Workload(_)
                ))
        {
            admit_workload(system, claim, &mixed_actions)?;
            let race = class_race::Race {
                run: WorkloadRun {
                    meter,
                    system,
                    timed,
                    claim,
                    watch,
                    binding,
                    caps: &caps,
                    scale: key_scale,
                    deadline,
                    limits,
                    cancel,
                },
                base: base_scale,
                subdivisions,
            };
            let (choices, actions) = race.choices(
                &current,
                &mixed_actions,
                meter,
                storage,
                &mut reached,
                &mut pending,
            )?;
            edges = edges.saturating_add(
                choices
                    .iter()
                    .map(|choice| choice.len() as u64)
                    .sum::<u64>(),
            );
            if edges > limits.edges as u64 {
                return Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::Edges,
                    bound: limits.edges as u64,
                    actual: edges,
                });
            }
            if !choices.is_empty() {
                if !actions.is_empty() {
                    scheduler_actions.insert(key.clone(), actions);
                }
                insert_checker_state(
                    key,
                    CheckerState {
                        terminal: None,
                        choices,
                    },
                    &mut states,
                    storage,
                    limits,
                )?;
                continue;
            }
        }
        // A race over given draws, when some enabled operation draws one; an
        // operation with a free delay is read by the region delay below. A
        // clock-disabled identity can become enabled at its drawn delay, so
        // data-enabled identities are enumerated here and their clocks checked
        // after delaying in region_given_race.
        let given_actions = {
            let actions = system
                .actions(current.timed.discrete(), &mut meter.ctx_mut())
                .map_err(|stop| expansion_stop(meter, stop))?
                .map_err(|_| ProbabilityDocumentError::Unsupported)?;
            admit_workload(system, claim, &actions)?;
            let given = actions
                .into_iter()
                .filter(|action| discrete_delay(system, &action.identity.operation).is_some())
                .collect::<Vec<_>>();
            (!given.is_empty()).then_some(given)
        };
        if let Some(actions) = given_actions {
            let mut given = Vec::new();
            given
                .try_reserve_exact(actions.len())
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            given.extend(actions.iter());
            let race = region_given_race(RegionGivenRaceRequest {
                system,
                timed,
                claim,
                watch,
                binding,
                current: &current,
                actions: &given,
                caps: &caps,
                base_scale,
                subdivisions,
                scale: key_scale,
                deadline,
                limits,
                cancel,
                meter,
                storage,
                reached: &mut reached,
                pending: &mut pending,
            })?;
            let mut choices = Vec::new();
            if let Some(race) = race.filter(|choice| !choice.is_empty()) {
                edges = edges.saturating_add(race.len() as u64);
                choices.push(race);
            } else if let Some((delayed_key, delayed)) = next_region_delay(
                system,
                timed,
                watch,
                binding,
                &current,
                &caps,
                base_scale,
                subdivisions,
                key_scale,
                deadline,
                cancel,
                meter,
            )? {
                admit_region_state(
                    delayed_key.clone(),
                    delayed,
                    &mut reached,
                    &mut pending,
                    limits,
                    storage,
                )?;
                choices.push(vec![ProbabilityEdge {
                    target: delayed_key,
                    probability: meter.integer(1)?,
                }]);
                edges = edges.saturating_add(1);
            }
            insert_checker_state(
                key,
                CheckerState {
                    terminal: choices.is_empty().then_some(false),
                    choices,
                },
                &mut states,
                storage,
                limits,
            )?;
            continue;
        }
        let mut choices = Vec::new();
        if let Some((delayed_key, delayed)) = next_region_delay(
            system,
            timed,
            watch,
            binding,
            &current,
            &caps,
            base_scale,
            subdivisions,
            key_scale,
            deadline,
            cancel,
            meter,
        )? {
            admit_region_state(
                delayed_key.clone(),
                delayed,
                &mut reached,
                &mut pending,
                limits,
                storage,
            )?;
            choices.push(vec![ProbabilityEdge {
                target: delayed_key,
                probability: meter.integer(1)?,
            }]);
            edges = edges.saturating_add(1);
            charge_work(meter, cancel, 1)?;
        }
        let clocked_steps = timed
            .steps(&current.timed, &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?;
        let actions = system
            .actions(current.timed.discrete(), &mut meter.ctx_mut())
            .map_err(|stop| expansion_stop(meter, stop))?
            .map_err(|_| ProbabilityDocumentError::Unsupported)?;
        admit_workload(system, claim, &actions)?;
        for action in actions {
            charge_work(meter, cancel, 1)?;
            let mut choice: Vec<ProbabilityEdge> = Vec::new();
            let mut enabled = true;
            for draw in action.draws {
                if draw.successors.len() != 1 {
                    return Err(ProbabilityDocumentError::Unsupported);
                }
                let (transition, discrete_post) = &draw.successors[0];
                let Some((_, timed_post)) =
                    matching_step(system, &clocked_steps, transition, discrete_post, meter)?
                else {
                    enabled = false;
                    break;
                };
                let clocks = reached_clocks(watch, timed_post, &caps, key_scale, meter)?;
                let post = TimedState::new(
                    timed_post.discrete().clone(),
                    ClockValuation::new(clocks, meter.bounds(), meter.storage())
                        .map_err(|stop| meter.stop_error(stop))?,
                );
                let (phase, elapsed) = watch.observe(
                    system,
                    binding,
                    post.discrete(),
                    current.phase.clone(),
                    current.elapsed,
                    deadline,
                    true,
                    meter,
                )?;
                let reached_state = RegionState {
                    timed: post,
                    elapsed,
                    phase,
                    tail: DigitalTail::Running,
                    tied: Vec::new(),
                };
                let target = region_key(
                    system,
                    timed,
                    watch.clause(),
                    binding,
                    &reached_state,
                    &caps,
                    base_scale,
                    subdivisions,
                    key_scale,
                    deadline,
                    meter,
                )?;
                admit_region_state(
                    target.clone(),
                    reached_state,
                    &mut reached,
                    &mut pending,
                    limits,
                    storage,
                )?;
                if let Some(edge) = choice.iter_mut().find(|edge| edge.target == target) {
                    edge.probability = meter.add(&edge.probability, &draw.probability)?;
                } else {
                    choice.push(ProbabilityEdge {
                        target,
                        probability: meter.copy(&draw.probability)?,
                    });
                }
                edges = edges.saturating_add(1);
                charge_work(meter, cancel, 1)?;
            }
            if enabled && !choice.is_empty() {
                choices.push(choice);
            }
        }
        if edges > u64::try_from(limits.edges).unwrap_or(u64::MAX) {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::Edges,
                bound: u64::try_from(limits.edges).unwrap_or(u64::MAX),
                actual: edges,
            });
        }
        // FR-196 item 1: a quiescent state of a plain deadline or window
        // monitor may enter the tail, one edge of probability 1 to the
        // decided state.
        if timed
            .is_quiescent(current.timed.discrete(), &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?
        {
            let entry = RegionState {
                tail: DigitalTail::IdleEntry,
                ..current.copy(meter)?
            };
            if matches!(watch, Watch::Residual { .. })
                || tail_entry_value(
                    system,
                    watch,
                    binding,
                    &entry,
                    deadline,
                    tail_maximises,
                    meter,
                )?
                .is_some()
            {
                let entry_key = region_key(
                    system,
                    timed,
                    watch.clause(),
                    binding,
                    &entry,
                    &caps,
                    base_scale,
                    subdivisions,
                    key_scale,
                    deadline,
                    meter,
                )?;
                admit_region_state(
                    entry_key.clone(),
                    entry,
                    &mut reached,
                    &mut pending,
                    limits,
                    storage,
                )?;
                choices.push(vec![ProbabilityEdge {
                    target: entry_key,
                    probability: meter.integer(1)?,
                }]);
                edges = edges.saturating_add(1);
                charge_work(meter, cancel, 1)?;
            }
        }
        if choices.is_empty() && current.phase == Phase::Active {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        insert_checker_state(
            key,
            CheckerState {
                terminal: choices.is_empty().then(|| locked_terminal(&current.phase)),
                choices,
            },
            &mut states,
            storage,
            limits,
        )?;
    }
    Ok(CheckerGraph {
        initial_states: vec![first_key.clone()],
        initial: first_key,
        states,
        scheduler_actions,
        actions_by_state: None,
    })
}

/// The checker's own value of a window monitor's tail-entry state `state`
/// for the item's own optimization (FR-196 "Idle tail of a timed window
/// monitor" items 2 to 6): the residual of the key, read with the model
/// clocks' places, folded and searched by the checker's window module,
/// counting at most `limit` states.
#[allow(clippy::too_many_arguments)]
#[implements("FR-196-AC-19")]
fn window_tail_value(
    system: &ModelSystem<'_>,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    state: &RegionState,
    caps: &[u64],
    maximise: bool,
    scale: u64,
    limit: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<residual::TailEnd, ProbabilityDocumentError> {
    let (
        Watch::Residual {
            clause, predicates, ..
        },
        Phase::Residual(owed),
    ) = (watch, &state.phase)
    else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let (places, placed) = residual::place(
        clause,
        state.timed.clocks().values(),
        caps,
        scale,
        owed,
        meter,
    )?
    .ok_or(ProbabilityDocumentError::Malformed)?;
    let truths = read_truths(system, predicates, binding, state.timed.discrete(), meter)?;
    let extremum = if maximise {
        residual::Extremum::Maximum
    } else {
        residual::Extremum::Minimum
    };
    residual::idle_tail_value(
        clause,
        caps,
        &places,
        &residual::forget(&placed),
        &|index, _| truths.get(index).copied().unwrap_or(false),
        extremum,
        limit,
    )
    .ok_or(ProbabilityDocumentError::Unsupported)
}

/// The checker's own value of the tail-entry state of `state` (FR-196-AC-22),
/// or `None` when the monitor has no plain-deadline tail rule (a window
/// monitor, which has its own search, or an elapsed measure).
#[implements("FR-196-AC-22")]
fn tail_entry_value(
    system: &ModelSystem<'_>,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    state: &RegionState,
    deadline: u64,
    maximise: bool,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<bool>, ProbabilityDocumentError> {
    use fsl_eval::probabilistic::{DeadlineKind, DeadlinePhase};
    // A plain `eventually[0, D]` read through the witness path's single
    // predicate watch: the same key, the same monitor, the same tail.
    if let (Watch::Deadline(predicate), Phase::Pending) = (watch, &state.phase) {
        let truths = read_truths(system, &[predicate], binding, state.timed.discrete(), meter)?;
        let [body] = truths.as_slice() else {
            return Ok(None);
        };
        return Ok(Some(tail::tail_accepts(
            DeadlineKind::Eventually,
            DeadlinePhase::Pending,
            if state.elapsed <= deadline {
                tail::WindowReachability::Reachable
            } else {
                tail::WindowReachability::Unreachable
            },
            if *body {
                tail::BodyValue::Holds
            } else {
                tail::BodyValue::Fails
            },
            if maximise {
                tail::Objective::Maximise
            } else {
                tail::Objective::Minimise
            },
        )));
    }
    let (Watch::Bounded { predicates, .. }, Phase::Bounded(operator)) = (watch, &state.phase)
    else {
        return Ok(None);
    };
    let truths = read_truths(system, predicates, binding, state.timed.discrete(), meter)?;
    let body = match (operator.kind, truths.as_slice()) {
        (DeadlineKind::Eventually | DeadlineKind::Always, [body])
        | (DeadlineKind::Until, [_, body]) => *body,
        _ => return Ok(None),
    };
    Ok(Some(tail::tail_accepts(
        operator.kind,
        operator.phase,
        if state.elapsed <= operator.upper {
            tail::WindowReachability::Reachable
        } else {
            tail::WindowReachability::Unreachable
        },
        if body {
            tail::BodyValue::Holds
        } else {
            tail::BodyValue::Fails
        },
        if maximise {
            tail::Objective::Maximise
        } else {
            tail::Objective::Minimise
        },
    )))
}

fn region_scale_parts(
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    full_scale: u64,
) -> Result<(u64, u64), ProbabilityDocumentError> {
    let deadline = matches!(
        &claim.form(),
        filament_checked::model::probabilistic::ProbForm::Probability {
            event: filament_checked::model::probabilistic::Event::Formula {
                timed_horizon: Some(_),
                ..
            },
            ..
        }
    ) || elapsed::query(claim).is_some();
    let subdivisions = if window_claim(claim) {
        Some(1)
    } else {
        u64::try_from(timed.places().len())
            .ok()
            .and_then(|clocks| clocks.checked_add(if deadline { 1 } else { 0 }))
            .and_then(|clocks| clocks.checked_add(1))
    }
    .ok_or(ProbabilityDocumentError::Unsupported)?;
    let base = full_scale
        .checked_div(subdivisions)
        .filter(|base| *base > 0)
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    if base.checked_mul(subdivisions) != Some(full_scale) {
        return Err(ProbabilityDocumentError::ObjectiveMismatch);
    }
    Ok((base, subdivisions))
}

fn phase_at(
    system: &ModelSystem<'_>,
    predicate: &filament_checked::model::probabilistic::CheckedPredicate,
    binding: Option<&filament_exact::ObjectReference>,
    state: &ModelSimState,
    elapsed: u64,
    deadline: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Phase, ProbabilityDocumentError> {
    if elapsed > deadline {
        return Ok(Phase::Rejected);
    }
    let readings = system
        .state_predicates(state, &[(predicate, binding)], &mut meter.ctx_mut())
        .map_err(|stop| expansion_stop(meter, stop))?;
    let [reading] = readings.as_slice() else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    match reading {
        fsl_eval::simulation::model::PredicateReading::True => Ok(Phase::Accepted),
        fsl_eval::simulation::model::PredicateReading::False => Ok(Phase::Pending),
        fsl_eval::simulation::model::PredicateReading::Undefined { .. }
        | fsl_eval::simulation::model::PredicateReading::Refused(_) => {
            Err(ProbabilityDocumentError::Unsupported)
        }
    }
}

#[implements("FR-204-AC-21")]
fn time_bound(
    claim: &CheckedProbabilisticClaim,
    scale: u64,
) -> Result<u64, ProbabilityDocumentError> {
    if let filament_checked::model::probabilistic::ProbForm::Probability {
        event: filament_checked::model::probabilistic::Event::Compare { measure, .. },
        ..
    } = &claim.form()
    {
        let within = match measure {
            filament_checked::model::probabilistic::BoundedMeasure::Steps {
                timed_within: Some(within),
                ..
            }
            | filament_checked::model::probabilistic::BoundedMeasure::Elapsed { within, .. } => {
                within
            }
            _ => return Err(ProbabilityDocumentError::Unsupported),
        };
        return time_units(within, scale).ok_or(ProbabilityDocumentError::Unsupported);
    }
    let filament_checked::model::probabilistic::ProbForm::Probability {
        event:
            filament_checked::model::probabilistic::Event::Formula {
                formula,
                timed_horizon: Some(_),
                ..
            },
        ..
    } = &claim.form()
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let root = formula.formula().root();
    let Some(filament_checked::model::temporal::FormulaNode::Unary {
        interval: Some(filament_checked::model::temporal::CheckedInterval::Timed(interval)),
        ..
    }) = formula.formula().nodes().get(root.index())
    else {
        return Err(ProbabilityDocumentError::Unsupported);
    };
    let upper = interval
        .upper()
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    time_units(upper, scale).ok_or(ProbabilityDocumentError::Unsupported)
}

/// `value` in ticks of `1/scale`, when it is a whole, non-negative number of
/// them that fits `u64`. A canonical value is whole on the grid only when its
/// denominator divides `scale`, and then its ticks are at least its
/// numerator, so the parts fit `u64` whenever the ticks do.
fn time_units(value: &Rational, scale: u64) -> Option<u64> {
    let numerator = value.numerator().to_u64()?;
    let denominator = u128::from(value.denominator().to_u64()?);
    let scaled = u128::from(numerator) * u128::from(scale);
    if denominator == 0 || scaled % denominator != 0 {
        return None;
    }
    u64::try_from(scaled / denominator).ok()
}

/// `value` ticks of `1/scale` as an exact time.
///
/// # Errors
///
/// `Unsupported` for a zero scale; the check's stop record when the value
/// reaches a bound.
fn rational_units(
    value: u64,
    scale: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Rational, ProbabilityDocumentError> {
    if scale == 0 {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    meter.ratio(&Integer::from(value), &Integer::from(scale))
}

/// The clock region of `state`: its model clocks, then its claim clock
/// (FR-922 "Behavior"). A claim clock that is not live, an inactive measure's
/// or one past its window, is saturated. `base_scale` is the plain LCD scale
/// and `full_scale` the grid scale, `subdivisions` ticks to a plain unit.
#[implements("FR-920-AC-2", "FR-922-AC-1")]
fn state_region(
    state: &RegionState,
    caps: &[u64],
    base_scale: u64,
    subdivisions: u64,
    full_scale: u64,
    deadline: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<region::CheckerRegion, ProbabilityDocumentError> {
    let mut values = Vec::new();
    values
        .try_reserve_exact(caps.len().saturating_add(1))
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    let mut region_caps = Vec::new();
    region_caps
        .try_reserve_exact(caps.len().saturating_add(1))
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for (value, cap) in state.timed.clocks().values().iter().zip(caps) {
        let ticks = time_units(value, full_scale)
            .ok_or(ProbabilityDocumentError::Unsupported)?
            .min(*cap);
        values.push(rational_units(ticks, full_scale, meter)?);
        region_caps.push(cap.div_ceil(&subdivisions));
    }
    let live = state.phase != Phase::Inactive && state.elapsed <= deadline;
    values.push(rational_units(
        if live {
            state.elapsed
        } else {
            deadline.saturating_add(1)
        },
        full_scale,
        meter,
    )?);
    region_caps.push(deadline / subdivisions + 1);
    region::CheckerRegion::from_valuation(&values, &region_caps, base_scale, meter)?
        .ok_or(ProbabilityDocumentError::Malformed)
}

/// The grid tick of one place of a packed representative: a class `k` of a
/// plain unit is the `k`th tick above its integer.
fn place_ticks(place: crate::ClockPlace, cap: u64, subdivisions: u64) -> u64 {
    match place {
        crate::ClockPlace::Integer(integer) => integer.saturating_mul(subdivisions),
        crate::ClockPlace::Open { integer, class } => integer
            .saturating_mul(subdivisions)
            .saturating_add(u64::from(class)),
        crate::ClockPlace::Saturated => cap,
    }
}

/// The state after the delay to the time successor of `current`'s region
/// (FR-922), keyed, or `None` when no delay is admissible or the region is its
/// own successor. The window monitor takes [`next_window_delay`].
#[allow(clippy::too_many_arguments)]
#[implements("FR-922-AC-1")]
fn next_symbolic_delay(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    current: &RegionState,
    caps: &[u64],
    base_scale: u64,
    subdivisions: u64,
    scale: u64,
    deadline: u64,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<(ProbabilityProductKey, RegionState)>, ProbabilityDocumentError> {
    poll(cancel)?;
    // `TimedSystem::delay` admits no delay under a tick source; the region route
    // is dense time only, and the delay below is built here, so say so.
    if *timed.source().source() != filament_checked::model::temporal::TimeSourceKind::Dense {
        return Ok(None);
    }
    let region = state_region(
        current,
        caps,
        base_scale,
        subdivisions,
        scale,
        deadline,
        meter,
    )?;
    let next = region.successor();
    if next == region
        || timed
            .is_urgent(current.timed.discrete(), &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?
    {
        return Ok(None);
    }
    let places = next.places();
    let (claim_place, model_places) = places
        .split_last()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let clocks = model_places
        .iter()
        .zip(caps)
        .map(|(place, cap)| rational_units(place_ticks(*place, *cap, subdivisions), scale, meter))
        .collect::<Result<Vec<_>, _>>()?;
    let moved = TimedState::new(
        current.timed.discrete().clone(),
        ClockValuation::new(clocks, meter.bounds(), meter.storage())
            .map_err(|stop| meter.stop_error(stop))?,
    );
    if timed
        .broken_invariant(&moved, &mut meter.ctx_mut())
        .map_err(|stop| timed_stop_error(meter, stop))?
        .is_some()
    {
        return Ok(None);
    }
    // An inactive measure's clock does not run.
    let elapsed = if current.phase == Phase::Inactive {
        current.elapsed
    } else {
        place_ticks(*claim_place, deadline.saturating_add(1), subdivisions)
    };
    let (phase, elapsed) = watch.delay(
        system,
        binding,
        moved.discrete(),
        current.phase.clone(),
        elapsed,
        deadline,
        meter,
    )?;
    let reached = RegionState {
        timed: moved,
        elapsed,
        phase,
        tail: current.tail,
        tied: Vec::new(),
    };
    let key = region_key(
        system,
        timed,
        watch.clause(),
        binding,
        &reached,
        caps,
        base_scale,
        subdivisions,
        scale,
        deadline,
        meter,
    )?;
    Ok(Some((key, reached)))
}

fn quantized_clocks(
    state: &TimedState,
    caps: &[u64],
    scale: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<Rational>, ProbabilityDocumentError> {
    let values = state.clocks().values();
    let mut clocks = Vec::new();
    clocks
        .try_reserve_exact(values.len().min(caps.len()))
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for (value, cap) in values.iter().zip(caps) {
        let value = time_units(value, scale)
            .ok_or(ProbabilityDocumentError::Unsupported)?
            .min(*cap);
        clocks.push(rational_units(value, scale, meter)?);
    }
    Ok(clocks)
}

/// The clocks of a state a step reached, clipped at the caps: on the grid for
/// every monitor but the window's, exact for the window's, whose clocks sit at
/// any rational the region's representative gives them (FR-922-AC-10).
fn reached_clocks(
    watch: &Watch<'_>,
    state: &TimedState,
    caps: &[u64],
    scale: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<Rational>, ProbabilityDocumentError> {
    if !matches!(watch, Watch::Residual { .. }) {
        return quantized_clocks(state, caps, scale, meter);
    }
    let values = state.clocks().values();
    let mut clocks = Vec::new();
    clocks
        .try_reserve_exact(values.len().min(caps.len()))
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for (value, cap) in values.iter().zip(caps) {
        // Above its largest constant a clock is saturated whatever its
        // value, and is kept at its cap.
        let largest = rational_units(cap.saturating_sub(1), scale, meter)?;
        clocks.push(if meter.gt(value, &largest)? {
            rational_units(*cap, scale, meter)?
        } else {
            meter.copy(value)?
        });
    }
    Ok(clocks)
}

#[allow(
    clippy::too_many_arguments,
    reason = "timed certificate checks bind the subject and claim with independent scale, accounting, storage, and cancellation limits"
)]
#[implements("FR-204-AC-21")]
#[implements("FR-204-AC-35")]
fn region_key(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    window: Option<&residual::Clause>,
    binding: Option<&filament_exact::ObjectReference>,
    state: &RegionState,
    caps: &[u64],
    base_scale: u64,
    subdivisions: u64,
    full_scale: u64,
    deadline: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let discrete_bytes = discrete_key(system, state.timed.discrete(), meter)?;
    let discrete: JsonValue =
        serde_json::from_slice(&discrete_bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
    let binding: Option<JsonValue> = binding
        .map(|reference| {
            let text = fsl_eval::simulation::model::reference_canonical_text(reference)
                .map_err(|_| ProbabilityDocumentError::Unsupported)?;
            serde_json::from_str(&text).map_err(|_| ProbabilityDocumentError::Malformed)
        })
        .transpose()?;
    let unit = json!([
        "declared",
        fsl_foundation::node_wire::node_key_to_json(
            timed.source().unit_node(),
            meter.bounds(),
            meter.storage()
        )
        .map_err(|stop| meter.stop_error(stop))?
    ]);
    let mut clocks = Vec::with_capacity(timed.places().len());
    for (place, cap) in timed.places().iter().zip(caps) {
        let field = timed
            .model()
            .clock(place.clock())
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        let owner = field.owner();
        let owner = owner.original();
        let declaring = fsl_semantics::model::key::model_node_key(
            owner.package(),
            "model",
            "object_type",
            owner.node(),
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|stop| meter.stop_error(stop))?;
        let declaring = fsl_foundation::node_wire::node_key_to_json(
            &declaring,
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|stop| meter.stop_error(stop))?;
        let receiver = fsl_eval::simulation::model::reference_canonical_text(place.object())
            .map_err(|_| ProbabilityDocumentError::Unsupported)?;
        let receiver: JsonValue =
            serde_json::from_str(&receiver).map_err(|_| ProbabilityDocumentError::Malformed)?;
        let identity = json!([declaring, field.name(), receiver]);
        clocks.push((identity, *cap));
    }
    // FR-920: an elapsed measure's `["measure",null,phase]`; its clock is
    // `null` before activation.
    let measure = match state.phase.clone() {
        Phase::Inactive => Some(("inactive", None)),
        Phase::Active => Some(("active", Some(state.elapsed))),
        Phase::Complete => Some(("complete", Some(state.elapsed))),
        Phase::Censored => Some(("censored", Some(state.elapsed))),
        _ => None,
    };
    // FR-920 "Keys": a window key ranks the model clocks' fractions together
    // with its obligations' and carries no claim clock.
    if let Phase::Residual(owed) = &state.phase {
        let clause = window.ok_or(ProbabilityDocumentError::Malformed)?;
        let (places, placed) = residual::place(
            clause,
            state.timed.clocks().values(),
            caps,
            base_scale,
            owed,
            meter,
        )?
        .ok_or(ProbabilityDocumentError::Malformed)?;
        let (member, _) = residual::write_member(&placed);
        return crate::RegionKey {
            binding,
            discrete,
            unit,
            scale: base_scale,
            clocks: clocks
                .into_iter()
                .zip(places)
                .map(|((identity, cap), place)| crate::RegionClock {
                    identity,
                    cap: cap.div_ceil(subdivisions),
                    place,
                })
                .collect(),
            claim_clocks: Vec::new(),
            tail: state.tail,
            monitor: Some(json!(["window", member]).into()),
            accumulator: None,
            pending: tied_pending_member(system, &state.tied, meter)
                .map_err(ProbabilityDocumentError::Graph)?,
            corner: None,
        }
        .encode()
        .map_err(ProbabilityDocumentError::Graph);
    }
    let monitor = monitor_json(&state.phase);
    // The checker's own region (FR-920 "Keys", FR-922): a clock above its
    // largest constant is saturated; the class of a nonzero fraction is its
    // rank among the distinct nonzero fractions of the unsaturated clocks, the
    // claim clock included.
    let region = state_region(
        state,
        caps,
        base_scale,
        subdivisions,
        full_scale,
        deadline,
        meter,
    )?;
    let places = region.places();
    let (claim_place, model_places) = places
        .split_last()
        .ok_or(ProbabilityDocumentError::Malformed)?;
    let claim_clock = match measure {
        Some((_, value)) => crate::ClaimClock::Elapsed {
            window: deadline / subdivisions,
            place: value.map(|_| *claim_place),
        },
        None => crate::ClaimClock::Deadline {
            limit: deadline / subdivisions,
            place: *claim_place,
        },
    };
    crate::RegionKey {
        binding,
        discrete,
        unit,
        scale: base_scale,
        clocks: clocks
            .into_iter()
            .zip(model_places)
            .map(|((identity, cap), place)| crate::RegionClock {
                identity,
                cap: cap.div_ceil(subdivisions),
                place: *place,
            })
            .collect(),
        claim_clocks: vec![claim_clock],
        tail: state.tail,
        monitor: Some(
            match measure {
                Some((name, _)) => json!(["measure", null, name]),
                None => monitor,
            }
            .into(),
        ),
        accumulator: None,
        pending: tied_pending_member(system, &state.tied, meter)
            .map_err(ProbabilityDocumentError::Graph)?,
        corner: None,
    }
    .encode()
    .map_err(ProbabilityDocumentError::Graph)
}

#[implements("FR-921-AC-38", "FR-920-AC-15")]
#[allow(
    clippy::too_many_arguments,
    reason = "the native key borrows its source, clock bounds and original caller scope independently"
)]
fn digital_key(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    binding: Option<&filament_exact::ObjectReference>,
    state: &RegionState,
    caps: &[u64],
    scale: u64,
    deadline: u64,
    mut work: Option<&mut window::Arithmetic<'_, '_>>,
    meter: &ProbabilityCheck<'_>,
) -> Result<ProbabilityProductKey, ProbabilityDocumentError> {
    let discrete_bytes = discrete_key(system, state.timed.discrete(), meter)?;
    let discrete: JsonValue =
        serde_json::from_slice(&discrete_bytes).map_err(|_| ProbabilityDocumentError::Malformed)?;
    let binding: Option<JsonValue> = binding
        .map(|reference| {
            let text = fsl_eval::simulation::model::reference_canonical_text(reference)
                .map_err(|_| ProbabilityDocumentError::Unsupported)?;
            serde_json::from_str(&text).map_err(|_| ProbabilityDocumentError::Malformed)
        })
        .transpose()?;
    let unit = json!([
        "declared",
        fsl_foundation::node_wire::node_key_to_json(
            timed.source().unit_node(),
            meter.bounds(),
            meter.storage()
        )
        .map_err(|stop| meter.stop_error(stop))?
    ]);
    let mut clocks = Vec::with_capacity(timed.places().len());
    for ((place, value), cap) in timed
        .places()
        .iter()
        .zip(state.timed.clocks().values())
        .zip(caps)
    {
        let field = timed
            .model()
            .clock(place.clock())
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        let owner = field.owner();
        let owner = owner.original();
        let declaring = fsl_semantics::model::key::model_node_key(
            owner.package(),
            "model",
            "object_type",
            owner.node(),
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|stop| meter.stop_error(stop))?;
        let declaring = fsl_foundation::node_wire::node_key_to_json(
            &declaring,
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|stop| meter.stop_error(stop))?;
        let receiver = fsl_eval::simulation::model::reference_canonical_text(place.object())
            .map_err(|_| ProbabilityDocumentError::Unsupported)?;
        let receiver: JsonValue =
            serde_json::from_str(&receiver).map_err(|_| ProbabilityDocumentError::Malformed)?;
        let identity = json!([declaring, field.name(), receiver]);
        let value = time_units(value, scale).ok_or(ProbabilityDocumentError::Unsupported)?;
        clocks.push(DigitalClockKey {
            identity,
            value,
            cap: *cap,
        });
    }
    if let Phase::Window(keyed) = &state.phase {
        // FR-920: a time-window measure keys its window clock in the claim
        // clock slot, with its own monitor and accumulator members.
        // Before an `on each` guard first holds no window product has started.
        let started = !keyed.pending;
        let delay_sums = if started && keyed.delay_weighted() {
            // Concrete run matching only derives non-window phases. A Delay
            // window always requires the original item's accounting scope.
            let work = work
                .as_deref_mut()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            keyed.delay_sums(work)?
        } else {
            None
        };
        let input = DigitalProductKeyInput {
            binding,
            discrete,
            unit,
            scale,
            clocks,
            deadline: None,
            tail: state.tail,
            monitor: started.then(|| keyed.monitor_json().into()),
            accumulator: if delay_sums.is_some() {
                None
            } else {
                started.then(|| keyed.accumulator_json(meter)).transpose()?
            },
            pending: tied_pending_member(system, &state.tied, meter)
                .map_err(ProbabilityDocumentError::Graph)?,
            elapsed: None,
            window: started.then_some((deadline, keyed.window.w)),
        };
        if let Some((true_sum, total_sum)) = delay_sums {
            let work = work.ok_or(ProbabilityDocumentError::Malformed)?;
            let mut admission = crate::probability_certificate::ProbabilityKeyAdmission::new(
                work.meter,
                work.storage,
                work.limits.storage_bytes,
                work.cancel,
            );
            return crate::probability_certificate::digital_probability_product_key_with_delay(
                input,
                timed.source().unit_node(),
                &true_sum,
                &total_sum,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &admission.meter().ctx(),
            )
            .map_err(|error| admission.refusal(error));
        }
        return digital_probability_product_key(input).map_err(ProbabilityDocumentError::Graph);
    }
    let measure = match state.phase.clone() {
        Phase::Inactive => Some(("inactive", None)),
        Phase::Active => Some(("active", Some(state.elapsed))),
        Phase::Complete => Some(("complete", Some(state.elapsed))),
        Phase::Censored => Some(("censored", Some(state.elapsed))),
        _ => None,
    };
    // An unbounded `until` keys as the mean-time product does, with no
    // deadline and no monitor. A position passed inside a step has a key no
    // such product holds, so a document never agrees with it silently.
    let untimed = matches!(
        state.phase,
        Phase::Unmeasured | Phase::Reached | Phase::Passed
    );
    let monitor = match (&state.phase, measure) {
        (Phase::Unmeasured | Phase::Reached, _) => None,
        (Phase::Passed, _) => Some(json!(["until", "passed"]).into()),
        (_, Some((name, _))) => Some(json!(["measure", null, name]).into()),
        (phase, None) => Some(monitor_json(phase).into()),
    };
    digital_probability_product_key(DigitalProductKeyInput {
        binding,
        discrete,
        unit,
        scale,
        clocks,
        deadline: (measure.is_none() && !untimed && !matches!(state.phase, Phase::StepsInactive))
            .then_some(DigitalDeadlineKey {
                limit: deadline,
                elapsed: state.elapsed,
            }),
        tail: state.tail,
        monitor,
        accumulator: None,
        pending: tied_pending_member(system, &state.tied, meter)
            .map_err(ProbabilityDocumentError::Graph)?,
        elapsed: measure.map(|(_, value)| (deadline, value)),
        window: None,
    })
    .map_err(ProbabilityDocumentError::Graph)
}

/// FR-920's `pending` member of a tie decision state, `["tied",remaining]`:
/// each identity of `remaining` as FR-196's `schedule`, in FR-187's canonical
/// order. `None` when `remaining` is empty: such a state is no tie decision
/// state, and its `pending` member is the one FR-196 states.
///
/// [`ExactProbabilityGraphError::InvalidDigitalKey`] when an identity has no
/// canonical schedule or appears twice. The producer writes this member with
/// its own code.
fn tied_pending_member(
    system: &fsl_eval::simulation::model::ModelSystem<'_>,
    remaining: &[fsl_eval::simulation::model::ScheduledIdentity],
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<Value>, ExactProbabilityGraphError> {
    if remaining.is_empty() {
        return Ok(None);
    }
    let mut keyed = Vec::new();
    keyed
        .try_reserve_exact(remaining.len())
        .map_err(|_| ExactProbabilityGraphError::InvalidDigitalKey)?;
    for identity in remaining {
        let order = system
            .scheduled_identity_key(identity)
            .map_err(|_| ExactProbabilityGraphError::InvalidDigitalKey)?;
        // A stop is the graph construction's stop; any other key refusal is
        // an invalid key.
        let schedule =
            system
                .schedule_value(identity, &meter.ctx())
                .map_err(|error| match error {
                    fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
                        ExactProbabilityGraphError::NativeConstruction(stop.into())
                    }
                    fsl_eval::simulation::model::ModelKeyError::KernelFailure(failure) => {
                        ExactProbabilityGraphError::NativeConstruction(fsl_eval::simulation::ExpansionFailure::from_stop(failure.0))
                    }
                    _ => ExactProbabilityGraphError::InvalidDigitalKey,
                })?;
        keyed.push((order, schedule));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    if keyed.windows(2).any(|pair| pair[0].0 == pair[1].0) {
        return Err(ExactProbabilityGraphError::InvalidDigitalKey);
    }
    let mut schedules = Vec::new();
    schedules
        .try_reserve_exact(keyed.len())
        .map_err(|_| ExactProbabilityGraphError::InvalidDigitalKey)?;
    schedules.extend(keyed.into_iter().map(|(_, schedule)| schedule));
    Ok(Some(json!(["tied", schedules])))
}

#[allow(
    clippy::too_many_arguments,
    reason = "timed certificate checks bind the subject and claim with independent scale, accounting, storage, and cancellation limits"
)]
#[implements("FR-204-AC-21")]
fn next_digital_delay(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    current: &RegionState,
    caps: &[u64],
    scale: u64,
    deadline: u64,
    cancel: &Cancel,
    work: &mut window::Arithmetic<'_, '_>,
) -> Result<Option<(ProbabilityProductKey, RegionState)>, ProbabilityDocumentError> {
    let meter = work.meter;
    let current_key = digital_key(
        system,
        timed,
        binding,
        current,
        caps,
        scale,
        deadline,
        Some(&mut *work),
        meter,
    )?;
    let delta = rational_units(1, scale, meter)?;
    let mut state = current.copy(meter)?;
    // An undecided window measure stays open at its cap `w = H + 1` (a
    // weighted fraction awaiting the step that leaves its last position), and
    // the delays a model clock still takes there are admissible (FR-204).
    let open_window = |phase: &Phase| matches!(phase, Phase::Window(keyed) if keyed.window.open());
    while state.elapsed <= deadline || open_window(&state.phase) {
        if let Some(cause) = cancel.tripped() {
            return Err(ProbabilityDocumentError::Cancelled(cause));
        }
        let Some(delayed) = timed
            .delay(&state.timed, &delta, &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?
        else {
            return Ok(None);
        };
        let elapsed = state
            .elapsed
            .saturating_add(1)
            .min(deadline.saturating_add(1));
        let clocks = quantized_clocks(&delayed, caps, scale, meter)?;
        let delayed = TimedState::new(
            delayed.discrete().clone(),
            ClockValuation::new(clocks, meter.bounds(), meter.storage())
                .map_err(|stop| meter.stop_error(stop))?,
        );
        let (phase, elapsed) = watch.delay(
            system,
            binding,
            delayed.discrete(),
            state.phase.clone(),
            elapsed,
            deadline,
            meter,
        )?;
        let reached = RegionState {
            timed: delayed,
            elapsed,
            phase,
            tail: current.tail,
            tied: Vec::new(),
        };
        let key = digital_key(
            system,
            timed,
            binding,
            &reached,
            caps,
            scale,
            deadline,
            Some(&mut *work),
            meter,
        )?;
        if key != current_key {
            return Ok(Some((key, reached)));
        }
        // An unactivated measure and an unbounded `until` count no elapsed
        // time, so a key one delay leaves unchanged stays unchanged: no later
        // delay differs, and the elapsed bound would never end the loop.
        if matches!(reached.phase, Phase::Inactive | Phase::Unmeasured) {
            return Ok(None);
        }
        // A window that no guard has started counts no elapsed time either.
        if matches!(&reached.phase, Phase::Window(keyed) if keyed.pending) {
            return Ok(None);
        }
        // A window clock at its cap with every model clock unchanged: no
        // later delay changes the key either.
        if matches!(reached.phase, Phase::Window(_)) && reached.elapsed > deadline {
            return Ok(None);
        }
        state = reached;
    }
    Ok(None)
}

#[allow(clippy::too_many_arguments)]
fn digital_idle_delay(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    current: &RegionState,
    caps: &[u64],
    scale: u64,
    deadline: u64,
    work: &mut window::Arithmetic<'_, '_>,
) -> Result<Option<(ProbabilityProductKey, RegionState)>, ProbabilityDocumentError> {
    let meter = work.meter;
    let Some(state) = idle_delayed_state(
        system, timed, watch, binding, current, caps, scale, deadline, meter,
    )?
    else {
        return Ok(None);
    };
    let key = digital_key(
        system,
        timed,
        binding,
        &state,
        caps,
        scale,
        deadline,
        Some(&mut *work),
        meter,
    )?;
    Ok(Some((key, state)))
}

/// The state one grid unit later in the idle tail.
#[allow(clippy::too_many_arguments)]
#[implements("FR-204-AC-21")]
fn idle_delayed_state(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    current: &RegionState,
    caps: &[u64],
    scale: u64,
    deadline: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<RegionState>, ProbabilityDocumentError> {
    let delta = rational_units(1, scale, meter)?;
    let Some(delayed) = timed
        .delay(&current.timed, &delta, &mut meter.ctx_mut())
        .map_err(|stop| timed_stop_error(meter, stop))?
    else {
        return Ok(None);
    };
    let elapsed = current
        .elapsed
        .saturating_add(1)
        .min(deadline.saturating_add(1));
    let delayed = TimedState::new(
        delayed.discrete().clone(),
        ClockValuation::new(
            quantized_clocks(&delayed, caps, scale, meter)?,
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|stop| meter.stop_error(stop))?,
    );
    let (mut phase, elapsed) = watch.delay(
        system,
        binding,
        delayed.discrete(),
        current.phase.clone(),
        elapsed,
        deadline,
        meter,
    )?;
    if let (Watch::Window(window), Phase::Window(keyed), DigitalTail::Running) =
        (watch, &phase, current.tail)
    {
        // FR-920: entering the idle tail decides a window measure.
        phase = window.tail(keyed)?;
    }
    Ok(Some(RegionState {
        timed: delayed,
        elapsed,
        phase,
        tail: DigitalTail::IdleDelayed,
        tied: Vec::new(),
    }))
}

/// Whether `objective` is one of the three workload spellings.
pub(in crate::probability_certificate) fn workload_objective(
    objective: ProbabilityObjective,
) -> bool {
    matches!(
        objective,
        ProbabilityObjective::Workload
            | ProbabilityObjective::WorkloadMinimum
            | ProbabilityObjective::WorkloadMaximum
    )
}

/// The objective a workload claim's document states: `workload` when the
/// workload leaves the scheduler no choice, otherwise the extremum of the
/// bound's direction over the choices it does leave (FR-204, FR-920).
pub(in crate::probability_certificate) fn workload_objective_for(
    bound: &Bound,
    residual: bool,
) -> ProbabilityObjective {
    match (residual, bound) {
        (false, _) => ProbabilityObjective::Workload,
        (true, Bound::AtLeast(_)) => ProbabilityObjective::WorkloadMinimum,
        (true, Bound::AtMost(_)) => ProbabilityObjective::WorkloadMaximum,
    }
}

/// The scheduler objective the shared graph checks evaluate: a workload's
/// residual choices are optimised exactly as the scheduler's are.
fn scheduler_objective(objective: ProbabilityObjective) -> ProbabilityObjective {
    match objective {
        ProbabilityObjective::WorkloadMinimum => ProbabilityObjective::Minimum,
        ProbabilityObjective::WorkloadMaximum => ProbabilityObjective::Maximum,
        other => other,
    }
}

/// Each of `identities` with its workload weight, reserved before it is
/// built.
///
/// # Errors
///
/// The workload weight's refusal, or `Malformed` when the list cannot be
/// reserved.
fn weigh<'i>(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    identities: impl ExactSizeIterator<Item = &'i fsl_eval::simulation::model::ScheduledIdentity>,
    meter: &ProbabilityCheck<'_>,
) -> Result<
    Vec<(&'i fsl_eval::simulation::model::ScheduledIdentity, Rational)>,
    ProbabilityDocumentError,
> {
    let mut weighted = Vec::new();
    weighted
        .try_reserve_exact(identities.len())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for identity in identities {
        weighted.push((
            identity,
            workload_weight(system, claim, &identity.operation, meter)?,
        ));
    }
    Ok(weighted)
}

/// [`operation_shares_of`] over a list of weighted identities.
///
/// # Errors
///
/// As [`operation_shares_of`].
fn operation_shares(
    tied: &[(&fsl_eval::simulation::model::ScheduledIdentity, Rational)],
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<Rational>, ProbabilityDocumentError> {
    operation_shares_of(tied.iter(), meter)
}

/// The share of each of `tied`, in order: its operation's weight over the
/// total of the distinct operations present, split uniformly over the
/// identities of that operation (ADR-026 SD-3).
///
/// # Errors
///
/// `Unsupported` for a zero total weight; the check's stop record when the
/// arithmetic reaches a bound.
fn operation_shares_of<'a, 'i: 'a>(
    tied: impl Iterator<Item = &'a (&'i fsl_eval::simulation::model::ScheduledIdentity, Rational)>
        + Clone,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<Rational>, ProbabilityDocumentError> {
    let mut operations: Vec<(&str, &Rational, u64)> = Vec::new();
    let mut width = 0_usize;
    for (identity, weight) in tied.clone() {
        width = width.saturating_add(1);
        match operations
            .iter_mut()
            .find(|(name, _, _)| *name == identity.operation)
        {
            Some((_, _, count)) => *count += 1,
            None => {
                operations
                    .try_reserve(1)
                    .map_err(|_| ProbabilityDocumentError::Malformed)?;
                operations.push((identity.operation.as_str(), weight, 1));
            }
        }
    }
    let mut total = meter.integer(0)?;
    for (_, weight, _) in &operations {
        total = meter.add(&total, weight)?;
    }
    if total.is_zero() {
        return Err(ProbabilityDocumentError::Unsupported);
    }
    let mut shares = Vec::new();
    shares
        .try_reserve_exact(width)
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for (identity, _) in tied {
        let (_, weight, count) = operations
            .iter()
            .find(|(name, _, _)| *name == identity.operation)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let share = meter.div(weight, &total)?;
        shares.push(meter.div(&share, &meter.from_integer(&Integer::from(*count))?)?);
    }
    Ok(shares)
}

/// Borrow the original declaration's support through the caller's native
/// operation matcher. No conditioning or selected Given vector participates.
#[implements("FR-202-AC-8", "FR-204-AC-9", "FR-204-AC-11")]
pub(super) fn discrete_delay_ref_with<'a, C, E>(
    system: &'a ModelSystem<'_>,
    operation: &str,
    context: &mut C,
    mut matches: impl FnMut(&mut C, &filament_exact::EffectiveId, &str, &str) -> Result<bool, E>,
    mut work: impl FnMut(&mut C, usize) -> Result<(), E>,
) -> Result<Option<&'a [(Rational, Rational)]>, E> {
    for delay in system.input().probabilistic.delays() {
        work(context, 1)?;
        let named = delay.operation();
        if matches(context, named.declaring(), named.name(), operation)? {
            return Ok(match delay.distribution() {
                filament_checked::model::probabilistic::DelayDistribution::Discrete(values) => {
                    Some(values.as_slice())
                }
                _ => None,
            });
        }
    }
    Ok(None)
}

#[implements("FR-204-AC-9", "FR-204-AC-11")]
fn discrete_delay<'a>(
    system: &'a ModelSystem<'_>,
    operation: &str,
) -> Option<&'a [(Rational, Rational)]> {
    let result = discrete_delay_ref_with(
        system,
        operation,
        &mut (),
        |_, declaring, name, expected| {
            Ok::<_, std::convert::Infallible>(
                system.operation_text(declaring.clone(), name) == Some(expected),
            )
        },
        |_, _| Ok(()),
    );
    match result {
        Ok(support) => support,
        Err(never) => match never {},
    }
}

/// The race over given draws for a window region
/// state. Each identity's delay is conditioned on that identity remaining
/// enabled after the draw; the least draw fires. A workload orders minimum
/// ties by its weights; every-scheduler ties retain the next choice.
struct RegionGivenRaceRequest<'a, 'c, System, Timed, Claim, WatchKind> {
    system: &'a System,
    timed: &'a Timed,
    claim: &'a Claim,
    watch: &'a WatchKind,
    binding: Option<&'a filament_exact::ObjectReference>,
    current: &'a RegionState,
    actions: &'a [&'a fsl_eval::simulation::model::Action],
    caps: &'a [u64],
    base_scale: u64,
    subdivisions: u64,
    scale: u64,
    deadline: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
    storage: &'a mut u64,
    reached: &'a mut BTreeMap<ProbabilityProductKey, RegionState>,
    pending: &'a mut VecDeque<ProbabilityProductKey>,
}

#[implements("FR-204-AC-29")]
#[implements("FR-204-AC-47")]
fn region_given_race(
    request: RegionGivenRaceRequest<
        '_,
        '_,
        ModelSystem<'_>,
        TimedSystem<'_, '_>,
        CheckedProbabilisticClaim,
        Watch<'_>,
    >,
) -> Result<Option<Vec<ProbabilityEdge>>, ProbabilityDocumentError> {
    let RegionGivenRaceRequest {
        system,
        timed,
        claim,
        watch,
        binding,
        current,
        actions,
        caps,
        base_scale,
        subdivisions,
        scale,
        deadline,
        limits,
        cancel,
        meter,
        storage,
        reached,
        pending,
    } = request;
    if actions.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let mut racers: Vec<GivenRacer<'_>> = Vec::new();
    racers
        .try_reserve_exact(actions.len())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for action in actions {
        charge_work(meter, cancel, 1)?;
        let support = discrete_delay(system, &action.identity.operation)
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        let mut outcomes = Vec::new();
        outcomes
            .try_reserve_exact(support.len())
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        for (delay, probability) in support {
            poll(cancel)?;
            let ticks = time_units(delay, scale).ok_or(ProbabilityDocumentError::Unsupported)?;
            let Some(delayed) = region_state_after_delay(
                system, timed, watch, binding, current, caps, scale, deadline, ticks, cancel, meter,
            )?
            else {
                continue;
            };
            if digital_enabled_actions(system, timed, &delayed.timed, claim, meter)?
                .iter()
                .any(|candidate| candidate.identity == action.identity)
            {
                outcomes.push((ticks, meter.copy(probability)?, delayed));
            }
        }
        let outcomes = condition_on_window(outcomes, |_, _| Ok(true), meter)?;
        if !outcomes.is_empty() {
            racers.push((&action.identity, outcomes));
        }
    }
    if racers.is_empty() {
        return Ok(Some(Vec::new()));
    }
    let race = digital_conditioned_race(DigitalConditionedRaceRequest {
        positive_targets: None,
        system,
        timed,
        claim,
        watch,
        binding,
        racers: &racers,
        caps,
        scale,
        deadline,
        limits,
        cancel,
        meter,
        storage,
        reached,
        pending,
        key_of: &|state, _work| {
            region_key(
                system,
                timed,
                watch.clause(),
                binding,
                state,
                caps,
                base_scale,
                subdivisions,
                scale,
                deadline,
                meter,
            )
        },
    })?;
    Ok(Some(race.0))
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-204-AC-21")]
fn region_state_after_delay(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    current: &RegionState,
    caps: &[u64],
    scale: u64,
    deadline: u64,
    ticks: u64,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<RegionState>, ProbabilityDocumentError> {
    if matches!(watch, Watch::Residual { .. }) {
        return window_state_after_delay(timed, watch, current, caps, scale, ticks, cancel, meter);
    }
    let delta = rational_units(1, scale, meter)?;
    let mut state = current.copy(meter)?;
    for _ in 0..ticks {
        poll(cancel)?;
        let Some(delayed) = timed
            .delay(&state.timed, &delta, &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?
        else {
            return Ok(None);
        };
        let elapsed = state
            .elapsed
            .saturating_add(1)
            .min(deadline.saturating_add(1));
        let clocks = quantized_clocks(&delayed, caps, scale, meter)?;
        let delayed = TimedState::new(
            delayed.discrete().clone(),
            ClockValuation::new(clocks, meter.bounds(), meter.storage())
                .map_err(|stop| meter.stop_error(stop))?,
        );
        let (phase, elapsed) = watch.delay(
            system,
            binding,
            delayed.discrete(),
            state.phase.clone(),
            elapsed,
            deadline,
            meter,
        )?;
        state = RegionState {
            timed: delayed,
            elapsed,
            phase,
            tail: DigitalTail::Running,
            tied: Vec::new(),
        };
    }
    Ok(Some(state))
}

/// The drawn delays of one given identity at `current`, each with its
/// probability conditioned on the identity's window and the state the delay
/// reaches. Empty when no drawn delay lies in the window.
#[allow(clippy::too_many_arguments)]
fn digital_given_draws(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    current: &RegionState,
    action: &fsl_eval::simulation::model::Action,
    support: &[(Rational, Rational)],
    caps: &[u64],
    scale: u64,
    deadline: u64,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<(u64, Rational, RegionState)>, ProbabilityDocumentError> {
    let mut draws = Vec::new();
    for (delay, weight) in support {
        poll(cancel)?;
        let ticks = time_units(delay, scale).ok_or(ProbabilityDocumentError::Unsupported)?;
        let Some(state) = digital_state_after_delay(
            system, timed, watch, binding, current, caps, scale, deadline, ticks, cancel, meter,
        )?
        else {
            continue;
        };
        draws.push((ticks, meter.copy(weight)?, state));
    }
    // The delay is drawn conditioned on its window, as under a workload.
    condition_on_window(
        draws,
        |_, state| {
            Ok(
                digital_enabled_actions(system, timed, &state.timed, claim, meter)?
                    .iter()
                    .any(|candidate| candidate.identity == action.identity),
            )
        },
        meter,
    )
}

/// The choices of one given identity racing alone at `current`, from its
/// conditioned draws `outcomes`.
struct DigitalDiscreteDelayChoiceRequest<'a, 'c, System, Timed, Claim, WatchKind> {
    system: &'a System,
    timed: &'a Timed,
    claim: &'a Claim,
    watch: &'a WatchKind,
    binding: Option<&'a filament_exact::ObjectReference>,
    action: &'a fsl_eval::simulation::model::Action,
    outcomes: Vec<(u64, Rational, RegionState)>,
    caps: &'a [u64],
    scale: u64,
    deadline: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
    storage: &'a mut u64,
    reached: &'a mut BTreeMap<ProbabilityProductKey, RegionState>,
    pending: &'a mut VecDeque<ProbabilityProductKey>,
}

fn digital_discrete_delay_choice(
    request: DigitalDiscreteDelayChoiceRequest<
        '_,
        '_,
        ModelSystem<'_>,
        TimedSystem<'_, '_>,
        CheckedProbabilisticClaim,
        Watch<'_>,
    >,
) -> Result<(NamedChoices, u64), ProbabilityDocumentError> {
    let DigitalDiscreteDelayChoiceRequest {
        system,
        timed,
        claim,
        watch,
        binding,
        action,
        outcomes,
        caps,
        scale,
        deadline,
        limits,
        cancel,
        meter,
        storage,
        reached,
        pending,
    } = request;
    if outcomes.is_empty() {
        return Ok((Vec::new(), 0));
    }
    let mut choices: Vec<(
        fsl_eval::simulation::model::ScheduledIdentity,
        Vec<ProbabilityEdge>,
    )> = Vec::new();
    let mut edges = 0_u64;
    for (_, delay_probability, delayed) in outcomes {
        if delayed.phase.decided() {
            let target = digital_key(
                system,
                timed,
                binding,
                &delayed,
                caps,
                scale,
                deadline,
                Some(&mut window::Arithmetic {
                    limits,
                    meter,
                    storage,
                    cancel,
                }),
                meter,
            )?;
            admit_region_state(target.clone(), delayed, reached, pending, limits, storage)?;
            append_checker_edge(
                &mut choices,
                &action.identity,
                target,
                delay_probability,
                meter,
            )?;
            edges = edges.saturating_add(1);
            charge_work(meter, cancel, 1)?;
            continue;
        }
        let tied = digital_enabled_actions(system, timed, &delayed.timed, claim, meter)?
            .into_iter()
            .filter(|candidate| {
                candidate.identity == action.identity
                    || discrete_delay(system, &candidate.identity.operation).is_none()
            })
            .collect::<Vec<_>>();
        for (first, chosen) in tied.iter().enumerate() {
            let chosen = &chosen.identity;
            let mut order = Vec::new();
            order
                .try_reserve_exact(tied.len())
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            order.push(chosen);
            order.extend(
                tied.iter()
                    .enumerate()
                    .filter(|(position, _)| *position != first)
                    .map(|(_, candidate)| &candidate.identity),
            );
            let branches = digital_fire_chain(
                system,
                timed,
                claim,
                watch,
                binding,
                &delayed,
                order.iter().copied(),
                caps,
                scale,
                deadline,
                meter,
            )?;
            for (branch_probability, final_state) in branches {
                let target = digital_key(
                    system,
                    timed,
                    binding,
                    &final_state,
                    caps,
                    scale,
                    deadline,
                    Some(&mut window::Arithmetic {
                        limits,
                        meter,
                        storage,
                        cancel,
                    }),
                    meter,
                )?;
                admit_region_state(
                    target.clone(),
                    final_state,
                    reached,
                    pending,
                    limits,
                    storage,
                )?;
                append_checker_edge(
                    &mut choices,
                    chosen,
                    target,
                    meter.mul(&delay_probability, &branch_probability)?,
                    meter,
                )?;
                edges = edges.saturating_add(1);
                charge_work(meter, cancel, 1)?;
            }
        }
    }
    Ok((choices, edges))
}

/// Choices that each fire one identity first, with that identity.
type NamedChoices = Vec<(
    fsl_eval::simulation::model::ScheduledIdentity,
    Vec<ProbabilityEdge>,
)>;

/// What a witness names a choice of the digital every-scheduler graph by.
enum Named {
    /// The identity the choice fires first.
    Fire(fsl_eval::simulation::model::ScheduledIdentity),
    /// A time-passing action.
    Time(crate::ProductAction),
}

impl Named {
    fn action(
        self,
        system: &ModelSystem<'_>,
    ) -> Result<crate::ProductAction, ProbabilityDocumentError> {
        match self {
            Self::Fire(identity) => identity_action(system, &identity),
            Self::Time(action) => Ok(action),
        }
    }
}

/// The `identity` action of a choice that fires `identity` first.
fn identity_action(
    system: &ModelSystem<'_>,
    identity: &fsl_eval::simulation::model::ScheduledIdentity,
) -> Result<crate::ProductAction, ProbabilityDocumentError> {
    crate::Schedule::of(system, identity)
        .map(crate::ProductAction::Identity)
        .map_err(|_| ProbabilityDocumentError::Unsupported)
}

/// A given identity racing at a state, with its conditioned draws: each
/// delay in scaled units, its probability and the state it reaches.
type GivenRacer<'i> = (
    &'i fsl_eval::simulation::model::ScheduledIdentity,
    Vec<(u64, Rational, RegionState)>,
);
type ProductKeyFn<'a> = dyn Fn(
        &RegionState,
        &mut window::Arithmetic<'_, '_>,
    ) -> Result<ProbabilityProductKey, ProbabilityDocumentError>
    + 'a;

/// The one choice of a race among two or more given identities under every
/// scheduler (FR-204 "The every-scheduler race"): every combination of the
/// racers' conditioned draws is an edge of it with the product of their
/// probabilities. The one racer drawing the least delay fires after that
/// delay; when two or more draw it, the edge ends at the tie decision state
/// after the delay, whose picks [`digital_tie_choices`] builds.
struct DigitalConditionedRaceRequest<'a, 'c, 'key, System, Timed, Claim, WatchKind> {
    positive_targets: Option<&'a mut BTreeSet<ProbabilityProductKey>>,
    system: &'a System,
    timed: &'a Timed,
    claim: &'a Claim,
    watch: &'a WatchKind,
    binding: Option<&'a filament_exact::ObjectReference>,
    racers: &'a [GivenRacer<'a>],
    caps: &'a [u64],
    scale: u64,
    deadline: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
    storage: &'a mut u64,
    reached: &'a mut BTreeMap<ProbabilityProductKey, RegionState>,
    pending: &'a mut VecDeque<ProbabilityProductKey>,
    key_of: &'a ProductKeyFn<'key>,
}

#[implements("FR-204-AC-29", "FR-204-AC-47")]
#[implements("FR-877-AC-14", "FR-877-AC-16", "FR-877-AC-17", "FR-877-AC-18")]
#[implements("FR-923-AC-3")]
fn digital_conditioned_race(
    request: DigitalConditionedRaceRequest<
        '_,
        '_,
        '_,
        ModelSystem<'_>,
        TimedSystem<'_, '_>,
        CheckedProbabilisticClaim,
        Watch<'_>,
    >,
) -> Result<(Vec<ProbabilityEdge>, u64), ProbabilityDocumentError> {
    let DigitalConditionedRaceRequest {
        mut positive_targets,
        system,
        timed,
        claim,
        watch,
        binding,
        racers,
        caps,
        scale,
        deadline,
        limits,
        cancel,
        meter,
        storage,
        reached,
        pending,
        key_of,
    } = request;
    let mut choice: Vec<ProbabilityEdge> = Vec::new();
    let mut edges = 0_u64;
    let mut add = |choice: &mut Vec<ProbabilityEdge>,
                   state: RegionState,
                   probability: Rational,
                   reached: &mut BTreeMap<ProbabilityProductKey, RegionState>,
                   pending: &mut VecDeque<ProbabilityProductKey>,
                   storage: &mut u64,
                   meter: &ProbabilityCheck<'_>,
                   positive: bool|
     -> Result<(), ProbabilityDocumentError> {
        let target = key_of(
            &state,
            &mut window::Arithmetic {
                limits,
                meter,
                storage,
                cancel,
            },
        )?;
        if positive {
            if let Some(targets) = positive_targets.as_deref_mut() {
                targets.insert(target.clone());
            }
        }
        admit_region_state(target.clone(), state, reached, pending, limits, storage)?;
        if let Some(edge) = choice.iter_mut().find(|edge| edge.target == target) {
            edge.probability = meter.add(&edge.probability, &probability)?;
        } else {
            choice.push(ProbabilityEdge {
                target,
                probability,
            });
        }
        Ok(())
    };
    // One index per racer into its draws, advanced like a counter.
    let mut draw = vec![0_usize; racers.len()];
    loop {
        charge_work(meter, cancel, 1)?;
        let mut probability = meter.integer(1)?;
        let mut least: Option<u64> = None;
        for (racer, (_, draws)) in racers.iter().enumerate() {
            let (ticks, weight, _) = draws
                .get(draw[racer])
                .ok_or(ProbabilityDocumentError::Malformed)?;
            probability = meter.mul(&probability, weight)?;
            least = Some(least.map_or(*ticks, |best| best.min(*ticks)));
        }
        let least = least.ok_or(ProbabilityDocumentError::Malformed)?;
        let winners: Vec<usize> = (0..racers.len())
            .filter(|racer| racers[*racer].1[draw[*racer]].0 == least)
            .collect();
        let first = *winners.first().ok_or(ProbabilityDocumentError::Malformed)?;
        let (_, _, delayed) = &racers[first].1[draw[first]];
        // A workload commits to the complete ordered race. Expiry during
        // its delay settles the residual without inventing a position,
        // but the terminal key still contains the race's actual post-state.
        let stop_before_fire = delayed.phase.decided()
            && !(matches!(
                watch,
                Watch::Deadline(_) | Watch::Bounded { .. } | Watch::Residual { .. }
            ) && matches!(
                claim.scheduler(),
                filament_checked::model::probabilistic::ProbScheduler::Workload(_)
            ));
        let free_enabled = !stop_before_fire
            && digital_enabled_actions(system, timed, &delayed.timed, claim, meter)?
                .iter()
                .any(|candidate| discrete_delay(system, &candidate.identity.operation).is_none());
        if free_enabled {
            return Err(ProbabilityDocumentError::Unsupported);
        }
        if stop_before_fire {
            add(
                &mut choice,
                delayed.copy(meter)?,
                probability,
                reached,
                pending,
                storage,
                meter,
                least > 0,
            )?;
            edges = edges.saturating_add(1);
        } else if let [winner] = winners.as_slice() {
            for (branch, state) in digital_fire_chain(
                system,
                timed,
                claim,
                watch,
                binding,
                delayed,
                std::iter::once(racers[*winner].0),
                caps,
                scale,
                deadline,
                meter,
            )? {
                add(
                    &mut choice,
                    state,
                    meter.mul(&probability, &branch)?,
                    reached,
                    pending,
                    storage,
                    meter,
                    least > 0,
                )?;
                edges = edges.saturating_add(1);
            }
        } else if matches!(
            claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        ) {
            let weighted = weigh(
                system,
                claim,
                winners.iter().map(|winner| racers[*winner].0),
                meter,
            )?;
            let mut orders = Vec::new();
            weighted_orderings(&weighted, &probability, &mut orders, limits.edges, meter)?;
            for (order, share) in orders {
                for (branch, state) in digital_fire_chain(
                    system,
                    timed,
                    claim,
                    watch,
                    binding,
                    delayed,
                    order.iter().copied(),
                    caps,
                    scale,
                    deadline,
                    meter,
                )? {
                    add(
                        &mut choice,
                        state,
                        meter.mul(&share, &branch)?,
                        reached,
                        pending,
                        storage,
                        meter,
                        least > 0,
                    )?;
                    edges = edges.saturating_add(1);
                }
            }
        } else {
            // A tie: the delay is taken once and the scheduler picks the tied
            // identities one at a time at the tie decision state.
            let decision = RegionState {
                timed: delayed.timed.clone(),
                elapsed: delayed.elapsed,
                phase: delayed.phase.clone(),
                tail: delayed.tail,
                tied: copy_identities(winners.iter().map(|racer| racers[*racer].0), meter)?,
            };
            add(
                &mut choice,
                decision,
                probability,
                reached,
                pending,
                storage,
                meter,
                least > 0,
            )?;
            edges = edges.saturating_add(1);
        }
        let Some(position) =
            (0..racers.len()).find(|racer| draw[*racer].saturating_add(1) < racers[*racer].1.len())
        else {
            break;
        };
        draw[position] += 1;
        draw[..position].iter_mut().for_each(|index| *index = 0);
    }
    Ok((choice, edges))
}

/// The scheduler's picks at the tie decision state `current` (FR-204 "Ties
/// under every scheduler"): one choice per tied identity still enabled there,
/// which applies that identity alone, with each of its draws, at the same
/// instant. The state each draw reaches is a position, and is again a tie
/// decision state over the tied identities not yet applied that are still
/// enabled there, or a running state when none is.
struct DigitalTieChoicesRequest<'a, 'c, 'key, System, Timed, Claim, WatchKind> {
    system: &'a System,
    timed: &'a Timed,
    claim: &'a Claim,
    watch: &'a WatchKind,
    binding: Option<&'a filament_exact::ObjectReference>,
    current: &'a RegionState,
    caps: &'a [u64],
    scale: u64,
    deadline: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
    storage: &'a mut u64,
    reached: &'a mut BTreeMap<ProbabilityProductKey, RegionState>,
    pending: &'a mut VecDeque<ProbabilityProductKey>,
    key_of: &'a ProductKeyFn<'key>,
}

#[implements("FR-204-AC-35")]
fn digital_tie_choices(
    request: DigitalTieChoicesRequest<
        '_,
        '_,
        '_,
        ModelSystem<'_>,
        TimedSystem<'_, '_>,
        CheckedProbabilisticClaim,
        Watch<'_>,
    >,
) -> Result<(NamedChoices, u64), ProbabilityDocumentError> {
    let DigitalTieChoicesRequest {
        system,
        timed,
        claim,
        watch,
        binding,
        current,
        caps,
        scale,
        deadline,
        limits,
        cancel,
        meter,
        storage,
        reached,
        pending,
        key_of,
    } = request;
    let enabled_at = |state: &RegionState| -> Result<Vec<_>, ProbabilityDocumentError> {
        Ok(
            digital_enabled_actions(system, timed, &state.timed, claim, meter)?
                .into_iter()
                .map(|candidate| candidate.identity)
                .collect(),
        )
    };
    let here = enabled_at(current)?;
    let start = RegionState {
        timed: current.timed.clone(),
        elapsed: current.elapsed,
        phase: current.phase.clone(),
        tail: current.tail,
        tied: Vec::new(),
    };
    let mut choices = Vec::new();
    let mut edges = 0_u64;
    for identity in &current.tied {
        charge_work(meter, cancel, 1)?;
        if !here.contains(identity) {
            continue;
        }
        let mut choice: Vec<ProbabilityEdge> = Vec::new();
        for (probability, mut state) in digital_fire_chain(
            system,
            timed,
            claim,
            watch,
            binding,
            &start,
            std::iter::once(identity),
            caps,
            scale,
            deadline,
            meter,
        )? {
            if !state.phase.decided() {
                let enabled = enabled_at(&state)?;
                let mut rest = Vec::new();
                rest.try_reserve_exact(current.tied.len())
                    .map_err(|_| ProbabilityDocumentError::Malformed)?;
                rest.extend(
                    current
                        .tied
                        .iter()
                        .filter(|other| *other != identity && enabled.contains(other)),
                );
                state.tied = copy_identities(rest.into_iter(), meter)?;
            }
            let target = key_of(
                &state,
                &mut window::Arithmetic {
                    limits,
                    meter,
                    storage,
                    cancel,
                },
            )?;
            admit_region_state(target.clone(), state, reached, pending, limits, storage)?;
            if let Some(edge) = choice.iter_mut().find(|edge| edge.target == target) {
                edge.probability = meter.add(&edge.probability, &probability)?;
            } else {
                choice.push(ProbabilityEdge {
                    target,
                    probability,
                });
            }
            edges = edges.saturating_add(1);
        }
        if !choice.is_empty() {
            choices.push((super::refutation::copy_scheduled(identity, meter)?, choice));
        }
    }
    Ok((choices, edges))
}

/// Fire `order` one identity after another from `start`: each one that is
/// still enabled takes every draw of its action, the others are skipped. The
/// result is each branch's probability and state.
#[allow(clippy::too_many_arguments)]
#[implements("FR-877-AC-10", "FR-877-AC-16", "FR-877-AC-17")]
#[implements("FR-921-AC-29")]
fn digital_fire_chain<'a>(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    start: &RegionState,
    order: impl IntoIterator<Item = &'a fsl_eval::simulation::model::ScheduledIdentity>,
    caps: &[u64],
    scale: u64,
    deadline: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<(Rational, RegionState)>, ProbabilityDocumentError> {
    digital_fire_chain_with_admission(
        system, timed, claim, watch, binding, start, order, caps, scale, deadline, meter, None,
    )
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-921-AC-29")]
fn digital_fire_chain_with_admission<'a>(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    start: &RegionState,
    order: impl IntoIterator<Item = &'a fsl_eval::simulation::model::ScheduledIdentity>,
    caps: &[u64],
    scale: u64,
    deadline: u64,
    meter: &ProbabilityCheck<'_>,
    mut work: Option<&mut window::Arithmetic<'_, '_>>,
) -> Result<Vec<(Rational, RegionState)>, ProbabilityDocumentError> {
    let mut branches = Vec::new();
    workload_race::push_branch(&mut branches, work.as_deref_mut(), || {
        Ok((meter.integer(1)?, start.copy(meter)?))
    })?;
    for identity in order {
        let mut next = Vec::new();
        for (branch_probability, state) in branches {
            // The elapsed objective freezes at its first completion, even
            // when a race has further tied identities. The separate source
            // watch still applies the complete ordered race.
            if matches!(watch, Watch::Elapsed(_))
                && elapsed::query(claim).is_some()
                && state.phase.decided()
            {
                workload_race::push_branch(&mut next, work.as_deref_mut(), || {
                    Ok((branch_probability, state))
                })?;
                continue;
            }
            let available = digital_enabled_actions(system, timed, &state.timed, claim, meter)?;
            let Some(enabled) = available
                .iter()
                .find(|candidate| &candidate.identity == identity)
            else {
                workload_race::push_branch(&mut next, work.as_deref_mut(), || {
                    Ok((branch_probability, state))
                })?;
                continue;
            };
            let clocked_steps = timed
                .steps(&state.timed, &mut meter.ctx_mut())
                .map_err(|stop| timed_stop_error(meter, stop))?;
            for draw in &enabled.draws {
                let [(transition, discrete_post)] = draw.successors.as_slice() else {
                    return Err(ProbabilityDocumentError::Unsupported);
                };
                let Some((_, timed_post)) =
                    matching_step(system, &clocked_steps, transition, discrete_post, meter)?
                else {
                    continue;
                };
                workload_race::push_branch(&mut next, work.as_deref_mut(), || {
                    let post = TimedState::new(
                        timed_post.discrete().clone(),
                        ClockValuation::new(
                            reached_clocks(watch, timed_post, caps, scale, meter)?,
                            meter.bounds(),
                            meter.storage(),
                        )
                        .map_err(|stop| meter.stop_error(stop))?,
                    );
                    let (phase, elapsed) = watch.fire(
                        system,
                        binding,
                        post.discrete(),
                        state.phase.clone(),
                        state.elapsed,
                        deadline,
                        &draw.rewards,
                        meter,
                    )?;
                    Ok((
                        meter.mul(&branch_probability, &draw.probability)?,
                        RegionState {
                            timed: post,
                            elapsed,
                            phase,
                            tail: DigitalTail::Running,
                            tied: Vec::new(),
                        },
                    ))
                })?;
            }
        }
        branches = next;
    }
    Ok(branches)
}

/// The unit-delay states from `current`, index `k` being the state after `k`
/// units, and whether the last one repeats forever (ADR-026 TS-2).
struct DigitalTrajectory {
    states: Vec<RegionState>,
    forever: bool,
}

/// The delays after which one identity is enabled (FR-204's window).
struct DigitalWindow {
    identity: fsl_eval::simulation::model::ScheduledIdentity,
    delays: BTreeSet<u64>,
    forever: bool,
    given: Option<Vec<(u64, Rational)>>,
}

impl DigitalWindow {
    fn contains(&self, delay: u64, reached: u64) -> bool {
        self.delays.contains(&delay.min(reached)) && (delay <= reached || self.forever)
    }
}

/// Everything a workload state's expansion reads.
struct WorkloadRun<'a, 'b, 'c> {
    meter: &'a ProbabilityCheck<'c>,
    system: &'a ModelSystem<'b>,
    timed: &'a TimedSystem<'a, 'b>,
    claim: &'a CheckedProbabilisticClaim,
    watch: &'a Watch<'a>,
    binding: Option<&'a filament_exact::ObjectReference>,
    caps: &'a [u64],
    scale: u64,
    deadline: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &'a Cancel,
}

impl WorkloadRun<'_, '_, '_> {
    fn trajectory(
        &self,
        current: &RegionState,
        work: &mut window::Arithmetic<'_, '_>,
    ) -> Result<DigitalTrajectory, ProbabilityDocumentError> {
        let mut states = vec![current.copy(self.meter)?];
        let mut forever = false;
        loop {
            poll(self.cancel)?;
            if states.len() > self.limits.states {
                return Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::States,
                    bound: u64::try_from(self.limits.states).unwrap_or(u64::MAX),
                    actual: u64::try_from(states.len()).unwrap_or(u64::MAX),
                });
            }
            let Some(last) = states.last() else {
                return Err(ProbabilityDocumentError::Malformed);
            };
            let next = if last.phase.decided() {
                // A decided monitor no longer reads the delay, but the
                // product's windows run on until the clocks stop moving.
                let delta = rational_units(1, self.scale, self.meter)?;
                let Some(delayed) = self
                    .timed
                    .delay(&last.timed, &delta, &mut self.meter.ctx_mut())
                    .map_err(|stop| timed_stop_error(self.meter, stop))?
                else {
                    break;
                };
                Some(RegionState {
                    timed: TimedState::new(
                        delayed.discrete().clone(),
                        ClockValuation::new(
                            quantized_clocks(&delayed, self.caps, self.scale, self.meter)?,
                            self.meter.bounds(),
                            self.meter.storage(),
                        )
                        .map_err(|stop| self.meter.stop_error(stop))?,
                    ),
                    elapsed: last
                        .elapsed
                        .saturating_add(1)
                        .min(self.deadline.saturating_add(1)),
                    phase: last.phase.clone(),
                    tail: last.tail,
                    tied: Vec::new(),
                })
            } else {
                digital_state_after_delay(
                    self.system,
                    self.timed,
                    self.watch,
                    self.binding,
                    last,
                    self.caps,
                    self.scale,
                    self.deadline,
                    1,
                    self.cancel,
                    self.meter,
                )?
            };
            let Some(next) = next else {
                break;
            };
            let same = digital_key(
                self.system,
                self.timed,
                self.binding,
                &next,
                self.caps,
                self.scale,
                self.deadline,
                Some(&mut *work),
                self.meter,
            )? == digital_key(
                self.system,
                self.timed,
                self.binding,
                last,
                self.caps,
                self.scale,
                self.deadline,
                Some(&mut *work),
                self.meter,
            )?;
            if same {
                forever = true;
                break;
            }
            states.push(next);
        }
        Ok(DigitalTrajectory { states, forever })
    }

    fn windows(
        &self,
        trajectory: &DigitalTrajectory,
    ) -> Result<Vec<DigitalWindow>, ProbabilityDocumentError> {
        let mut windows: Vec<DigitalWindow> = Vec::new();
        for (delay, state) in trajectory.states.iter().enumerate() {
            let delay = u64::try_from(delay).map_err(|_| ProbabilityDocumentError::Unsupported)?;
            for action in digital_enabled_actions(
                self.system,
                self.timed,
                &state.timed,
                self.claim,
                self.meter,
            )? {
                if let Some(window) = windows
                    .iter_mut()
                    .find(|window| window.identity == action.identity)
                {
                    window.delays.insert(delay);
                    continue;
                }
                let given = match discrete_delay(self.system, &action.identity.operation) {
                    Some(support) => {
                        let mut draws = Vec::new();
                        draws
                            .try_reserve_exact(support.len())
                            .map_err(|_| ProbabilityDocumentError::Malformed)?;
                        for (delay, weight) in support {
                            let units = time_units(delay, self.scale)
                                .ok_or(ProbabilityDocumentError::Unsupported)?;
                            draws.push((units, self.meter.copy(weight)?));
                        }
                        Some(draws)
                    }
                    None => None,
                };
                windows.push(DigitalWindow {
                    identity: action.identity,
                    delays: BTreeSet::from([delay]),
                    forever: false,
                    given,
                });
            }
        }
        if trajectory.forever {
            let last = u64::try_from(trajectory.states.len().saturating_sub(1))
                .map_err(|_| ProbabilityDocumentError::Unsupported)?;
            for window in &mut windows {
                window.forever = window.delays.contains(&last);
            }
        }
        Ok(windows)
    }

    /// The states one race outcome reaches: the state after `delay` units,
    /// then the tied identities in each weighted order while enabled.
    #[implements("FR-921-AC-29")]
    fn race_states(
        &self,
        trajectory: &DigitalTrajectory,
        delay: u64,
        tied: &[&fsl_eval::simulation::model::ScheduledIdentity],
        probability: &Rational,
        mut work: Option<&mut window::Arithmetic<'_, '_>>,
    ) -> Result<Vec<(Rational, RegionState)>, ProbabilityDocumentError> {
        let last = trajectory.states.len().saturating_sub(1);
        let index = usize::try_from(delay).unwrap_or(usize::MAX).min(last);
        let start = trajectory
            .states
            .get(index)
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let weighted = weigh(self.system, self.claim, tied.iter().copied(), self.meter)?;
        let mut orders = Vec::new();
        workload_race::orders(
            &weighted,
            probability,
            &mut orders,
            self.limits.edges,
            work.as_deref_mut(),
            self.meter,
            |index| index,
        )?;
        let mut reached = Vec::new();
        for (order, share) in orders {
            for (branch, state) in digital_fire_chain_with_admission(
                self.system,
                self.timed,
                self.claim,
                self.watch,
                self.binding,
                start,
                order.iter().map(|&index| tied[index]),
                self.caps,
                self.scale,
                self.deadline,
                self.meter,
                work.as_deref_mut(),
            )? {
                workload_race::push_branch(&mut reached, work.as_deref_mut(), || {
                    Ok((self.meter.mul(&share, &branch)?, state))
                })?;
            }
        }
        Ok(reached)
    }

    /// `states` as one choice's edges, each target admitted to the graph.
    #[allow(clippy::too_many_arguments)]
    #[implements("FR-921-AC-7", "FR-921-AC-29")]
    fn choice_of(
        &self,
        states: Vec<(Rational, RegionState)>,
        into: &mut Vec<ProbabilityEdge>,
        reached: &mut BTreeMap<ProbabilityProductKey, RegionState>,
        pending: &mut VecDeque<ProbabilityProductKey>,
        storage: &mut u64,
        meter: &ProbabilityCheck<'_>,
        given_mean: bool,
    ) -> Result<(), ProbabilityDocumentError> {
        for (probability, state) in states {
            // Only the completed step decides whether a hit was transient.
            // A later firing in the same tie can restore the predicate.
            if state.phase == Phase::Passed
                && matches!(
                    self.claim.form(),
                    filament_checked::model::probabilistic::ProbForm::MeanTime { .. }
                )
            {
                return Err(ProbabilityDocumentError::Unsupported);
            }
            let target = digital_key(
                self.system,
                self.timed,
                self.binding,
                &state,
                self.caps,
                self.scale,
                self.deadline,
                Some(&mut window::Arithmetic {
                    limits: self.limits,
                    meter,
                    storage,
                    cancel: self.cancel,
                }),
                meter,
            )?;
            admit_region_state(
                target.clone(),
                state,
                reached,
                pending,
                self.limits,
                storage,
            )?;
            if let Some(edge) = into.iter_mut().find(|edge| edge.target == target) {
                edge.probability = meter.add(&edge.probability, &probability)?;
                if given_mean {
                    check_scalar(&edge.probability, self.limits)?;
                }
            } else {
                into.push(ProbabilityEdge {
                    target,
                    probability,
                });
            }
        }
        Ok(())
    }
}

/// ADR-026 SD-3: a given delay is drawn conditioned on its window. `draws`
/// are the support's delays in digital units with their weights and a value
/// each carries; `inside` says whether the identity is enabled after the
/// delay. The result keeps the delays inside the window, each weight over the
/// total weight inside, and is empty when no mass is inside. The
/// every-scheduler and the workload products both read a given delay here, so
/// one model has one reading.
fn condition_on_window<T>(
    draws: Vec<(u64, Rational, T)>,
    mut inside: impl FnMut(u64, &T) -> Result<bool, ProbabilityDocumentError>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<(u64, Rational, T)>, ProbabilityDocumentError> {
    let mut kept = Vec::new();
    kept.try_reserve_exact(draws.len())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    let mut total = meter.integer(0)?;
    for (delay, weight, carried) in draws {
        if inside(delay, &carried)? {
            total = meter.add(&total, &weight)?;
            kept.push((delay, weight, carried));
        }
    }
    if total.is_zero() {
        return Ok(Vec::new());
    }
    let mut shares = Vec::new();
    shares
        .try_reserve_exact(kept.len())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for (delay, weight, carried) in kept {
        shares.push((delay, meter.div(&weight, &total)?, carried));
    }
    Ok(shares)
}

/// Whether two distributions over product states are the same.
fn same_choice(left: &[ProbabilityEdge], right: &[ProbabilityEdge]) -> bool {
    left.len() == right.len()
        && left
            .iter()
            .zip(right)
            .all(|(a, b)| a.target == b.target && a.probability == b.probability)
}

type DigitalWorkloadChoices = (Vec<Vec<ProbabilityEdge>>, Vec<Vec<crate::ProductAction>>);

/// FR-204's choices of a running state under a workload, each a distribution
/// the workload's weights fix: the race of the identities whose delays
/// `discrete` distributions give (with the scheduler's free delays after the
/// draw when free identities race too, `FreeDelays`), or, when no given
/// delay races, the time-passing choices and one resolution of the free
/// identity enabled now (`WorkloadResolve`).
///
/// Several racing given delays race together: the least draw wins and the
/// workload's weights order the identities tied at it. For claims other than
/// MeanTime, the checker refuses states where the `WorkloadResolve` reading
/// and ADR-026 SD-1 and SD-3 disagree. MeanTime uses the independently
/// enumerated free-delay assignments to rederive infinite-time certificates.
#[allow(clippy::too_many_arguments)]
#[implements("FR-204-AC-5", "FR-204-AC-24", "FR-921-AC-7")]
#[implements("FR-921-AC-29")]
fn digital_workload_choices(
    run: &WorkloadRun<'_, '_, '_>,
    current: &RegionState,
    enabled: &[fsl_eval::simulation::model::Action],
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    reached: &mut BTreeMap<ProbabilityProductKey, RegionState>,
    pending: &mut VecDeque<ProbabilityProductKey>,
) -> Result<DigitalWorkloadChoices, ProbabilityDocumentError> {
    let trajectory = run.trajectory(
        current,
        &mut window::Arithmetic {
            limits: run.limits,
            meter,
            storage,
            cancel: run.cancel,
        },
    )?;
    let windows = run.windows(&trajectory)?;
    let reach = u64::try_from(trajectory.states.len().saturating_sub(1))
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    // Each given delay is drawn conditioned on its window; an identity with no
    // conditioned mass in its window does not race (ADR-026 SD-2, SD-3).
    let mut racers: Vec<(usize, Vec<(u64, Rational)>)> = Vec::new();
    for (index, window) in windows.iter().enumerate() {
        let Some(support) = &window.given else {
            continue;
        };
        let mut draws = Vec::new();
        draws
            .try_reserve_exact(support.len())
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        for (delay, weight) in support {
            draws.push((*delay, meter.copy(weight)?, ()));
        }
        let conditioned =
            condition_on_window(draws, |delay, ()| Ok(window.contains(delay, reach)), meter)?;
        if conditioned.is_empty() {
            continue;
        }
        let mut shares = Vec::new();
        shares
            .try_reserve_exact(conditioned.len())
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        shares.extend(
            conditioned
                .into_iter()
                .map(|(delay, share, ())| (delay, share)),
        );
        racers.push((index, shares));
    }
    let free: Vec<&DigitalWindow> = windows
        .iter()
        .filter(|window| window.given.is_none())
        .collect();
    // The free identities enabled now.
    let free_now: Vec<&fsl_eval::simulation::model::Action> = enabled
        .iter()
        .filter(|action| discrete_delay(run.system, &action.identity.operation).is_none())
        .collect();
    if !matches!(
        &run.claim.form(),
        filament_checked::model::probabilistic::ProbForm::MeanTime { .. }
    ) {
        if free_now.len() >= 2 {
            return Err(ProbabilityDocumentError::WorkloadFreeDelays(
                WorkloadFreeDelayRefusal::ManyFreeEnabled,
            ));
        }
        if reach >= 1 {
            for action in &free_now {
                let closes = windows
                    .iter()
                    .find(|window| window.identity == action.identity)
                    .is_some_and(|window| !window.contains(1, reach));
                if closes {
                    return Err(ProbabilityDocumentError::WorkloadFreeDelays(
                        WorkloadFreeDelayRefusal::ClosesBeforeFiring,
                    ));
                }
            }
        }
    }
    let mut choices: Vec<Vec<ProbabilityEdge>> = Vec::new();
    let mut scheduler_actions: Vec<Vec<crate::ProductAction>> = Vec::new();
    if racers.is_empty() {
        if !free_now.is_empty()
            && matches!(
                &run.claim.form(),
                filament_checked::model::probabilistic::ProbForm::MeanTime { .. }
            )
        {
            // With no given draw, the scheduler chooses one delay for every
            // enabled free identity. Each assignment is one MDP action; a
            // unit-delay transition cannot move an identity past its window.
            let free_windows = free_now
                .iter()
                .map(|action| {
                    windows
                        .iter()
                        .find(|window| window.identity == action.identity)
                        .ok_or(ProbabilityDocumentError::Malformed)
                })
                .collect::<Result<Vec<_>, _>>()?;
            let edge_limit = u64::try_from(run.limits.edges).unwrap_or(u64::MAX);
            let assignments = free_windows.iter().fold(1_u64, |count, window| {
                count.saturating_mul(u64::try_from(window.delays.len()).unwrap_or(u64::MAX))
            });
            if assignments > edge_limit {
                return Err(ProbabilityDocumentError::Limit {
                    limit: ProbabilityDocumentLimit::Edges,
                    bound: edge_limit,
                    actual: assignments,
                });
            }
            let mut positions = vec![0_usize; free_windows.len()];
            loop {
                poll(run.cancel)?;
                let delays = free_windows
                    .iter()
                    .zip(&positions)
                    .map(|(window, position)| {
                        window
                            .delays
                            .iter()
                            .copied()
                            .nth(*position)
                            .ok_or(ProbabilityDocumentError::Malformed)
                    })
                    .collect::<Result<Vec<_>, _>>()?;
                let delay = delays
                    .iter()
                    .copied()
                    .min()
                    .ok_or(ProbabilityDocumentError::Malformed)?;
                let tied = free_windows
                    .iter()
                    .zip(&delays)
                    .filter(|(_, chosen)| **chosen == delay)
                    .map(|(window, _)| &window.identity)
                    .collect::<Vec<_>>();
                let states =
                    run.race_states(&trajectory, delay, &tied, &meter.integer(1)?, None)?;
                let mut choice = Vec::new();
                run.choice_of(states, &mut choice, reached, pending, storage, meter, false)?;
                choices.push(choice);
                scheduler_actions.push(Vec::new());
                charge_work(meter, run.cancel, 1)?;

                let mut position = positions.len();
                let mut advanced = false;
                while position > 0 {
                    position -= 1;
                    positions[position] += 1;
                    if positions[position] < free_windows[position].delays.len() {
                        advanced = true;
                        break;
                    }
                    positions[position] = 0;
                }
                if !advanced {
                    break;
                }
            }
            return Ok((choices, scheduler_actions));
        }
        let time_choices = digital_time_choices(
            run.system,
            run.timed,
            run.watch,
            run.binding,
            current,
            run.caps,
            run.scale,
            run.deadline,
            run.limits,
            run.cancel,
            meter,
            storage,
            reached,
            pending,
            // A window measure under a workload: an enabled free identity fires at
            // a finite delay the scheduler picks, so the run never idles forever
            // with it enabled (QSL-3683 F2, FR-204-AC-54; the producer drops the
            // same move).
            free_now.is_empty() || !matches!(run.watch, Watch::Window(_)),
        )?;
        let (time_actions, time_choices): (Vec<_>, Vec<_>) = time_choices.into_iter().unzip();
        choices.extend(time_choices);
        // A time-lock with no enabled discrete actions has no workload
        // distribution to resolve. Its terminal non-target state is a valid
        // infinite-time branch (FR-921-AC-7), not a zero-weight workload.
        if free_now.is_empty() {
            scheduler_actions.resize_with(choices.len(), Vec::new);
            return Ok((choices, scheduler_actions));
        }
        // The workload resolves the free identity enabled now.
        let weighted = weigh(
            run.system,
            run.claim,
            free_now.iter().map(|action| &action.identity),
            meter,
        )?;
        let shares = operation_shares(&weighted, meter)?;
        let mut resolve = Vec::new();
        for ((identity, _), share) in weighted.iter().zip(&shares) {
            let fired = digital_fire_chain(
                run.system,
                run.timed,
                run.claim,
                run.watch,
                run.binding,
                current,
                std::iter::once(*identity),
                run.caps,
                run.scale,
                run.deadline,
                meter,
            )?;
            let mut states = Vec::new();
            states
                .try_reserve_exact(fired.len())
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            for (probability, state) in fired {
                states.push((meter.mul(share, &probability)?, state));
            }
            run.choice_of(
                states,
                &mut resolve,
                reached,
                pending,
                storage,
                meter,
                false,
            )?;
            charge_work(meter, run.cancel, 1)?;
        }
        // A witness names the action it takes where the scheduler can resolve,
        // so such a state lists the action of each of its choices.
        if let Some(first) = free_now.first().filter(|_| !resolve.is_empty()) {
            choices.push(resolve);
            let schedule = crate::Schedule::of(run.system, &first.identity)
                .map_err(|_| ProbabilityDocumentError::Unsupported)?;
            scheduler_actions.extend(time_actions.into_iter().map(|action| vec![action]));
            scheduler_actions.push(vec![crate::ProductAction::WorkloadResolve {
                schedule,
                delay: 0,
            }]);
        } else {
            scheduler_actions.resize_with(choices.len(), Vec::new);
        }
        return Ok((choices, scheduler_actions));
    }
    let racing: Vec<&fsl_eval::simulation::model::ScheduledIdentity> = racers
        .iter()
        .map(|(index, _)| &windows[*index].identity)
        .collect();
    let mut work = window::Arithmetic {
        limits: run.limits,
        meter,
        storage,
        cancel: run.cancel,
    };
    let given_mean = free.is_empty() && mean_time_query(run.claim).is_some();
    let joint = workload_race::joint_draws(&racers, &mut work, given_mean)?;
    if free.is_empty() {
        // Given delays alone: the least draw wins, ties by the workload's
        // weights; one race, no scheduler choice.
        let mut race = Vec::new();
        for (draws, share) in joint {
            let least = draws
                .iter()
                .copied()
                .min()
                .ok_or(ProbabilityDocumentError::Malformed)?;
            if given_mean {
                workload_race::admit_tie(&mut work, &draws, least)?;
            }
            let states = run.race_states(
                &trajectory,
                least,
                &workload_race::tied_given(&racing, least, &draws)?,
                &share,
                given_mean.then_some(&mut work),
            )?;
            run.choice_of(
                states,
                &mut race,
                reached,
                pending,
                work.storage,
                work.meter,
                given_mean,
            )?;
            charge_work(work.meter, run.cancel, 1)?;
        }
        choices.push(race);
        scheduler_actions.push(Vec::new());
        return Ok((choices, scheduler_actions));
    }
    // FR-204 `FreeDelays`: the scheduler picks every free identity's delay in
    // its window after the given delay is drawn, so a row is one drawn vector
    // of the given delays with its options (one per assignment of the free
    // delays). The action that picks option `a(g)` at each row `g` is one
    // scheduler choice, and its value factors by row
    // (`Σ_g P(g) opt_a Q(g, a)`); the options of a row that are the same
    // distribution are one option.
    let mut per_draw: Vec<Vec<Vec<ProbabilityEdge>>> = Vec::new();
    let mut per_draw_rows: Vec<Vec<Vec<crate::FreeDelayRow>>> = Vec::new();
    for (draws, share) in &joint {
        let draw = draws
            .iter()
            .copied()
            .min()
            .ok_or(ProbabilityDocumentError::Malformed)?;
        let mut assignment = vec![0_usize; free.len()];
        let mut options: Vec<Vec<ProbabilityEdge>> = Vec::new();
        let mut option_rows: Vec<Vec<crate::FreeDelayRow>> = Vec::new();
        'assignments: loop {
            let chosen: Vec<u64> = free
                .iter()
                .zip(&assignment)
                .map(|(window, position)| {
                    window
                        .delays
                        .iter()
                        .copied()
                        .nth(*position)
                        .ok_or(ProbabilityDocumentError::Malformed)
                })
                .collect::<Result<_, _>>()?;
            let least = chosen.iter().copied().fold(draw, u64::min);
            let mut tied = workload_race::tied_given(&racing, least, draws)?;
            for (window, delay) in free.iter().zip(&chosen) {
                if *delay == least {
                    tied.try_reserve(1)
                        .map_err(|_| ProbabilityDocumentError::Malformed)?;
                    tied.push(&window.identity);
                }
            }
            let states = run.race_states(&trajectory, least, &tied, share, None)?;
            let mut option = Vec::new();
            run.choice_of(states, &mut option, reached, pending, storage, meter, false)?;
            let mut given = Vec::new();
            given
                .try_reserve_exact(racing.len().min(draws.len()))
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            for (identity, delay) in racing.iter().zip(draws) {
                given.push((super::refutation::copy_scheduled(identity, meter)?, *delay));
            }
            let mut free_row = Vec::new();
            free_row
                .try_reserve_exact(free.len().min(chosen.len()))
                .map_err(|_| ProbabilityDocumentError::Malformed)?;
            for (window, delay) in free.iter().zip(&chosen) {
                free_row.push((
                    super::refutation::copy_scheduled(&window.identity, meter)?,
                    crate::FreeDelay::Tick(*delay),
                ));
            }
            let row = crate::FreeDelayRow {
                given,
                free: free_row,
            };
            if let Some(index) = options.iter().position(|seen| same_choice(seen, &option)) {
                option_rows[index].push(row);
            } else {
                options.push(option);
                option_rows.push(vec![row]);
            }
            charge_work(meter, run.cancel, 1)?;
            let mut position = free.len();
            loop {
                if position == 0 {
                    break 'assignments;
                }
                position -= 1;
                assignment[position] += 1;
                if assignment[position] < free[position].delays.len() {
                    break;
                }
                assignment[position] = 0;
            }
        }
        per_draw.push(options);
        per_draw_rows.push(option_rows);
    }
    // The checker's graph states list their choices, so the scheduler's
    // choices are listed here: every function from a drawn delay to one of its
    // options. The edge limit is checked against the edges of the listing
    // before any choice is built, never against a count of choices.
    let mut functions = 1_u64;
    let mut edges_per_function = 0_u64;
    for options in &per_draw {
        let count = u64::try_from(options.len()).unwrap_or(u64::MAX);
        functions = functions.saturating_mul(count);
        let widest = options.iter().map(Vec::len).max().unwrap_or(0);
        edges_per_function =
            edges_per_function.saturating_add(u64::try_from(widest).unwrap_or(u64::MAX));
    }
    let edges = functions.saturating_mul(edges_per_function.max(1));
    let edge_limit = u64::try_from(run.limits.edges).unwrap_or(u64::MAX);
    if functions > 1 && edges > edge_limit {
        return Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::Edges,
            bound: edge_limit,
            actual: edges,
        });
    }
    let mut picked = vec![0_usize; per_draw.len()];
    let mut listed = 0_u64;
    loop {
        poll(run.cancel)?;
        let mut choice: Vec<ProbabilityEdge> = Vec::new();
        for (options, position) in per_draw.iter().zip(&picked) {
            for edge in &options[*position] {
                if let Some(existing) = choice.iter_mut().find(|e| e.target == edge.target) {
                    existing.probability = meter.add(&existing.probability, &edge.probability)?;
                } else {
                    choice
                        .try_reserve(1)
                        .map_err(|_| ProbabilityDocumentError::Malformed)?;
                    choice.push(ProbabilityEdge {
                        target: edge.target.clone(),
                        probability: meter.copy(&edge.probability)?,
                    });
                }
            }
        }
        listed = listed.saturating_add(u64::try_from(choice.len()).unwrap_or(u64::MAX));
        if listed > edge_limit {
            return Err(ProbabilityDocumentError::Limit {
                limit: ProbabilityDocumentLimit::Edges,
                bound: edge_limit,
                actual: listed,
            });
        }
        choices.push(choice);
        let mut rows = vec![Vec::new()];
        for (options, position) in per_draw_rows.iter().zip(&picked) {
            let mut next = Vec::new();
            for prefix in rows {
                for row in &options[*position] {
                    let mut combined = Vec::new();
                    combined
                        .try_reserve_exact(prefix.len().saturating_add(1))
                        .map_err(|_| ProbabilityDocumentError::Malformed)?;
                    combined.extend(prefix.iter().copied());
                    combined.push(row);
                    next.try_reserve(1)
                        .map_err(|_| ProbabilityDocumentError::Malformed)?;
                    next.push(combined);
                }
            }
            rows = next;
        }
        let mut actions = Vec::new();
        actions
            .try_reserve_exact(rows.len())
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        for rows in &rows {
            actions.push(
                source_action::free_delays(
                    run.system,
                    rows,
                    filament_semantic_value::identity_limits::IdentityLimits {
                        input_bytes: run.limits.bytes,
                    },
                    &meter.ctx(),
                )
                .map_err(|error| key_error(meter, error))?,
            );
        }
        scheduler_actions.push(actions);
        let mut position = picked.len();
        loop {
            if position == 0 {
                return Ok((choices, scheduler_actions));
            }
            position -= 1;
            picked[position] += 1;
            if picked[position] < per_draw[position].len() {
                break;
            }
            picked[position] = 0;
        }
    }
}

/// The time-passing choices of a running state that no identity races from:
/// the next distinct unit delay and, where the state may idle, the idle
/// delay, each with the action a witness names it by.
#[allow(clippy::too_many_arguments)]
#[implements("FR-204-AC-5")]
fn digital_time_choices(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    current: &RegionState,
    caps: &[u64],
    key_scale: u64,
    deadline: u64,
    limits: ProbabilityDocumentLimits,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
    storage: &mut u64,
    reached: &mut BTreeMap<ProbabilityProductKey, RegionState>,
    pending: &mut VecDeque<ProbabilityProductKey>,
    idle: bool,
) -> Result<Vec<(crate::ProductAction, Vec<ProbabilityEdge>)>, ProbabilityDocumentError> {
    let mut choices = Vec::new();
    if let Some((delayed_key, delayed)) = next_digital_delay(
        system,
        timed,
        watch,
        binding,
        current,
        caps,
        key_scale,
        deadline,
        cancel,
        &mut window::Arithmetic {
            limits,
            meter,
            storage,
            cancel,
        },
    )? {
        admit_region_state(
            delayed_key.clone(),
            delayed,
            reached,
            pending,
            limits,
            storage,
        )?;
        let edge = ProbabilityEdge {
            target: delayed_key,
            probability: meter.integer(1)?,
        };
        choices.push((crate::ProductAction::UnitDelay, vec![edge]));
        charge_work(meter, cancel, 1)?;
    }
    let invariants = timed
        .invariants(current.timed.discrete(), &mut meter.ctx_mut())
        .map_err(|stop| timed_stop_error(meter, stop))?;
    let urgent = timed
        .is_urgent(current.timed.discrete(), &mut meter.ctx_mut())
        .map_err(|stop| timed_stop_error(meter, stop))?;
    if idle && invariants.is_empty() && !urgent {
        if let Some((target, idle)) = digital_idle_delay(
            system,
            timed,
            watch,
            binding,
            current,
            caps,
            key_scale,
            deadline,
            &mut window::Arithmetic {
                limits,
                meter,
                storage,
                cancel,
            },
        )? {
            admit_region_state(target.clone(), idle, reached, pending, limits, storage)?;
            let edge = ProbabilityEdge {
                target,
                probability: meter.integer(1)?,
            };
            choices.push((crate::ProductAction::EnterIdleDelay, vec![edge]));
            charge_work(meter, cancel, 1)?;
        }
    }
    Ok(choices)
}

fn append_checker_edge(
    choices: &mut Vec<(
        fsl_eval::simulation::model::ScheduledIdentity,
        Vec<ProbabilityEdge>,
    )>,
    identity: &fsl_eval::simulation::model::ScheduledIdentity,
    target: ProbabilityProductKey,
    probability: Rational,
    meter: &ProbabilityCheck<'_>,
) -> Result<(), ProbabilityDocumentError> {
    let Some((_, edges)) = choices
        .iter_mut()
        .find(|(existing, _)| existing == identity)
    else {
        choices
            .try_reserve(1)
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        choices.push((
            super::refutation::copy_scheduled(identity, meter)?,
            vec![ProbabilityEdge {
                target,
                probability,
            }],
        ));
        return Ok(());
    };
    if let Some(edge) = edges.iter_mut().find(|edge| edge.target == target) {
        edge.probability = meter.add(&edge.probability, &probability)?;
    } else {
        edges
            .try_reserve(1)
            .map_err(|_| ProbabilityDocumentError::Malformed)?;
        edges.push(ProbabilityEdge {
            target,
            probability,
        });
    }
    Ok(())
}

/// Read only the cause observed by the evaluator. A new poll here could
/// replace a refusal that occurred before cancellation.
#[implements("FR-921-AC-29")]
/// An expansion stop as the error that carries it: a kernel stop is the
/// check's stop record, any other stop the build issue that keeps it. Never
/// a verdict or an unsupported row.
pub(super) fn expansion_stop(
    meter: &ProbabilityCheck<'_>,
    stop: fsl_eval::simulation::ExpansionFailure,
) -> ProbabilityDocumentError {
    match stop {
        fsl_eval::simulation::ExpansionFailure::Stopped(record) => {
            ProbabilityDocumentError::Stopped(Box::new(record))
        }
        stop @ (fsl_eval::simulation::ExpansionFailure::Allocation { .. }
        | fsl_eval::simulation::ExpansionFailure::Fault(_)) => {
            ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::Expansion(stop)))
        }
    }
}

/// Bounded copies of every value of `values`, reserved before growth.
pub(super) fn copies(
    meter: &ProbabilityCheck<'_>,
    values: &[Rational],
) -> Result<Vec<Rational>, ProbabilityDocumentError> {
    let mut copies = Vec::new();
    copies
        .try_reserve_exact(values.len())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for value in values {
        copies.push(meter.copy(value)?);
    }
    Ok(copies)
}

/// `len` exact zeros, reserved before growth.
pub(super) fn zeros(
    meter: &ProbabilityCheck<'_>,
    len: usize,
) -> Result<Vec<Rational>, ProbabilityDocumentError> {
    let mut zeros = Vec::new();
    zeros
        .try_reserve_exact(len)
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for _ in 0..len {
        zeros.push(meter.integer(0)?);
    }
    Ok(zeros)
}

/// Whether an exact value is above zero, read from its sign alone.
pub(super) fn is_positive(value: &Rational) -> bool {
    !value.is_zero() && !value.numerator().is_negative()
}

/// Whether an exact value is below zero, read from its sign alone.
pub(super) fn is_negative(value: &Rational) -> bool {
    value.numerator().is_negative()
}

/// A timed operation's stop: a kernel or expansion stop is the check's stop
/// record; a semantic refusal keeps the shared timed mapping.
pub(super) fn timed_stop_error(
    meter: &ProbabilityCheck<'_>,
    stop: fsl_eval::simulation::model::TimedStop,
) -> ProbabilityDocumentError {
    use fsl_eval::simulation::model::TimedStop;
    match stop {
        TimedStop::Expansion(stop) => expansion_stop(meter, stop),
        TimedStop::PredicateStopped(stop) => meter.stop_error(stop),
        refusal => super::reset_long_run::timed_stop(refusal, meter),
    }
}

/// A model key refusal outside a key admission: a stop is the check's stop
/// record, an encoding refusal its own error, anything else unsupported.
pub(super) fn key_error(
    meter: &ProbabilityCheck<'_>,
    error: fsl_eval::simulation::model::ModelKeyError,
) -> ProbabilityDocumentError {
    use fsl_eval::simulation::model::ModelKeyError;
    use fsl_semantics::model::object_environment::ReferenceOriginProjectionError as Origin;
    match error {
        ModelKeyError::Stopped(stop) => meter.stop_record_error(stop),
        ModelKeyError::Origins(Origin::Stopped(stop)) => meter.stop_error(stop),
        ModelKeyError::Encoding(refusal) => ProbabilityDocumentError::KeyEncoding(refusal),
        ModelKeyError::SizeOverflow | ModelKeyError::Origins(Origin::SizeOverflow) => {
            ProbabilityDocumentError::KeySizeOverflow
        }
        ModelKeyError::KernelFailure(failure) => {
            ProbabilityDocumentError::Kernel(Box::new(failure.0))
        }
        _ => ProbabilityDocumentError::Unsupported,
    }
}

/// The canonical key bytes of the discrete `state`.
///
/// # Errors
///
/// The check's stop record when the key reaches a bound, or the key's
/// encoding refusal.
pub(super) fn discrete_key(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<u8>, ProbabilityDocumentError> {
    system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &meter.ctx(),
        )
        .map(|(bytes, _)| bytes)
        .map_err(|error| state_key_error(meter, error))
}

/// Whether two discrete states have the same key. A state whose key has no
/// encoding is the same as no other state; a stop is the check's stop record.
///
/// # Errors
///
/// The check's stop record when a key reaches a bound.
pub(super) fn same_discrete(
    system: &ModelSystem<'_>,
    left: &ModelSimState,
    right: &ModelSimState,
    meter: &ProbabilityCheck<'_>,
) -> Result<bool, ProbabilityDocumentError> {
    let key = |state| match discrete_key(system, state, meter) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(ProbabilityDocumentError::KeyEncoding(_)) => Ok(None),
        Err(error) => Err(error),
    };
    let Some(left) = key(left)? else {
        return Ok(false);
    };
    Ok(key(right)?.is_some_and(|right| right == left))
}

/// The clocked step that takes `transition` to the discrete `post`, if any.
///
/// # Errors
///
/// The check's stop record when a state key reaches a bound.
pub(super) fn matching_step<'s>(
    system: &ModelSystem<'_>,
    steps: &'s [(fsl_eval::simulation::model::GuardedStep, TimedState)],
    transition: &filament_semantic_value::model_transition::ModelTransition,
    post: &ModelSimState,
    meter: &ProbabilityCheck<'_>,
) -> Result<
    Option<&'s (fsl_eval::simulation::model::GuardedStep, TimedState)>,
    ProbabilityDocumentError,
> {
    for entry in steps {
        if entry.0.transition() == transition
            && same_discrete(system, entry.1.discrete(), post, meter)?
        {
            return Ok(Some(entry));
        }
    }
    Ok(None)
}

/// A state key refusal: a stop is the check's stop record.
pub(super) fn state_key_error(
    meter: &ProbabilityCheck<'_>,
    error: fsl_eval::simulation::StateKeyError,
) -> ProbabilityDocumentError {
    match error {
        fsl_eval::simulation::StateKeyError::Stopped(stop) => meter.stop_record_error(stop),
        fsl_eval::simulation::StateKeyError::NotAStop(failure) => {
            ProbabilityDocumentError::Build(Box::new(crate::ExactProbBuildIssue::Expansion(
                crate::state_key_failure(failure),
            )))
        }
        fsl_eval::simulation::StateKeyError::Encoding(refusal) => {
            ProbabilityDocumentError::KeyEncoding(refusal)
        }
    }
}

/// A refused timed subject: a stop or cancellation, during placement or the
/// bound check before it, stays one; a construction fault or failed allocation
/// is a build failure; any other refusal is an unsupported subject.
#[implements("FR-281-AC-6")]
pub(super) fn timed_refusal(
    meter: &ProbabilityCheck<'_>,
    refusal: fsl_eval::simulation::model::TimedSubjectRefusal,
) -> ProbabilityDocumentError {
    use fsl_eval::simulation::model::TimedSubjectRefusal;
    use fsl_eval::simulation::NotSimulated;
    match refusal {
        TimedSubjectRefusal::Construction(stop) => expansion_stop(meter, stop),
        TimedSubjectRefusal::NotSimulated(NotSimulated::Stopped(record)) => {
            meter.stop_record_error(record)
        }
        TimedSubjectRefusal::Cancelled(cause) => {
            meter.stop_error(filament_exact::Stop::Cancelled { cause })
        }
        _ => ProbabilityDocumentError::Unsupported,
    }
}

fn expansion_error(cancel: &Cancel) -> ProbabilityDocumentError {
    match cancel.tripped() {
        Some(cause) => ProbabilityDocumentError::Cancelled(cause),
        None => ProbabilityDocumentError::Unsupported,
    }
}

#[implements("FR-921-AC-29")]
fn digital_actions(
    system: &ModelSystem<'_>,
    state: &TimedState,
    claim: &CheckedProbabilisticClaim,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<fsl_eval::simulation::model::Action>, ProbabilityDocumentError> {
    let actions = system
        .actions(state.discrete(), &mut meter.ctx_mut())
        .map_err(|stop| expansion_stop(meter, stop))?
        .map_err(|_| ProbabilityDocumentError::Unsupported)?;
    admit_workload(system, claim, &actions)?;
    Ok(actions)
}

#[implements("FR-921-AC-29")]
fn digital_enabled_actions(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    state: &TimedState,
    claim: &CheckedProbabilisticClaim,
    meter: &ProbabilityCheck<'_>,
) -> Result<Vec<fsl_eval::simulation::model::Action>, ProbabilityDocumentError> {
    let actions = digital_actions(system, state, claim, meter)?;
    let clocked_steps = timed
        .steps(state, &mut meter.ctx_mut())
        .map_err(|stop| timed_stop_error(meter, stop))?;
    // An action is enabled when one of its successors is a clocked step's
    // post-state; a successor whose key the system refuses matches none, and
    // a stop is the check's stop.
    let mut enabled = Vec::new();
    enabled
        .try_reserve_exact(actions.len())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for action in actions {
        let mut matched = false;
        'draws: for draw in &action.draws {
            for (transition, discrete_post) in &draw.successors {
                if matching_step(system, &clocked_steps, transition, discrete_post, meter)?
                    .is_some()
                {
                    matched = true;
                    break 'draws;
                }
            }
        }
        if matched {
            enabled.push(action);
        }
    }
    Ok(enabled)
}

#[allow(clippy::too_many_arguments)]
#[implements("FR-204-AC-21")]
#[implements("FR-877-AC-17")]
fn digital_state_after_delay(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    current: &RegionState,
    caps: &[u64],
    scale: u64,
    deadline: u64,
    ticks: u64,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<RegionState>, ProbabilityDocumentError> {
    if matches!(watch, Watch::Source) {
        poll(cancel)?;
        let Some(delayed) = timed
            .delay(
                &current.timed,
                &rational_units(ticks, scale, meter)?,
                &mut meter.ctx_mut(),
            )
            .map_err(|stop| timed_stop_error(meter, stop))?
        else {
            return Ok(None);
        };
        return Ok(Some(RegionState {
            timed: TimedState::new(
                delayed.discrete().clone(),
                ClockValuation::new(
                    quantized_clocks(&delayed, caps, scale, meter)?,
                    meter.bounds(),
                    meter.storage(),
                )
                .map_err(|stop| meter.stop_error(stop))?,
            ),
            elapsed: 0,
            phase: Phase::Unmeasured,
            tail: current.tail,
            tied: Vec::new(),
        }));
    }
    let delta = rational_units(1, scale, meter)?;
    let mut state = current.copy(meter)?;
    for _ in 0..ticks {
        poll(cancel)?;
        let Some(delayed) = timed
            .delay(&state.timed, &delta, &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?
        else {
            return Ok(None);
        };
        let elapsed = state
            .elapsed
            .saturating_add(1)
            .min(deadline.saturating_add(1));
        let delayed = TimedState::new(
            delayed.discrete().clone(),
            ClockValuation::new(
                quantized_clocks(&delayed, caps, scale, meter)?,
                meter.bounds(),
                meter.storage(),
            )
            .map_err(|stop| meter.stop_error(stop))?,
        );
        let (phase, elapsed) = watch.delay(
            system,
            binding,
            delayed.discrete(),
            state.phase.clone(),
            elapsed,
            deadline,
            meter,
        )?;
        state = RegionState {
            timed: delayed,
            elapsed,
            phase,
            tail: current.tail,
            tied: Vec::new(),
        };
    }
    Ok(Some(state))
}

/// The delay to the next region of a state, keyed: the symbolic time successor
/// of the model clocks, and for the window monitor of the model clocks and
/// the obligation clocks together (FR-922).
#[allow(
    clippy::too_many_arguments,
    reason = "timed certificate checks bind the subject and claim with independent scale, accounting, storage, and cancellation limits"
)]
#[implements("FR-204-AC-21", "FR-922-AC-4")]
fn next_region_delay(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    current: &RegionState,
    caps: &[u64],
    base_scale: u64,
    subdivisions: u64,
    scale: u64,
    deadline: u64,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<(ProbabilityProductKey, RegionState)>, ProbabilityDocumentError> {
    if matches!(watch, Watch::Residual { .. }) {
        return next_window_delay(
            system,
            timed,
            watch,
            binding,
            current,
            caps,
            base_scale,
            subdivisions,
            scale,
            deadline,
            cancel,
            meter,
        );
    }
    next_symbolic_delay(
        system,
        timed,
        watch,
        binding,
        current,
        caps,
        base_scale,
        subdivisions,
        scale,
        deadline,
        cancel,
        meter,
    )
}

/// The state after the delay to the time successor of a window state's joint
/// region of model and obligation clocks, keyed, or `None` when no delay is
/// admissible or the region is its own successor (FR-922-AC-10). The
/// successor's representative gives every clock its exact value, one more
/// part a unit than the region has fraction classes, so no grid bounds the
/// classes.
#[allow(clippy::too_many_arguments)]
#[implements("FR-922-AC-10")]
fn next_window_delay(
    system: &ModelSystem<'_>,
    timed: &TimedSystem<'_, '_>,
    watch: &Watch<'_>,
    binding: Option<&filament_exact::ObjectReference>,
    current: &RegionState,
    caps: &[u64],
    base_scale: u64,
    subdivisions: u64,
    scale: u64,
    deadline: u64,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<(ProbabilityProductKey, RegionState)>, ProbabilityDocumentError> {
    poll(cancel)?;
    // `TimedSystem::delay` admits no delay under a tick source; the region
    // route is dense time only.
    if *timed.source().source() != filament_checked::model::temporal::TimeSourceKind::Dense
        || timed
            .is_urgent(current.timed.discrete(), &mut meter.ctx_mut())
            .map_err(|stop| timed_stop_error(meter, stop))?
    {
        return Ok(None);
    }
    let (Watch::Residual { clause, .. }, Phase::Residual(owed)) = (watch, &current.phase) else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let (places, placed) = residual::place(
        clause,
        current.timed.clocks().values(),
        caps,
        scale,
        owed,
        meter,
    )?
    .ok_or(ProbabilityDocumentError::Malformed)?;
    let (next_places, next_owed) = residual::after_delay(clause, caps, &places, &placed)
        .ok_or(ProbabilityDocumentError::Malformed)?;
    if next_places == places && next_owed == placed {
        return Ok(None);
    }
    let (clocks, aged) = residual::lift(&next_places, caps, scale, &next_owed, meter)?
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    let moved = TimedState::new(
        current.timed.discrete().clone(),
        ClockValuation::new(clocks, meter.bounds(), meter.storage())
            .map_err(|stop| meter.stop_error(stop))?,
    );
    if timed
        .broken_invariant(&moved, &mut meter.ctx_mut())
        .map_err(|stop| timed_stop_error(meter, stop))?
        .is_some()
    {
        return Ok(None);
    }
    let reached = RegionState {
        timed: moved,
        elapsed: current.elapsed,
        phase: Phase::Residual(aged),
        tail: current.tail,
        tied: Vec::new(),
    };
    let key = region_key(
        system,
        timed,
        watch.clause(),
        binding,
        &reached,
        caps,
        base_scale,
        subdivisions,
        scale,
        deadline,
        meter,
    )?;
    Ok(Some((key, reached)))
}

/// The window state after a delay of `units` plain-LCD units: every clock and
/// obligation ages by the same exact amount and the obligations past their
/// window expire. A delay is not a position, so nothing is read in it.
#[allow(clippy::too_many_arguments)]
#[implements("FR-922-AC-10")]
fn window_state_after_delay(
    timed: &TimedSystem<'_, '_>,
    watch: &Watch<'_>,
    current: &RegionState,
    caps: &[u64],
    scale: u64,
    units: u64,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<RegionState>, ProbabilityDocumentError> {
    poll(cancel)?;
    let (Watch::Residual { clause, .. }, Phase::Residual(owed)) = (watch, &current.phase) else {
        return Err(ProbabilityDocumentError::Malformed);
    };
    let delta = rational_units(units, scale, meter)?;
    let Some(delayed) = timed
        .delay(&current.timed, &delta, &mut meter.ctx_mut())
        .map_err(|stop| timed_stop_error(meter, stop))?
    else {
        return Ok(None);
    };
    let clocks = reached_clocks(watch, &delayed, caps, scale, meter)?;
    let aged = residual::aged(owed, &delta, meter)?;
    let (_, placed) = residual::place(clause, &clocks, caps, scale, &aged, meter)?
        .ok_or(ProbabilityDocumentError::Malformed)?;
    Ok(Some(RegionState {
        timed: TimedState::new(
            delayed.discrete().clone(),
            ClockValuation::new(clocks, meter.bounds(), meter.storage())
                .map_err(|stop| meter.stop_error(stop))?,
        ),
        elapsed: current.elapsed,
        phase: Phase::Residual(placed),
        tail: DigitalTail::Running,
        tied: Vec::new(),
    }))
}

fn admit_region_state(
    key: ProbabilityProductKey,
    state: RegionState,
    reached: &mut BTreeMap<ProbabilityProductKey, RegionState>,
    pending: &mut VecDeque<ProbabilityProductKey>,
    limits: ProbabilityDocumentLimits,
    storage: &mut u64,
) -> Result<(), ProbabilityDocumentError> {
    if reached.contains_key(&key) {
        return Ok(());
    }
    let required = u64::try_from(reached.len())
        .unwrap_or(u64::MAX)
        .saturating_add(1);
    if required > u64::try_from(limits.states).unwrap_or(u64::MAX) {
        return Err(ProbabilityDocumentError::Limit {
            limit: ProbabilityDocumentLimit::States,
            bound: u64::try_from(limits.states).unwrap_or(u64::MAX),
            actual: required,
        });
    }
    reserve_storage(
        storage,
        key.as_bytes()
            .len()
            .saturating_add(std::mem::size_of::<(ProbabilityProductKey, RegionState)>()),
        limits,
    )?;
    reached.insert(key.clone(), state);
    pending.push_back(key);
    Ok(())
}

pub(super) fn reserve_storage(
    storage: &mut u64,
    bytes: usize,
    limits: ProbabilityDocumentLimits,
) -> Result<(), ProbabilityDocumentError> {
    let actual = storage.saturating_add(u64::try_from(bytes).unwrap_or(u64::MAX));
    if actual > limits.storage_bytes {
        return Err(exceeded(
            ProbabilityDocumentLimit::StorageBytes,
            limits.storage_bytes,
            actual,
        ));
    }
    *storage = actual;
    Ok(())
}

fn insert_checker_state(
    key: ProbabilityProductKey,
    state: CheckerState,
    states: &mut BTreeMap<ProbabilityProductKey, CheckerState>,
    storage: &mut u64,
    limits: ProbabilityDocumentLimits,
) -> Result<(), ProbabilityDocumentError> {
    let edge_count = state.choices.iter().map(Vec::len).sum::<usize>();
    let bytes = key
        .as_bytes()
        .len()
        .saturating_add(std::mem::size_of::<(ProbabilityProductKey, CheckerState)>())
        .saturating_add(
            state
                .choices
                .len()
                .saturating_mul(std::mem::size_of::<Vec<ProbabilityEdge>>()),
        )
        .saturating_add(edge_count.saturating_mul(std::mem::size_of::<ProbabilityEdge>()));
    reserve_storage(storage, bytes, limits)?;
    states.insert(key, state);
    Ok(())
}

pub(super) fn charge_work(
    meter: &ProbabilityCheck<'_>,
    cancel: &Cancel,
    units: u64,
) -> Result<(), ProbabilityDocumentError> {
    poll(cancel)?;
    meter.visit_edges(usize::try_from(units).unwrap_or(usize::MAX))
}

/// Each clock place's cap (FR-196 "Canonical probability product key"): one
/// plus the largest scaled constant its value is compared with, in its clock
/// field or in one a collection write carries it into.
#[implements("FR-196-AC-6", "FR-204-AC-45")]
fn place_caps(
    timed: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
    scale: u64,
) -> Result<Vec<u64>, ProbabilityDocumentError> {
    place_caps_with_admission(timed, scale, &mut |_, _| Ok(()))
}

#[implements("FR-196-AC-6", "FR-204-AC-45")]
pub(super) fn place_caps_with_admission(
    timed: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
    scale: u64,
    admit: &mut impl FnMut(usize, usize) -> Result<(), ProbabilityDocumentError>,
) -> Result<Vec<u64>, ProbabilityDocumentError> {
    admit(
        1,
        timed
            .model()
            .clocks()
            .len()
            .saturating_mul(std::mem::size_of::<u64>()),
    )?;
    let mut largest = vec![0_u64; timed.model().clocks().len()];
    for constraint in crate::timed::clock_constraints_with_budget(timed, admit)? {
        let numeric_bytes = constraint
            .bound()
            .numerator()
            .magnitude_bits()
            .checked_add(64)
            .zip(Some(constraint.bound().denominator().magnitude_bits()))
            .and_then(|(numerator, denominator)| {
                numerator.div_ceil(32).checked_add(denominator.div_ceil(32))
            })
            .and_then(|words| words.checked_mul(4))
            .and_then(|bytes| usize::try_from(bytes).ok())
            .ok_or(ProbabilityDocumentError::KeySizeOverflow)?;
        admit(1, numeric_bytes)?;
        let constant =
            time_units(constraint.bound(), scale).ok_or(ProbabilityDocumentError::Unsupported)?;
        let entry = largest
            .get_mut(constraint.clock().index())
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        *entry = (*entry).max(constant);
    }
    crate::timed::follow_carries_with_budget(timed, &mut largest, admit)?;
    admit(
        timed.places().len(),
        timed
            .places()
            .len()
            .saturating_mul(std::mem::size_of::<u64>()),
    )?;
    timed
        .places()
        .iter()
        .map(|place| {
            largest
                .get(place.clock().index())
                .and_then(|largest| largest.checked_add(1))
                .ok_or(ProbabilityDocumentError::Unsupported)
        })
        .collect()
}

/// The checker derives the route from the checked clock constraints and
/// temporal intervals; the objective's route string is never authoritative.
#[implements("FR-1042-AC-11")]
fn region_route(
    timed: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
) -> bool {
    clock_constraints(timed).into_iter().any(|constraint| {
        matches!(
            constraint.op(),
            filament_checked::model::task::ClockOp::Less
                | filament_checked::model::task::ClockOp::Greater
        )
    }) || matches!(&claim.form(), filament_checked::model::probabilistic::ProbForm::MeanTime { until, .. } if until.clock_parts().into_iter().flatten().any(|part| part.clocks().iter().any(|constraint| matches!(constraint.op(), filament_checked::model::task::ClockOp::Less | filament_checked::model::task::ClockOp::Greater))))
        || elapsed::query(claim).is_some_and(|query| matches!(query.bound, Bound::AtLeast(_)))
        || matches!(
            &claim.form(),
            filament_checked::model::probabilistic::ProbForm::Probability {
                event: filament_checked::model::probabilistic::Event::Formula { formula, .. },
                ..
            } if formula.formula().nodes().iter().any(|node| match node {
                filament_checked::model::temporal::FormulaNode::Unary {
                    interval: Some(filament_checked::model::temporal::CheckedInterval::Timed(interval)),
                    ..
                }
                | filament_checked::model::temporal::FormulaNode::Binary {
                    interval: Some(filament_checked::model::temporal::CheckedInterval::Timed(interval)),
                    ..
                } => !interval.upper_closed() || !interval.lower_closed(),
                _ => false,
            })
        )
}

/// Whether the claim is a bounded deadline event over a clock (no elapsed
/// measure): the one form whose document scale is the plain LCD.
fn plain_deadline_form(claim: &CheckedProbabilisticClaim) -> bool {
    use filament_checked::model::probabilistic::Event;
    use filament_checked::model::probabilistic::ProbForm;
    if elapsed::query(claim).is_some() {
        return false;
    }
    let ProbForm::Probability {
        event:
            Event::Formula {
                formula,
                timed_horizon: Some(_),
                ..
            },
        ..
    } = &claim.form()
    else {
        return false;
    };
    // One closed `[0, D]` operator over state predicates at the root: a `not`,
    // `and`, `or` or `implies` over it, a nested monitor, a window opening
    // later and a window with an open end are read by the window monitor
    // (FR-204-AC-58, "Form shapes").
    plain_window(formula)
}

/// The integer grid the checker walks: the document's `scale` refined by the
/// checker's own region subdivisions for a plain deadline form on the region
/// route (FR-920), the document's scale otherwise; a window form keeps the
/// document's scale and the exact ages of its clocks (FR-922).
fn grid_scale(
    timed: &TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    route: TimedProbabilityRoute,
    document_scale: u64,
) -> Result<u64, ProbabilityDocumentError> {
    if route != TimedProbabilityRoute::Region {
        return Ok(document_scale);
    }
    if !plain_deadline_form(claim) {
        return Ok(document_scale);
    }
    let subdivisions = u64::try_from(timed.places().len())
        .ok()
        .and_then(|clocks| clocks.checked_add(2))
        .ok_or(ProbabilityDocumentError::Unsupported)?;
    document_scale
        .checked_mul(subdivisions)
        .ok_or(ProbabilityDocumentError::Unsupported)
}

/// Recompute the canonical lattice and region refinement from the checked
/// model. A document cannot select a coarser grid that merges strict-boundary
/// states.
#[implements("FR-1042-AC-11", "FR-201-AC-81")]
#[implements("FR-877-AC-7", "FR-877-AC-9")]
fn certificate_scale(
    system: &ModelSystem<'_>,
    timed: &fsl_eval::simulation::model::TimedSystem<'_, '_>,
    claim: &CheckedProbabilisticClaim,
    route: TimedProbabilityRoute,
) -> Result<u64, ProbabilityDocumentError> {
    // The least common denominator, exact in u64: an lcm is at least each
    // denominator, so one that leaves u64 makes the scale unsupported.
    let mut base = 1_u64;
    let mut include = |denominator: &filament_exact::Integer| {
        let denominator = denominator
            .to_u64()
            .filter(|denominator| *denominator > 0)
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        base = (base / num_integer::gcd(base, denominator))
            .checked_mul(denominator)
            .ok_or(ProbabilityDocumentError::Unsupported)?;
        Ok::<(), ProbabilityDocumentError>(())
    };
    for constraint in clock_constraints(timed) {
        include(constraint.bound().denominator())?;
    }
    if let filament_checked::model::probabilistic::ProbForm::MeanTime { until, .. } = &claim.form()
    {
        for part in until.clock_parts().into_iter().flatten() {
            for constraint in part.clocks() {
                include(constraint.bound().denominator())?;
            }
        }
    }
    for reset in timed.model().resets() {
        for reset in reset.resets() {
            include(reset.value().denominator())?;
        }
    }
    if let filament_checked::model::probabilistic::ProbForm::Probability {
        event:
            filament_checked::model::probabilistic::Event::Formula {
                timed_horizon: Some(horizon),
                ..
            },
        ..
    } = &claim.form()
    {
        include(horizon.denominator())?;
    }
    // FR-204 "Time-window measures": the horizon `h` is a time constant.
    if let Some((horizon, ..)) = window::claim_measure(claim) {
        include(horizon.denominator())?;
    }
    if let Some(query) = elapsed::query(claim) {
        include(query.within.denominator())?;
        include(elapsed::threshold(query.bound).denominator())?;
    }
    // On the region route the threshold is compared with the solved value as a
    // rational and is no clock constant, so it adds no region unit (FR-922).
    if let (filament_checked::model::probabilistic::ProbForm::MeanTime { bound, .. }, false) =
        (&claim.form(), route == TimedProbabilityRoute::Region)
    {
        let value = match bound {
            Bound::AtLeast(value) | Bound::AtMost(value) => value,
        };
        include(value.denominator())?;
    }
    for delay in system.input().probabilistic.delays() {
        if let filament_checked::model::probabilistic::DelayDistribution::Discrete(values) =
            delay.distribution()
        {
            for (value, _) in values {
                include(value.denominator())?;
            }
        }
    }

    // FR-920: a deadline form and a window form on the region route state the
    // plain LCD scale; the checker refines it itself (`grid_scale`).
    let subdivisions = if route == TimedProbabilityRoute::Region
        && !plain_deadline_form(claim)
        && !window_claim(claim)
        && !elapsed::symbolic_eligible(system, timed, claim)
    {
        let has_deadline = elapsed::query(claim).is_some()
            || matches!(
                &claim.form(),
                filament_checked::model::probabilistic::ProbForm::Probability {
                    event: filament_checked::model::probabilistic::Event::Formula {
                        timed_horizon: Some(_),
                        ..
                    },
                    ..
                }
            );
        u64::try_from(timed.places().len())
            .ok()
            .and_then(|clocks| clocks.checked_add(if has_deadline { 1 } else { 0 }))
            .and_then(|clocks| clocks.checked_add(1))
            .ok_or(ProbabilityDocumentError::Unsupported)?
    } else {
        1
    };
    base.checked_mul(subdivisions)
        .ok_or(ProbabilityDocumentError::Unsupported)
}

/// Whether `claim` is a time-window measure (FR-204 "Time-window measures").
pub(in crate::probability_certificate) fn is_window_claim(
    claim: &CheckedProbabilisticClaim,
) -> bool {
    window::claim_measure(claim).is_some()
}

/// FSpec FR-407-AC-28 and FR-411: the replay of a time-window measure's
/// undefined path (FR-204 "Time-window measures"), the path's mass when it
/// reproduces.
pub(in crate::probability_certificate) fn replay_window_undefined(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &super::super::ProbabilityUndefinedWitness,
    limits: &crate::ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<Option<Rational>, super::super::ProbabilityWitnessError> {
    window::replay_undefined(system, claim, witness, limits, cancel, work)
}

/// FSpec FR-413's subsystem replay of a refuted time-window measure (FR-204
/// "Time-window measures").
pub(in crate::probability_certificate) fn replay_window_subsystem(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &super::super::ProbabilisticCounterexample,
    limits: &crate::ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<super::super::ProbabilityWitnessReplay, super::super::ProbabilityWitnessError> {
    window::replay_subsystem(system, claim, witness, limits, cancel, work)
}

/// Whether the checked claim uses the elapsed quantile transform.
#[implements("FR-877-AC-14", "FR-877-AC-18")]
pub(in crate::probability_certificate) fn is_elapsed_quantile_claim(
    claim: &CheckedProbabilisticClaim,
) -> bool {
    elapsed::query(claim).is_some()
}

/// Independently check a cyclic elapsed counterexample's quotient recipe.
#[implements("FR-877-AC-14", "FR-877-AC-18")]
pub(in crate::probability_certificate) fn replay_elapsed_subsystem(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &super::super::ProbabilisticCounterexample,
    limits: &crate::ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<super::super::ProbabilityWitnessReplay, super::super::ProbabilityWitnessError> {
    elapsed::replay_subsystem(system, claim, witness, limits, cancel, work)
}

/// FR-923: replay a path-set refutation of a timed deadline claim, or of an
/// elapsed-quantile claim (FR-877) through [`elapsed::replay`].
///
/// The checker enumerates the digital or region product itself, exactly as it
/// does to check a certificate, and reads the witness as paths of product-state
/// keys from the initial state to a decided state. The witness's own action
/// spellings and post-states are not trusted: a step is valid when the key it
/// reaches is an outcome of one choice of the state it leaves, and one state
/// never takes two different choices (a memoryless scheduler). The mass of the
/// paths is then a lower bound of the probability the claim's bound forbids,
/// under a scheduler that no state of the witness makes time-convergent.
///
/// # Errors
/// [`ProbabilityWitnessError`] when the claim is not a timed deadline claim,
/// the product cannot be enumerated within the limits, or the witness names a
/// state, step or choice the checker's product does not have.
#[implements(
    "FR-202-AC-47",
    "FR-203-AC-32",
    "FR-204-AC-1",
    "FR-204-AC-5",
    "FR-204-AC-30",
    "FR-204-AC-38"
)]
pub(in crate::probability_certificate) fn replay_timed_witness(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    witness: &super::super::ProbabilisticCounterexample,
    limits: &crate::ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<super::super::ProbabilityWitnessReplay, super::super::ProbabilityWitnessError> {
    use super::super::{ProbabilityWitnessError as Error, ProbabilityWitnessReplay as Replay};
    let unsupported = || Error::Graph(ExactProbabilityGraphError::UnsupportedClaimForm);
    let from_document = |error: ProbabilityDocumentError| match error {
        ProbabilityDocumentError::Limit { limit, bound, .. } => Error::Limit {
            limit: limit.model_limit(),
            value: bound,
        },
        ProbabilityDocumentError::Cancelled(cause) => {
            Error::Graph(ExactProbabilityGraphError::Cancelled(cause))
        }
        ProbabilityDocumentError::Graph(error) => Error::Graph(error),
        error @ (ProbabilityDocumentError::Stopped(_)
        | ProbabilityDocumentError::Kernel(_)
        | ProbabilityDocumentError::Build(_)) => Error::from(error),
        _ => unsupported(),
    };
    if let Some(query) = elapsed::query(claim) {
        return elapsed::replay(system, claim, &query, witness, limits, cancel, work);
    }
    if window::claim_measure(claim).is_some() {
        return window::replay(system, claim, witness, limits, cancel, work);
    }
    if !claim.fairness().is_empty() {
        return Err(unsupported());
    }
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let own_bounds = ProbabilityBounds::new(&document_limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        let timed = TimedSystem::for_subject(system, claim.subject(), &meter.ctx())
            .map_err(|refusal| from_document(timed_refusal(meter, refusal)))?;
        let route = admission::certificate_route(system, &timed, claim, document_limits, cancel)
            .map_err(from_document)?;
        let scale = certificate_scale(system, &timed, claim, route).map_err(from_document)?;
        let grid = grid_scale(&timed, claim, route, scale).map_err(from_document)?;
        let timed_watch = match deadline_event(claim) {
            Some((bound, predicate)) => Some((bound, Watch::Deadline(predicate))),
            None => bounded_event(claim, grid, meter).map_err(from_document)?,
        };
        let Some((bound, watch)) = timed_watch else {
            return Err(unsupported());
        };
        let binding = claim_binding(system, claim, meter.bounds(), meter.storage())
            .map_err(|_| unsupported())?
            .map(|binding| binding.reference);
        if binding != witness.binding {
            return Err(Error::Refused);
        }
        // A bounded monitor keeps the claim's whole horizon, as the certificate
        // check does: a nested window ends past its root operator's upper bound.
        let clock_bound = match &watch {
            Watch::Bounded { .. } | Watch::Residual { .. } => watch.horizon(),
            Watch::Steps(_) => watch.horizon(),
            Watch::Source => return Err(unsupported()),
            Watch::Activation { .. } => 0,
            Watch::Deadline(_) | Watch::Elapsed(_) | Watch::Until(_) | Watch::Window(_) => {
                time_bound(claim, grid).map_err(from_document)?
            }
        };
        let mut storage = 0;
        let graph = match route {
            TimedProbabilityRoute::Digital => enumerate_digital_deadline(
                system,
                &timed,
                claim,
                binding.as_ref(),
                None,
                &watch,
                clock_bound,
                grid,
                document_limits,
                cancel,
                meter,
                &mut storage,
                &mut BTreeMap::new(),
                &mut BTreeSet::new(),
                None,
            ),
            TimedProbabilityRoute::Region => enumerate_region_deadline(
                system,
                &timed,
                claim,
                binding.as_ref(),
                &watch,
                clock_bound,
                grid,
                grid,
                document_limits,
                cancel,
                meter,
                &mut storage,
                &mut BTreeMap::new(),
                &mut BTreeSet::new(),
                tail::tail_maximises(bound),
            ),
        }
        .map_err(from_document)?;
        let graph = class_race::selected_graph(&graph, witness, cancel, meter).map_err(
            |error| match error {
                ProbabilityDocumentError::Malformed => Error::Refused,
                error => from_document(error),
            },
        )?;
        let scheduler = timed_scheduler_choices(&graph, witness)?;
        if witness.initial_key != graph.initial {
            return Err(Error::Refused);
        }
        let failing = matches!(bound, Bound::AtLeast(_));
        let threshold = match &bound {
            Bound::AtMost(threshold) => meter.copy(threshold),
            Bound::AtLeast(threshold) => {
                meter.integer(1).and_then(|one| meter.sub(&one, threshold))
            }
        }
        .map_err(from_document)?;
        let sequences: Vec<Vec<ProbabilityProductKey>> = witness
            .paths
            .iter()
            .map(|path| {
                path.steps
                    .iter()
                    .map(|step| step.post_key.clone())
                    .collect()
            })
            .collect();
        // A workload draws the order of tied identities, and the checker's graph
        // adds the orders that meet in one key. Such orders are separate runs,
        // listed as paths with the same keys; the run below checks what tells
        // them apart.
        let workload = matches!(
            claim.scheduler(),
            filament_checked::model::probabilistic::ProbScheduler::Workload(_)
        );
        let Some((kept, mass)) = price_witness_paths(
            &graph,
            &scheduler,
            failing,
            &threshold,
            &sequences,
            &mut |left, right| {
                if !workload {
                    return Ok(false);
                }
                let (left, right) = (&witness.paths[left], &witness.paths[right]);
                let steps = left.steps.len().min(right.steps.len());
                charge_work(
                    meter,
                    cancel,
                    u64::try_from(steps).unwrap_or(u64::MAX).max(1),
                )
                .map_err(from_document)?;
                Ok(run::apart(left, right))
            },
            limits.max_rational_bits,
            cancel,
            meter,
        )?
        else {
            return Ok(Replay::Parity);
        };
        // The graph prices the keys; the stated delays have to run them.
        let subject = run::RunSubject {
            system,
            timed: &timed,
            claim,
            binding: binding.as_ref(),
            activation_binding: witness.instance.as_ref(),
            route,
            grid,
            bound: clock_bound,
            window_horizon: None,
            steps: run::steps_watch(claim),
        };
        if !run::paths_run(&subject, witness, &kept, cancel, meter).map_err(from_document)? {
            return Ok(Replay::Parity);
        }
        // `kept` is ascending, so the kept paths keep the witness's order.
        let mut validated =
            super::super::witness::copy_evidence(witness, system, meter).map_err(from_document)?;
        let listed = std::mem::take(&mut validated.paths);
        validated.paths = listed
            .into_iter()
            .enumerate()
            .filter(|(index, _)| kept.binary_search(index).is_ok())
            .map(|(_, path)| path)
            .collect();
        Ok(Replay::Reproduced(Box::new(
            super::super::ReproducedProbabilityWitness::reproduced(validated, mass),
        )))
    })
}

/// Resolve the witness's `FreeDelays` entries to choices in the independently
/// enumerated product. The aliases retain scheduler rows that induce equal
/// probability distributions.
fn timed_scheduler_choices(
    graph: &CheckerGraph,
    witness: &super::super::ProbabilisticCounterexample,
) -> Result<BTreeMap<ProbabilityProductKey, usize>, super::super::ProbabilityWitnessError> {
    use super::super::{ProbabilisticSchedulerChoice, ProbabilityWitnessError as Error};
    let mut chosen = BTreeMap::new();
    let mut seen = BTreeSet::new();
    for (key, scheduler_choice) in &witness.scheduler {
        if !seen.insert(key) {
            return Err(Error::Refused);
        }
        let Some(aliases) = graph.scheduler_actions.get(key) else {
            match scheduler_choice {
                ProbabilisticSchedulerChoice::Deterministic(
                    crate::ProductAction::FreeDelays(_)
                    | crate::ProductAction::WorkloadResolve { .. },
                ) => return Err(Error::Refused),
                _ => continue,
            }
        };
        let ProbabilisticSchedulerChoice::Deterministic(action) = scheduler_choice else {
            return Err(Error::Refused);
        };
        let index = aliases
            .iter()
            .position(|choices| choices.iter().any(|alias| alias == action))
            .ok_or(Error::Refused)?;
        if chosen.insert(key.clone(), index).is_some() {
            return Err(Error::Refused);
        }
    }
    for path in &witness.paths {
        let mut at = graph.initial.clone();
        for step in &path.steps {
            if graph.scheduler_actions.contains_key(&at) && !chosen.contains_key(&at) {
                return Err(Error::Refused);
            }
            at = step.post_key.clone();
        }
    }
    Ok(chosen)
}

/// Whether the paths at two indices, which visit the same keys, are two runs
/// with no execution in common. The caller charges its own work for each comparison.
type Apart<'a> =
    dyn FnMut(usize, usize) -> Result<bool, super::super::ProbabilityWitnessError> + 'a;

/// The paths of a witness that the checker graph validates, and their mass.
///
/// `sequences` holds each witness path as the keys it visits after the initial
/// state. Two paths with the same keys are one run listed twice unless `apart`
/// says otherwise. The witness selects the scheduler; the mass is the checker graph's
/// own probability of the failing outcome under that memoryless choice (states
/// no path visits take their first choice), so a step the graph does not have
/// contributes nothing and a cycle under the choice is refused. The reported
/// paths must reproduce themselves: those that are not outcomes of the chosen
/// choice are dropped and the choices and mass re-derived from the rest until
/// the set is stable. `None` (Parity) when a path is not a distinct walk to
/// the forbidden decided state, or the final mass does not exceed `threshold`.
#[allow(
    clippy::too_many_arguments,
    reason = "the graph, the scheduler, the payoff, the paths, the apart check and the meter limits are each stated by the caller"
)]
fn price_witness_paths(
    graph: &CheckerGraph,
    scheduler: &BTreeMap<ProbabilityProductKey, usize>,
    failing: bool,
    threshold: &Rational,
    sequences: &[Vec<ProbabilityProductKey>],
    apart: &mut Apart<'_>,
    max_rational_bits: u64,
    cancel: &Cancel,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<(Vec<usize>, Rational)>, super::super::ProbabilityWitnessError> {
    price_paths(
        graph,
        scheduler,
        &Payoff::Deadline { failing, threshold },
        sequences,
        apart,
        max_rational_bits,
        Checking { cancel, meter },
    )
}

/// What a witness path set is priced against: FR-204's forbidden deadline
/// outcome, or FR-877's elapsed-quantile transform.
enum Payoff<'a> {
    Deadline {
        failing: bool,
        threshold: &'a Rational,
    },
    /// The transform's terminals: `violating` ends the paths the refutation
    /// counts (`M > c` for `<=`, `M < c` for `>=`) and `activated` holds every
    /// decided measure. `strict` is the `>=` claim, whose refutation is the
    /// non-strict `max >= 0` and needs a positive violating mass.
    Elapsed {
        violating: &'a BTreeSet<ProbabilityProductKey>,
        activated: &'a BTreeSet<ProbabilityProductKey>,
        q: &'a Rational,
        strict: bool,
    },
}

impl Payoff<'_> {
    fn ends(&self, key: &ProbabilityProductKey, terminal: Option<bool>) -> bool {
        match self {
            Self::Deadline { failing, .. } => terminal == Some(!*failing),
            Self::Elapsed { violating, .. } => violating.contains(key),
        }
    }

    /// Whether the terminal `key` with `verdict` counts toward the mass: its
    /// weight is 1 when it does and 0 otherwise.
    fn weight(&self, key: &ProbabilityProductKey, verdict: bool) -> bool {
        match self {
            Self::Deadline { failing, .. } => verdict == !*failing,
            Self::Elapsed { violating, .. } => violating.contains(key),
        }
    }

    /// Whether the terminal `key` holds a decided measure.
    fn activation(&self, key: &ProbabilityProductKey) -> bool {
        matches!(self, Self::Elapsed { activated, .. } if activated.contains(key))
    }

    /// Whether `mass`, with `activation` the mass of decided measures, refutes.
    ///
    /// # Errors
    ///
    /// The check's stop record when the comparison reaches a bound.
    fn refutes(
        &self,
        mass: &Rational,
        activation: &Rational,
        meter: &ProbabilityCheck<'_>,
    ) -> Result<bool, ProbabilityDocumentError> {
        match self {
            Self::Deadline { threshold, .. } => meter.gt(mass, threshold),
            Self::Elapsed { q, strict, .. } => {
                if *strict {
                    Ok(is_positive(mass) && meter.ge(mass, &meter.mul(q, activation)?)?)
                } else {
                    let rest = meter.sub(&meter.integer(1)?, q)?;
                    meter.gt(mass, &meter.mul(&rest, activation)?)
                }
            }
        }
    }
}

/// The caller's cancellation handle and the check that meters the work.
struct Checking<'a, 'c> {
    cancel: &'a Cancel,
    meter: &'a ProbabilityCheck<'c>,
}

#[implements("FR-204-AC-14")]
fn price_paths(
    graph: &CheckerGraph,
    scheduler: &BTreeMap<ProbabilityProductKey, usize>,
    payoff: &Payoff<'_>,
    sequences: &[Vec<ProbabilityProductKey>],
    apart: &mut Apart<'_>,
    max_rational_bits: u64,
    checking: Checking<'_, '_>,
) -> Result<Option<(Vec<usize>, Rational)>, super::super::ProbabilityWitnessError> {
    let Checking { cancel, meter } = checking;
    use super::super::ProbabilityWitnessError as Error;
    let cancelled = |error: ProbabilityDocumentError| match error {
        ProbabilityDocumentError::Cancelled(cause) => {
            Error::Graph(ExactProbabilityGraphError::Cancelled(cause))
        }
        _ => Error::Graph(ExactProbabilityGraphError::LimitReached),
    };
    let limit_bits = |value: &Rational| {
        if value.max_part_bits() > max_rational_bits {
            Err(Error::Limit {
                limit: crate::ModelCheckLimit::ExactProbMaxRationalBits,
                value: max_rational_bits,
            })
        } else {
            Ok(())
        }
    };
    let covers = |choice: &[ProbabilityEdge], target: &ProbabilityProductKey| {
        choice
            .iter()
            .any(|edge| &edge.target == target && is_positive(&edge.probability))
    };
    // The witness selects the scheduler; the mass is the checker graph's own
    // probability of the failing outcome under that memoryless choice (states
    // the witness never visits take their first choice). A step the checker
    // does not itself have therefore contributes nothing, and a cycle under the
    // choice is refused rather than approximated.
    // The choices and the mass a set of paths selects. `None` when a path is
    // not a distinct walk to the forbidden decided state (a Parity case).
    type PathSolution = Option<(BTreeMap<ProbabilityProductKey, usize>, Rational, Rational)>;
    let mut solve = |paths: &[usize]| -> Result<PathSolution, Error> {
        let mut used: BTreeMap<ProbabilityProductKey, BTreeSet<ProbabilityProductKey>> =
            BTreeMap::new();
        let mut seen: BTreeMap<&[ProbabilityProductKey], Vec<usize>> = BTreeMap::new();
        for index in paths {
            let path = &sequences[*index];
            poll(cancel).map_err(cancelled)?;
            let mut at = graph.initial.clone();
            for step in path {
                let state = graph.states.get(&at).ok_or(Error::Refused)?;
                if state.terminal.is_some() {
                    return Err(Error::Refused);
                }
                used.entry(at.clone()).or_default().insert(step.clone());
                at = step.clone();
            }
            let end = graph.states.get(&at).ok_or(Error::Refused)?;
            if !payoff.ends(&at, end.terminal) {
                return Ok(None);
            }
            let listed = seen.entry(path).or_default();
            for other in listed.iter() {
                poll(cancel).map_err(cancelled)?;
                if !apart(*other, *index)? {
                    return Ok(None);
                }
            }
            listed.push(*index);
        }
        let mut chosen = scheduler.clone();
        if matches!(payoff, Payoff::Deadline { .. }) {
            if !witness_path_scheduler(
                graph,
                &used,
                &graph.initial,
                &mut chosen,
                &mut BTreeMap::new(),
                &mut BTreeSet::new(),
                cancel,
                &covers,
            )? {
                return Ok(None);
            }
        } else {
            for (key, targets) in &used {
                let state = graph.states.get(key).ok_or(Error::Refused)?;
                if let Some(index) = scheduler.get(key) {
                    chosen.insert(key.clone(), *index);
                    continue;
                }
                let mut best: Option<(usize, usize)> = None;
                for (index, choice) in state.choices.iter().enumerate() {
                    let covered = targets
                        .iter()
                        .filter(|target| covers(choice, target))
                        .count();
                    if best.is_none_or(|(_, most)| covered > most) {
                        best = Some((index, covered));
                    }
                }
                let (index, _) = best.ok_or(Error::Refused)?;
                chosen.insert(key.clone(), index);
            }
        }
        let priced = |weight: &dyn Fn(&ProbabilityProductKey, bool) -> bool| {
            mass_of(
                graph,
                &chosen,
                weight,
                &graph.initial,
                &mut BTreeMap::new(),
                &mut BTreeSet::new(),
                cancel,
                &limit_bits,
                meter,
            )
        };
        let mass = priced(&|key, verdict| payoff.weight(key, verdict))?;
        let activation = priced(&|key, _| payoff.activation(key))?;
        Ok(Some((chosen, mass, activation)))
    };
    // The reported evidence must reproduce itself: keep only the paths every
    // step of which is an outcome of the chosen choice, then re-derive the
    // choices and the mass from those paths alone, until the set is stable. The
    // reported mass is the last one derived and still exceeds the threshold.
    let mut kept: Vec<usize> = Vec::new();
    kept.try_reserve_exact(sequences.len())
        .map_err(|_| Error::Graph(ExactProbabilityGraphError::LimitReached))?;
    kept.extend(0..sequences.len());
    let mass = loop {
        let Some((chosen, mass, activation)) = solve(&kept)? else {
            return Ok(None);
        };
        if !payoff.refutes(&mass, &activation, meter)? {
            return Ok(None);
        }
        let before = kept.len();
        kept.retain(|index| {
            let mut at = &graph.initial;
            sequences[*index].iter().all(|step| {
                let covered = graph
                    .states
                    .get(at)
                    .zip(chosen.get(at))
                    .and_then(|(state, index)| state.choices.get(*index))
                    .is_some_and(|choice| covers(choice, step));
                at = step;
                covered
            })
        });
        if kept.is_empty() {
            return Ok(None);
        }
        if kept.len() == before {
            break mass;
        }
    };
    Ok(Some((kept, mass)))
}

#[allow(clippy::too_many_arguments)]
fn mass_of<'a>(
    graph: &'a CheckerGraph,
    chosen: &BTreeMap<ProbabilityProductKey, usize>,
    weight: &dyn Fn(&ProbabilityProductKey, bool) -> bool,
    key: &'a ProbabilityProductKey,
    memo: &mut BTreeMap<&'a ProbabilityProductKey, Rational>,
    on_path: &mut BTreeSet<&'a ProbabilityProductKey>,
    cancel: &Cancel,
    check_bits: &dyn Fn(&Rational) -> Result<(), super::super::ProbabilityWitnessError>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Rational, super::super::ProbabilityWitnessError> {
    use super::super::ProbabilityWitnessError as Error;
    /// A state whose chosen edges are being summed, on the explicit heap
    /// stack that replaces the call stack.
    struct Frame<'a> {
        key: &'a ProbabilityProductKey,
        edges: Vec<&'a ProbabilityEdge>,
        next: usize,
        sum: Rational,
    }
    enum Entered<'a> {
        Done(Rational),
        Open(Frame<'a>),
    }
    let enter = |key: &'a ProbabilityProductKey,
                 memo: &mut BTreeMap<&'a ProbabilityProductKey, Rational>,
                 on_path: &mut BTreeSet<&'a ProbabilityProductKey>|
     -> Result<Entered<'a>, Error> {
        if let Some(value) = memo.get(key) {
            return Ok(Entered::Done(meter.copy(value)?));
        }
        poll(cancel).map_err(|_| Error::Graph(ExactProbabilityGraphError::LimitReached))?;
        let state = graph.states.get(key).ok_or(Error::Refused)?;
        if let Some(verdict) = state.terminal {
            let value = meter.integer(i64::from(weight(key, verdict)))?;
            memo.insert(key, meter.copy(&value)?);
            return Ok(Entered::Done(value));
        }
        if !on_path.insert(key) {
            return Err(Error::Refused);
        }
        let index = chosen.get(key).copied().unwrap_or(0);
        let edges = state
            .choices
            .get(index)
            .map(|choice| {
                choice
                    .iter()
                    .filter(|edge| is_positive(&edge.probability))
                    .collect()
            })
            .unwrap_or_default();
        Ok(Entered::Open(Frame {
            key,
            edges,
            next: 0,
            sum: meter.integer(0)?,
        }))
    };
    let mut stack: Vec<Frame<'a>> = Vec::new();
    let mut returned: Option<Rational> = None;
    match enter(key, memo, on_path)? {
        Entered::Done(value) => return Ok(value),
        Entered::Open(frame) => stack.push(frame),
    }
    while let Some(top) = stack.last_mut() {
        if let Some(child) = returned.take() {
            let edge = top.edges[top.next - 1];
            top.sum = meter.add(&top.sum, &meter.mul(&edge.probability, &child)?)?;
            check_bits(&top.sum)?;
        }
        if let Some(edge) = top.edges.get(top.next).copied() {
            top.next += 1;
            match enter(&edge.target, memo, on_path)? {
                Entered::Done(value) => returned = Some(value),
                Entered::Open(frame) => stack.push(frame),
            }
        } else if let Some(frame) = stack.pop() {
            on_path.remove(frame.key);
            memo.insert(frame.key, meter.copy(&frame.sum)?);
            returned = Some(frame.sum);
        }
    }
    returned.ok_or(Error::Refused)
}

#[allow(clippy::too_many_arguments)]
fn witness_path_scheduler(
    graph: &CheckerGraph,
    used: &BTreeMap<ProbabilityProductKey, BTreeSet<ProbabilityProductKey>>,
    key: &ProbabilityProductKey,
    chosen: &mut BTreeMap<ProbabilityProductKey, usize>,
    memo: &mut BTreeMap<ProbabilityProductKey, bool>,
    on_path: &mut BTreeSet<ProbabilityProductKey>,
    cancel: &Cancel,
    covers: &dyn Fn(&[ProbabilityEdge], &ProbabilityProductKey) -> bool,
) -> Result<bool, super::super::ProbabilityWitnessError> {
    use super::super::ProbabilityWitnessError as Error;
    /// A state whose targets are being walked, on the explicit heap
    /// stack that replaces the call stack.
    struct Frame<'a> {
        key: &'a ProbabilityProductKey,
        targets: Vec<&'a ProbabilityProductKey>,
        next: usize,
        child_viability: BTreeMap<&'a ProbabilityProductKey, bool>,
    }
    enum Entered<'a> {
        Done(bool),
        Open(Frame<'a>),
    }
    fn enter<'a>(
        graph: &CheckerGraph,
        used: &'a BTreeMap<ProbabilityProductKey, BTreeSet<ProbabilityProductKey>>,
        key: &'a ProbabilityProductKey,
        memo: &mut BTreeMap<ProbabilityProductKey, bool>,
        on_path: &mut BTreeSet<ProbabilityProductKey>,
        cancel: &Cancel,
    ) -> Result<Entered<'a>, Error> {
        if let Some(viable) = memo.get(key) {
            return Ok(Entered::Done(*viable));
        }
        poll(cancel).map_err(|_| Error::Graph(ExactProbabilityGraphError::LimitReached))?;
        let state = graph.states.get(key).ok_or(Error::Refused)?;
        if state.terminal.is_some() {
            memo.insert(key.clone(), true);
            return Ok(Entered::Done(true));
        }
        if !on_path.insert(key.clone()) {
            return Ok(Entered::Done(false));
        }
        let Some(targets) = used.get(key) else {
            on_path.remove(key);
            memo.insert(key.clone(), true);
            return Ok(Entered::Done(true));
        };
        Ok(Entered::Open(Frame {
            key,
            targets: targets.iter().collect(),
            next: 0,
            child_viability: BTreeMap::new(),
        }))
    }
    let mut stack: Vec<Frame<'_>> = Vec::new();
    let mut returned: Option<bool> = None;
    match enter(graph, used, key, memo, on_path, cancel)? {
        Entered::Done(viable) => return Ok(viable),
        Entered::Open(frame) => stack.push(frame),
    }
    while let Some(top) = stack.last_mut() {
        if let Some(viable) = returned.take() {
            let target = top.targets[top.next - 1];
            top.child_viability.insert(target, viable);
        }
        if let Some(target) = top.targets.get(top.next).copied() {
            top.next += 1;
            match enter(graph, used, target, memo, on_path, cancel)? {
                Entered::Done(viable) => returned = Some(viable),
                Entered::Open(frame) => stack.push(frame),
            }
            continue;
        }
        let Some(frame) = stack.pop() else { break };
        let (key, targets, child_viability) = (frame.key, frame.targets, frame.child_viability);
        let state = graph.states.get(key).ok_or(Error::Refused)?;
        let has_complete_choice = state
            .choices
            .iter()
            .any(|choice| targets.iter().all(|target| covers(choice, target)));
        let mut best: Option<(usize, usize)> = None;
        for (index, choice) in state.choices.iter().enumerate() {
            if chosen.get(key).is_some_and(|required| *required != index) {
                continue;
            }
            let covered = targets
                .iter()
                .filter(|target| covers(choice, target))
                .count();
            if has_complete_choice && covered != targets.len() {
                continue;
            }
            if best.is_none_or(|(_, most)| covered > most) {
                best = Some((index, covered));
            }
        }
        on_path.remove(key);
        let Some((index, _)) = best else {
            memo.insert(key.clone(), false);
            returned = Some(false);
            continue;
        };
        let mut viable = true;
        for edge in state.choices[index]
            .iter()
            .filter(|edge| is_positive(&edge.probability))
        {
            if child_viability.get(&edge.target) == Some(&false) {
                // A cyclic child cannot be treated as zero mass: doing so
                // could admit a finite witness path through a loop.
                memo.insert(key.clone(), false);
                viable = false;
                break;
            }
        }
        if viable {
            chosen.insert(key.clone(), index);
            memo.insert(key.clone(), true);
        }
        returned = Some(viable);
    }
    returned.ok_or(Error::Refused)
}

/// Whether `claim` is a timed form this module replays a witness of: an
/// independently recognized FR-204 bounded monitor or FR-877 elapsed quantile.
/// A stop while the subject is placed is the error, never a `false`.
///
/// # Errors
///
/// The stop record of a bound, deadline or cancellation reached meanwhile.
#[implements("FR-204-AC-21")]
pub(in crate::probability_certificate) fn is_timed_witness_claim(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    limits: &crate::ExactProbLimits,
    cancel: &Cancel,
    work: Option<&ProbabilityCheck<'_>>,
) -> Result<bool, super::super::ProbabilityWitnessError> {
    let document_limits = ProbabilityDocumentLimits::for_exact(limits);
    let own_bounds = ProbabilityBounds::new(&document_limits, cancel);
    ProbabilityCheck::within(work, &own_bounds, |meter| {
        // A budget or cancellation that ends the reading is the caller's
        // outcome: read as "not timed" it would settle not-yet-implemented.
        let stopped = |error: ProbabilityDocumentError| match error {
            error @ (ProbabilityDocumentError::Stopped(_)
            | ProbabilityDocumentError::Limit { .. }
            | ProbabilityDocumentError::Cancelled(_)
            | ProbabilityDocumentError::Kernel(_)
            | ProbabilityDocumentError::Build(_)) => Err(error.into()),
            _ => Ok(false),
        };
        let timed = match TimedSystem::for_subject(system, claim.subject(), &meter.ctx()) {
            Ok(timed) => timed,
            Err(refusal) => return stopped(timed_refusal(meter, refusal)),
        };
        if elapsed::query(claim).is_some() || window::claim_measure(claim).is_some() {
            return Ok(true);
        }
        // A window form takes the region route (FR-204 "Form shapes").
        let route = if region_route(&timed, claim) || window_claim(claim) {
            TimedProbabilityRoute::Region
        } else {
            TimedProbabilityRoute::Digital
        };
        let grid = match certificate_scale(system, &timed, claim, route)
            .and_then(|scale| grid_scale(&timed, claim, route, scale))
        {
            Ok(grid) => grid,
            Err(error) => return stopped(error),
        };
        if deadline_event(claim).is_some() {
            return Ok(true);
        }
        match bounded_event(claim, grid, meter) {
            Ok(event) => Ok(event.is_some()),
            Err(error) => stopped(error),
        }
    })
}

/// Whether `key` has the shape of a digital timed product key: its state
/// member is `["digital", ...]`. A shape test only; it never decodes the
/// state, so a digital key the decoder rejects is still told from an untimed
/// key.
#[ix_trace_rs::string_edge]
#[implements("FR-204-AC-56", "FR-920-AC-13")]
pub fn is_digital_timed_key(key: &ProbabilityProductKey) -> bool {
    serde_json::from_slice::<JsonValue>(key.as_bytes()).is_ok_and(|root| {
        root.get(4)
            .and_then(|state| state.get(1))
            .and_then(|payload| payload.get(0))
            .and_then(JsonValue::as_str)
            == Some("digital")
    })
}

/// The discrete model state a digital timed product key carries, read
/// through the one digital key type (ADR-038 RL-5) that the producer's
/// successor comparison and the checker's graph both use; `None` for any
/// other key.
#[ix_trace_rs::string_edge]
#[implements("FR-204-AC-56", "FR-920-AC-13")]
pub fn timed_certificate_model_state(key: &ProbabilityProductKey) -> Option<JsonValue> {
    crate::DigitalProductKeyInput::read(key).map(|input| input.discrete)
}

/// The clock valuation a digital timed product key names, in
/// [`TimedSystem::places`] order: each place's canonical identity is looked
/// up in the key, so the key's own (identity-sorted) clock order never
/// decides which clock a value belongs to. `None` for a region key, a key
/// that names a clock twice or not at all, or a value that is not a whole
/// number of ticks.
#[ix_trace_rs::string_edge]
pub(crate) fn digital_key_clocks(
    system: &ModelSystem<'_>,
    claim: &CheckedProbabilisticClaim,
    key: &ProbabilityProductKey,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<fsl_eval::simulation::model::ClockValuation>, ProbabilityDocumentError> {
    let Some((scale, listed)) = digital_key_listing(key) else {
        return Ok(None);
    };
    let timed = match TimedSystem::for_subject(system, claim.subject(), &meter.ctx()) {
        Ok(timed) => timed,
        Err(refusal) => {
            // A placement stop or cancellation is the check's stop; a
            // subject with no timed model has no digital clocks.
            return match timed_refusal(meter, refusal) {
                ProbabilityDocumentError::Unsupported => Ok(None),
                error => Err(error),
            };
        }
    };
    if listed.len() != timed.places().len() {
        return Ok(None);
    }
    let mut values = Vec::new();
    values
        .try_reserve_exact(listed.len())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for place in timed.places() {
        let Some(field) = timed.model().clock(place.clock()) else {
            return Ok(None);
        };
        let owner = field.owner();
        let owner = owner.original();
        let declaring = fsl_semantics::model::key::model_node_key(
            owner.package(),
            "model",
            "object_type",
            owner.node(),
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|stop| meter.stop_error(stop))?;
        let declaring = fsl_foundation::node_wire::node_key_to_json(
            &declaring,
            meter.bounds(),
            meter.storage(),
        )
        .map_err(|stop| meter.stop_error(stop))?;
        let Ok(receiver) = fsl_eval::simulation::model::reference_canonical_text(place.object())
        else {
            return Ok(None);
        };
        let Ok(receiver) = serde_json::from_str::<JsonValue>(&receiver) else {
            return Ok(None);
        };
        let identity = json!([declaring, field.name(), receiver]);
        let Some(value) = listed_clock_value(&listed, &identity, scale, meter)? else {
            return Ok(None);
        };
        values.push(value);
    }
    fsl_eval::simulation::model::ClockValuation::new(values, meter.bounds(), meter.storage())
        .map(Some)
        .map_err(|stop| meter.stop_error(stop))
}

/// The scale and listed clocks of a digital key, `None` for any other key.
fn digital_key_listing(key: &ProbabilityProductKey) -> Option<(u64, Vec<JsonValue>)> {
    let root: JsonValue = serde_json::from_slice(key.as_bytes()).ok()?;
    let keyed = root.get(4)?.get(1)?;
    if keyed.get(0)?.as_str()? != "digital" {
        return None;
    }
    let scale = whole_number(keyed.get(3)?)?;
    let listed = keyed.get(4)?.as_array()?;
    Some((scale, listed.clone()))
}

fn whole_number(value: &JsonValue) -> Option<u64> {
    value
        .as_u64()
        .or_else(|| value.as_str().and_then(|text| text.parse().ok()))
}

/// The value of the one listed clock with `identity`, in time units: found by
/// identity, never by position; `None` when none or several carry it.
fn listed_clock_value(
    listed: &[JsonValue],
    identity: &JsonValue,
    scale: u64,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<Rational>, ProbabilityDocumentError> {
    let mut matching = listed.iter().filter(|clock| clock.get(0) == Some(identity));
    let Some(clock) = matching.next() else {
        return Ok(None);
    };
    if matching.next().is_some() || scale == 0 {
        return Ok(None);
    }
    let Some(whole) = clock.get(1).and_then(whole_number) else {
        return Ok(None);
    };
    rational_units(whole, scale, meter).map(Some)
}

#[cfg(test)]
mod digital_key_clock_tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;

    fn with_meter<T>(body: impl FnOnce(&ProbabilityCheck<'_>) -> T) -> T {
        let cancel = Cancel::new();
        let limits = crate::probability_certificate::document::tests::limits();
        let bounds = ProbabilityBounds::new(&limits, &cancel);
        let meter = ProbabilityCheck::start(&bounds);
        body(&meter)
    }

    fn identity(name: &str) -> JsonValue {
        json!(["declaring", name, "receiver"])
    }

    fn clock(name: &str, ticks: &str) -> JsonValue {
        json!([identity(name), ticks])
    }

    /// A clock is placed by its identity in the model's place order, never by
    /// its position in the key, so a non-canonical (reversed) listing names the
    /// same valuation. No owning AC: FR-921-AC-2 states the route, scale and cap
    /// refusals and FR-196-AC-9 the retention of clocks, neither the lookup.
    #[test]
    fn a_listed_clock_is_found_by_identity_whatever_the_key_order() {
        let straight = [clock("a", "1"), clock("x", "3")];
        let reversed = [clock("x", "3"), clock("a", "1")];
        with_meter(|meter| {
            for listed in [&straight, &reversed] {
                let value = |name: &str| {
                    listed_clock_value(listed, &identity(name), 2, meter)
                        .expect("listed clock value is admitted")
                };
                assert_eq!(value("a"), Some(fixture_rational(1, 2)));
                assert_eq!(value("x"), Some(fixture_rational(3, 2)));
            }
        });
    }

    /// No owning AC (see above).
    #[test]
    fn a_missing_duplicated_or_fractional_clock_names_no_value() {
        let listed = [clock("a", "1"), clock("a", "2"), clock("b", "1.5")];
        with_meter(|meter| {
            assert_eq!(
                listed_clock_value(&listed, &identity("a"), 1, meter)
                    .expect("a duplicate clock is a semantic none"),
                None
            );
            assert_eq!(
                listed_clock_value(&listed, &identity("b"), 1, meter)
                    .expect("a fractional clock is a semantic none"),
                None
            );
            assert_eq!(
                listed_clock_value(&listed, &identity("c"), 1, meter)
                    .expect("a missing clock is a semantic none"),
                None
            );
        });
    }
}
include!("timed_witness_pricing_tests.rs");

#[cfg(test)]
mod quiescent_infinity_tests {
    use super::*;
    use crate::probability_certificate::document::tests::{document, fixture_key, limits};
    use ix_trace_rs::trace;

    fn key(name: &str) -> ProbabilityProductKey {
        ProbabilityProductKey::from_canonical_bytes(name.as_bytes().to_vec())
    }

    /// The initial state `I` is a quiescent non-target state; when `reaches`,
    /// its one enabled step reaches the target `T` with probability one.
    fn graph(reaches: bool) -> CheckerGraph {
        let choices = if reaches {
            vec![vec![ProbabilityEdge {
                target: key("T"),
                probability: crate::exec_fixture::fixture_rational(1, 1),
            }]]
        } else {
            Vec::new()
        };
        CheckerGraph {
            initial_states: vec![key("I")],
            initial: key("I"),
            actions_by_state: None,
            states: [
                (
                    key("I"),
                    CheckerState {
                        terminal: None,
                        choices,
                    },
                ),
                (
                    key("T"),
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    },
                ),
            ]
            .into_iter()
            .collect(),
            scheduler_actions: Default::default(),
        }
    }

    fn value_free() -> ProbabilityCertificateDocument {
        let mut forged = document();
        forged.targets = vec![fixture_key(0)];
        forged.values.clear();
        forged.ranking.clear();
        forged
    }

    fn reaches_initial(graph: &CheckerGraph) -> bool {
        let own_bounds = ProbabilityBounds::new(&limits(), &Cancel::new());
        let own_check = ProbabilityCheck::start(&own_bounds);
        let meter = &own_check;
        some_policy_reaches_almost_surely(graph, &Cancel::new(), meter)
            .expect("the graph is small")
            .contains(&graph.initial)
    }

    fn at_least() -> Bound {
        Bound::AtLeast(crate::exec_fixture::fixture_rational(1, 1))
    }

    /// FR-921-AC-6: a quiescent state keeps its enabled steps, so a target the
    /// step reaches has a finite expected time and a value-free document
    /// claiming infinity is rejected `Malformed`; a document with values is a
    /// finite claim the checker does not derive. Before the fix the quiescent
    /// state had no moves, the target looked unreachable, and the forged
    /// document was accepted as infinite. Control: with the target unreachable
    /// the same value-free document is accepted as infinite.
    #[trace("TC-2490", "FR-921-AC-6")]
    #[test]
    fn a_value_free_infinity_over_a_quiescent_state_that_reaches_the_target_is_malformed() {
        let reaching = graph(true);
        assert!(reaches_initial(&reaching));
        let forged = value_free();
        assert_eq!(
            (quiescent_finite_verdict(reaching.initial.clone(), &forged)).unwrap(),
            rejected(
                ProbabilityCertificateRule::Malformed,
                reaching.initial.clone()
            )
        );
        assert!(matches!(
            quiescent_finite_verdict(reaching.initial.clone(), &document()),
            Err(ProbabilityDocumentError::Unsupported)
        ));

        let stuck = graph(false);
        assert!(!reaches_initial(&stuck));
        assert!(matches!(
            check_infinite_mean_time(stuck.initial.clone(), b"{}", &forged, &at_least()),
            Ok(ExactProbabilityCertificateCheck::AcceptedInfinite(_))
        ));
    }
}

#[cfg(test)]
mod deep_chain_tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    const DEPTH: usize = 100_000;

    fn key(index: usize) -> ProbabilityProductKey {
        ProbabilityProductKey::from_canonical_bytes(index.to_be_bytes().to_vec())
    }

    /// A chain of `DEPTH` states, each with one choice with one certain edge
    /// to the next, ending in a satisfied terminal.
    fn chain() -> CheckerGraph {
        let states = (0..=DEPTH)
            .map(|index| {
                let state = if index == DEPTH {
                    CheckerState {
                        terminal: Some(true),
                        choices: Vec::new(),
                    }
                } else {
                    CheckerState {
                        terminal: None,
                        choices: vec![vec![ProbabilityEdge {
                            target: key(index + 1),
                            probability: probability_fixture_integer(1),
                        }]],
                    }
                };
                (key(index), state)
            })
            .collect();
        CheckerGraph {
            initial_states: vec![key(0)],
            initial: key(0),
            states,
            scheduler_actions: BTreeMap::new(),
            actions_by_state: None,
        }
    }

    /// FR-356-AC-5: `mass_of` sums a 100,000-deep chain of states on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-5")]
    #[test]
    fn mass_of_walks_a_deep_chain_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let graph = chain();
                let start = key(0);
                let mass = mass_of(
                    &graph,
                    &BTreeMap::new(),
                    &|_, verdict| verdict,
                    &start,
                    &mut BTreeMap::new(),
                    &mut BTreeSet::new(),
                    &Cancel::new(),
                    &|_| Ok(()),
                    unbounded_probability_check(),
                )
                .expect("the chain has a mass");
                assert_eq!(mass, probability_fixture_integer(1));
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
    }

    /// FR-356-AC-5: `witness_path_scheduler` finds a viable scheduler along a
    /// 100,000-deep chain of used states on a 512 KiB stack.
    #[trace("FR-356-AC-5")]
    #[test]
    fn witness_path_scheduler_walks_a_deep_chain_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let graph = chain();
                let used: BTreeMap<ProbabilityProductKey, BTreeSet<ProbabilityProductKey>> = (0
                    ..DEPTH)
                    .map(|index| (key(index), BTreeSet::from([key(index + 1)])))
                    .collect();
                let mut chosen = BTreeMap::new();
                let viable = witness_path_scheduler(
                    &graph,
                    &used,
                    &key(0),
                    &mut chosen,
                    &mut BTreeMap::new(),
                    &mut BTreeSet::new(),
                    &Cancel::new(),
                    &|choice, target| {
                        choice.iter().any(|edge| {
                            &edge.target == target
                                && fixture_less(&probability_fixture_integer(0), &edge.probability)
                        })
                    },
                )
                .expect("the chain is walkable");
                assert!(viable);
                assert_eq!(chosen.len(), DEPTH);
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
    }

    /// FR-356-AC-5: `weighted_orderings` draws the first of 3,000 tied
    /// identities, 3,000 levels deep, on a 512 KiB stack; the second
    /// ordering reaches the edge limit.
    #[trace("FR-356-AC-5")]
    #[test]
    fn weighted_orderings_draws_a_deep_tie_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let identity = |index: usize| fsl_eval::simulation::model::ScheduledIdentity {
                    operation: "op".to_owned(),
                    receiver: fsl_replay_base::test_support::fixture_object_reference(
                        crate::fixture_universe(1),
                        crate::fixture_effective(2),
                        "n",
                    ),
                    arguments: vec![filament_exact::Value::Integer(Integer::from(index as u64))],
                };
                let identities: Vec<_> = (0..3_000).map(identity).collect();
                let tied: Vec<_> = identities
                    .iter()
                    .map(|identity| (identity, probability_fixture_integer(1)))
                    .collect();
                // The ordering's probability is 1/3000!, a denominator of about
                // 30,000 bits, so the check's scalar and storage bounds are
                // wide enough for the edge limit to be the one reached.
                let limits = ProbabilityDocumentLimits {
                    scalar_bits: 40_000,
                    storage_bytes: 256_000_000,
                    ..crate::probability_certificate::document::tests::limits()
                };
                let bounds = ProbabilityBounds::new(&limits, &Cancel::new());
                let check = ProbabilityCheck::start(&bounds);
                let mut out = Vec::new();
                let result = weighted_orderings(
                    &tied,
                    &probability_fixture_integer(1),
                    &mut out,
                    1,
                    &check,
                );
                assert!(matches!(
                    result,
                    Err(ProbabilityDocumentError::Limit {
                        limit: ProbabilityDocumentLimit::Edges,
                        ..
                    })
                ));
                assert_eq!(out.len(), 1);
                assert_eq!(out[0].0.len(), 3_000);
            })
            .expect("the thread starts")
            .join()
            .expect("the walk does not overflow the stack");
    }
}

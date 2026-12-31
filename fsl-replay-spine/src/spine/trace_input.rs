// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-330 Inputs: the trace a temporal clause is run over, as the request
//! reader builds it and the clause runner evaluates it: the observations and
//! their stamps, the finite-window input and the identities the progress
//! ledger and the canonical order read.

use filament_exact::Rational;
use fsl_eval::temporal::evidence::TraceBinding;
use fsl_eval::temporal::{ClockCover, TemporalTrace};
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

use super::evidence_ledger::{EvidenceLedgerFile, RunRelation};
use super::progress::{ObservedPosition, ProgressAssertion, ProgressLowerBoundary};
use super::SAMPLE_AUTHORITY;

/// FR-330 Inputs: the observations a temporal clause is run over, each a
/// snapshot named by its labels (FR-106).
#[derive(Debug)]
pub enum TraceInput {
    /// A finite trace: a closed trace under a bounded profile, a finite
    /// prefix under the infinite-trace profile.
    Finite(Vec<DocumentRef>),
    /// A finite event-position or fixed-sample trace with progress (FR-504).
    Progressed {
        /// The admitted observations.
        trace: Vec<DocumentRef>,
        /// The progress assertion for this request.
        progress: ProgressAssertion,
        /// Whether the first position is an authoritative origin.
        lower_boundary: ProgressLowerBoundary,
        /// The profile, clock binding name and clock parameters the trace
        /// asserts (FR-522), compared with the clause's before any position
        /// is visited.
        binding: TraceBinding,
    },
    /// A timestamped-event trace with progress (FR-501).
    Timestamped {
        /// The observations, in any order: the evaluator reads them in
        /// canonical order (FR-501 "Canonical order") and never consults the
        /// listing.
        observations: Vec<TimestampedObservation>,
        /// The progress assertion for this request.
        progress: ProgressAssertion,
        /// The rest of the finite-window input (FR-330, FR-501 Inputs).
        window: Box<TimestampedWindow>,
    },
    /// A finite timed prefix or exact timed lasso (FR-642).
    Timed {
        /// The stamped positions before the loop.
        prefix: Vec<TimedObservation>,
        /// The repeating positions; empty for a finite trace.
        repeat: Vec<TimedObservation>,
        /// The timed lasso's period, required when `repeat` is non-empty.
        period: Option<Rational>,
        /// The finite recording's completeness boundary.
        through: Option<Rational>,
        /// The time binding asserted by an in-process caller; request-file
        /// traces instead take the binding from their authenticated clock row.
        binding: Option<Box<TraceBinding>>,
    },
    /// A lasso: `prefix`, then `repeat` forever. Its last position re-enters
    /// the first position of `repeat`.
    Lasso {
        /// The positions before the loop.
        prefix: Vec<DocumentRef>,
        /// The positions of the loop; the loop is empty only in a malformed
        /// lasso, which the evaluator refuses.
        repeat: Vec<DocumentRef>,
    },
    /// A model-arm behaviour (FR-641 `model`, FSpec FR-364): an initial state,
    /// the universes, and the steps of its prefix and loop; FR-330 reconstructs
    /// its positions as FR-329 states for `Lasso::Model`.
    Model {
        /// The initial-state snapshot.
        initial: DocumentRef,
        /// The snapshots whose complete populations are the universes.
        universes: Vec<DocumentRef>,
        /// The steps before the loop.
        prefix: Vec<crate::ModelStep>,
        /// The steps of the loop, a terminal stutter step excluded.
        repeat: Vec<crate::ModelStep>,
        /// Whether the loop is the one terminal stutter step.
        terminal_stutter: bool,
        /// FR-641, FR-255 `expansion.max_candidates`: the most candidates one
        /// step reconstruction expands before the run stops `incomplete`.
        max_candidates: u64,
    },
}

/// One snapshot or sample at an exact rational time stamp (FR-642).
#[derive(Debug)]
pub struct TimedObservation {
    /// The position's admitted observation.
    pub document: DocumentRef,
    /// The exact stamp in the bound clock unit.
    pub stamp: Rational,
}

impl TraceInput {
    /// The wire member that names this trace's kind (FR-641 "Trace kinds"):
    /// the kind FR-645 reports as `supplied`.
    pub fn kind(&self) -> &'static str {
        match self {
            Self::Finite(_) => "finite",
            Self::Progressed { .. } => "progressed",
            Self::Timestamped { .. } => "timestamped",
            Self::Timed { .. } => "timed",
            Self::Lasso { .. } => "lasso",
            Self::Model { .. } => "model",
        }
    }

    /// FR-645: the member path, from `clause`, of the part of a request-file
    /// trace the refusal `reason` is about.
    pub fn request_pointer(&self, reason: &str) -> String {
        let kind = self.kind();
        match (reason, self) {
            ("ledger-without-progress", _) => "selection.temporal.ledger".to_owned(),
            ("empty-lasso-loop", Self::Model { .. }) => {
                "selection.temporal.trace.model.loop".to_owned()
            }
            ("empty-lasso-loop", _) => "selection.temporal.trace.lasso.loop".to_owned(),
            ("empty-finite-trace", Self::Progressed { .. }) => {
                "selection.temporal.trace.progressed.positions".to_owned()
            }
            _ => format!("selection.temporal.trace.{kind}"),
        }
    }

    /// Every observation, in position order.
    pub fn documents(&self) -> Box<dyn Iterator<Item = &DocumentRef> + '_> {
        match self {
            Self::Finite(positions)
            | Self::Progressed {
                trace: positions, ..
            } => Box::new(positions.iter()),
            Self::Timestamped {
                observations,
                progress,
                window,
            } => Box::new(
                ordered_timestamped_positions(&Timestamped {
                    observations,
                    progress: *progress,
                    window,
                })
                .into_iter()
                .map(|(_, observation)| &observation.document),
            ),
            Self::Timed { prefix, repeat, .. } => Box::new(
                prefix
                    .iter()
                    .chain(repeat)
                    .map(|observation| &observation.document),
            ),
            Self::Lasso { prefix, repeat } => Box::new(prefix.iter().chain(repeat)),
            Self::Model {
                initial, universes, ..
            } => Box::new(std::iter::once(initial).chain(universes)),
        }
    }
}

/// Internal operations on [`TraceInput`] used by higher replay layers.
#[doc(hidden)]
pub trait TraceInputExt: Sized {
    /// Whether the trace carries a progress assertion a ledger can retain
    /// (FR-502 Inputs). A `Finite` trace and a `Lasso` carry none: a lasso is
    /// the whole infinite behavior and a finite trace is its own closure.
    fn carries_progress(&self) -> bool;
    /// The progress assertion and position identities carried by this trace.
    fn progress(&self) -> Option<(ProgressAssertion, Vec<ObservedPosition>)>;
    /// The progress assertion, and the identities of the positions listed
    /// from index `from` on (FR-820: a carried state lists only the ones its
    /// ledger has not admitted).
    fn progress_from(&self, from: usize) -> Option<(ProgressAssertion, Vec<ObservedPosition>)>;
    /// The identity and stamp of the position listed at `index` of a
    /// progress-carrying trace.
    fn position_at(&self, index: usize) -> Option<ObservedPosition>;
    /// The number of positions a progress-carrying trace lists.
    fn listed(&self) -> usize;
    /// The trace's shape, or `None` when its length exceeds `u64`.
    fn shape(&self) -> Option<crate::spine_eval_api::SpineTrace>;
}

impl TraceInputExt for TraceInput {
    fn carries_progress(&self) -> bool {
        match self {
            Self::Progressed { .. } | Self::Timestamped { .. } => true,
            Self::Finite(_) | Self::Timed { .. } | Self::Lasso { .. } | Self::Model { .. } => false,
        }
    }
    fn progress(&self) -> Option<(ProgressAssertion, Vec<ObservedPosition>)> {
        self.progress_from(0)
    }
    fn progress_from(&self, from: usize) -> Option<(ProgressAssertion, Vec<ObservedPosition>)> {
        match self {
            Self::Progressed {
                trace, progress, ..
            } => Some((
                *progress,
                (from..trace.len())
                    .map(|index| self.position_at(index))
                    .collect::<Option<Vec<_>>>()?,
            )),
            Self::Timestamped {
                observations,
                progress,
                ..
            } => Some((
                *progress,
                (from..observations.len())
                    .map(|index| self.position_at(index))
                    .collect::<Option<Vec<_>>>()?,
            )),
            Self::Finite(_) | Self::Timed { .. } | Self::Lasso { .. } | Self::Model { .. } => None,
        }
    }
    fn position_at(&self, index: usize) -> Option<ObservedPosition> {
        match self {
            Self::Progressed { trace, .. } => {
                let document = trace.get(index)?;
                Some(ObservedPosition {
                    identity: document_identity(document),
                    stamp: u64::try_from(index).ok()?,
                    fingerprint: document_fingerprint(document),
                })
            }
            Self::Timestamped { observations, .. } => {
                let observation = observations.get(index)?;
                Some(ObservedPosition {
                    identity: document_identity(&observation.document),
                    stamp: observation.stamp,
                    fingerprint: document_fingerprint(&observation.document),
                })
            }
            Self::Finite(_) | Self::Timed { .. } | Self::Lasso { .. } | Self::Model { .. } => None,
        }
    }
    fn listed(&self) -> usize {
        match self {
            Self::Progressed { trace, .. } => trace.len(),
            Self::Timestamped { observations, .. } => observations.len(),
            Self::Timed { prefix, repeat, .. } => prefix.len().saturating_add(repeat.len()),
            Self::Finite(positions) => positions.len(),
            Self::Lasso { prefix, repeat } => prefix.len().saturating_add(repeat.len()),
            Self::Model { .. } => 0,
        }
    }
    fn shape(&self) -> Option<TemporalTrace> {
        match self {
            Self::Finite(positions)
            | Self::Progressed {
                trace: positions, ..
            } => Some(TemporalTrace::Finite {
                len: u64::try_from(positions.len()).ok()?,
            }),
            Self::Timestamped { observations, .. } => Some(TemporalTrace::Finite {
                len: u64::try_from(observations.len()).ok()?,
            }),
            Self::Timed { prefix, repeat, .. } if repeat.is_empty() => {
                Some(TemporalTrace::Finite {
                    len: u64::try_from(prefix.len()).ok()?,
                })
            }
            Self::Timed { prefix, repeat, .. } => Some(TemporalTrace::Lasso {
                prefix: u64::try_from(prefix.len()).ok()?,
                loop_len: u64::try_from(repeat.len()).ok()?,
            }),
            Self::Lasso { prefix, repeat } => Some(TemporalTrace::Lasso {
                prefix: u64::try_from(prefix.len()).ok()?,
                loop_len: u64::try_from(repeat.len()).ok()?,
            }),
            // A model behaviour is reconstructed from its steps, not read as
            // observations.
            Self::Model { .. } => None,
        }
    }
}

/// FR-641: a record sample as one position of a
/// [`ClauseRunSelection::SampledTemporal`](super::ClauseRunSelection)
/// trace. `canonical` is the sample's canonical JSON object text; it is the
/// position's identity, so the progress ledger and the canonical order of a
/// timestamped trace read a sample as they read a snapshot's labels.
pub fn sample_position(canonical: &str) -> DocumentRef {
    DocumentRef {
        authority: SAMPLE_AUTHORITY.to_owned(),
        identity: canonical.to_owned(),
    }
}

/// FR-330-AC-18, FR-643 Decision, FR-993: the record sample at `index` of a
/// trace, cited by its index, never by its value. A progress-carrying trace
/// also carries the sample's content `fingerprint` (`sample_fingerprint_with`)
/// for its ledger entry: the run holds it after the index (`<index>#<fp>`),
/// and every identity, citation and order reads the index alone
/// ([`indexed_sample`]).
#[doc(hidden)]
pub fn sample_index(index: u64, fingerprint: Option<&str>) -> DocumentRef {
    DocumentRef {
        authority: SAMPLE_AUTHORITY.to_owned(),
        identity: match fingerprint {
            Some(fingerprint) => format!("{index}#{fingerprint}"),
            None => index.to_string(),
        },
    }
}

/// The index of a record sample [`sample_index`] names, and the content
/// fingerprint it carries, if any. `None` for a sample named by its text and
/// for every other document.
#[ix_trace_rs::string_edge]
#[doc(hidden)]
pub fn indexed_sample(document: &DocumentRef) -> Option<(u64, Option<&str>)> {
    if document.authority != SAMPLE_AUTHORITY {
        return None;
    }
    match document.identity.split_once('#') {
        Some((index, fingerprint)) => Some((index.parse().ok()?, Some(fingerprint))),
        None => Some((document.identity.parse().ok()?, None)),
    }
}

/// The ledger identity of a position's document: its labels, and for a
/// record sample named by its index, the index alone (FR-330, FR-993): the
/// content fingerprint is the covered entry's own member, never part of the
/// identity.
#[doc(hidden)]
pub fn document_identity(document: &DocumentRef) -> String {
    document_identity_labels(&document.authority, &document.identity)
}

/// The ledger identity for borrowed observation labels, with the same sample
/// index rule as [`document_identity`].
#[doc(hidden)]
pub fn document_identity_labels(authority: &str, document: &str) -> String {
    let index = indexed_sample_labels(authority, document).map(|(index, _)| index.to_string());
    let identity = index.as_deref().unwrap_or(document);
    format!(
        "{}:{}{}:{}",
        authority.len(),
        authority,
        identity.len(),
        identity,
    )
}

fn indexed_sample_labels<'a>(authority: &str, identity: &'a str) -> Option<(u64, Option<&'a str>)> {
    if authority != SAMPLE_AUTHORITY {
        return None;
    }
    match identity.split_once('#') {
        Some((index, fingerprint)) => Some((index.parse().ok()?, Some(fingerprint))),
        None => Some((identity.parse().ok()?, None)),
    }
}

/// The content fingerprint a record sample named by its index carries
/// (FR-993), for its covered ledger entry.
fn document_fingerprint(document: &DocumentRef) -> Option<String> {
    indexed_sample(document).and_then(|(_, fingerprint)| fingerprint.map(str::to_owned))
}

fn document_fingerprint_labels(authority: &str, identity: &str) -> Option<String> {
    indexed_sample_labels(authority, identity)
        .and_then(|(_, fingerprint)| fingerprint.map(str::to_owned))
}

/// One timestamped atom valuation, absent from its observation, named by
/// position and atom.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TimestampedMissingValuation {
    /// Zero-based trace position.
    pub position: u64,
    /// Zero-based checked formula node of the `holds` atom.
    pub atom: u64,
}

/// An admitted order key comparable only within one authority.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TimestampedOrderKey {
    /// Identity of the authority that assigned the key.
    pub authority: String,
    /// Key within that authority's ordered domain.
    pub key: i64,
}

/// FR-330 Inputs: the finite-window input beyond its observations and
/// progress.
#[derive(Clone, Debug)]
pub struct TimestampedWindow {
    /// The profile, clock binding name and clock parameters the trace asserts
    /// (FR-522), required: a trace with no binding is refused at stage
    /// `admit` (FR-330-AC-11).
    pub binding: Option<TraceBinding>,
    /// Whether the first represented position is an authoritative origin
    /// (the lower-boundary kind).
    pub authoritative_origin: bool,
    /// The cover the trace declares for its stamps (FR-501 Inputs); `None` is
    /// `Exact`. The checked clause's clock configuration names the timestamp
    /// unit only, so the cover has no other source.
    pub cover: Option<TimestampedCover>,
    /// Atom valuations absent from an admitted observation (FSpec FR-160):
    /// each is a position, by its index in `observations`, and the zero-based
    /// `holds` formula node of the checked clause.
    pub missing_valuations: Vec<TimestampedMissingValuation>,
    /// The interval stamps, arrival watermarks and late-data cutoff, and
    /// the late observations a repair admits (FR-501, FR-526, FR-966).
    pub late: LateInputs,
}

/// FR-501 "Bounded cover and interval stamps" and "Late-data cutoff",
/// FR-526: the per-observation uncertainty and arrival of a timestamped
/// trace, each list by the observation's index in `observations` (an empty
/// list gives no observation the member).
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct LateInputs {
    /// Each observation's interval stamp, when it has one.
    pub intervals: Vec<Option<crate::spine_eval_api::SpineEvalStampInterval>>,
    /// Each observation's arrival watermark, when it states one.
    pub arrivals: Vec<Option<u64>>,
    /// The late-data cutoff, when one is selected.
    pub cutoff: Option<crate::spine_eval_api::SpineEvalLateCutoff>,
    /// The late observations a superseding repair admits, by observation
    /// identity (FR-526).
    pub admit_late: Vec<String>,
    /// FR-526: the relation of the run's result to an earlier one.
    pub relation: RunRelation,
    /// FR-526: the evidence ledger a prior run wrote, which a correction
    /// reads.
    pub evidence_ledger: Option<EvidenceLedgerFile>,
}

/// The finite-window input as the evaluator reads it.
#[doc(hidden)]
pub struct Timestamped<'a> {
    #[doc(hidden)]
    pub observations: &'a [TimestampedObservation],
    #[doc(hidden)]
    pub progress: ProgressAssertion,
    #[doc(hidden)]
    pub window: &'a TimestampedWindow,
}

/// One timestamped observation in a progress-carrying trace.
#[derive(Clone, Debug)]
pub struct TimestampedObservation {
    /// The admitted snapshot identity.
    pub document: DocumentRef,
    /// The non-negative tick stamp.
    pub stamp: u64,
    /// The order key, when the observation has one: an order-authority
    /// identity and a key within it.
    pub order_key: Option<TimestampedOrderKey>,
}

/// A borrowed timestamped row read by a temporal evaluator. The identity and
/// order key remain owned by the trace owner for the duration of the call.
#[derive(Clone, Copy, Debug)]
#[doc(hidden)]
pub struct TimestampedObservationRef<'a> {
    /// The admitted snapshot identity's authority label.
    pub authority: &'a str,
    /// The admitted snapshot identity's identity label.
    pub identity: &'a str,
    /// The non-negative tick stamp.
    pub stamp: u64,
    /// The order key, when the observation has one.
    pub order_key: Option<&'a TimestampedOrderKey>,
}

/// Read-only source for timestamped observations during one evaluator call.
#[doc(hidden)]
pub trait TimestampedObservationSource {
    /// Number of rows available in canonical read order.
    fn len(&self) -> usize;

    /// The row at `index`, borrowed from its owner.
    fn get(&self, index: usize) -> Option<TimestampedObservationRef<'_>>;

    /// Whether test support should fail the progress-position reservation.
    #[doc(hidden)]
    fn fail_progress_reservation(&self, _requested_bytes: usize) -> bool {
        false
    }
}

#[derive(Clone, Copy)]
#[doc(hidden)]
pub enum TimestampedObservationSourceRef<'a> {
    /// A normal owned observation slice.
    Slice(&'a [TimestampedObservation]),
    /// A temporary borrowed monitor adapter.
    Borrowed(&'a dyn TimestampedObservationSource),
}

impl<'a> TimestampedObservationSourceRef<'a> {
    /// Number of source rows.
    pub fn len(self) -> usize {
        match self {
            Self::Slice(rows) => rows.len(),
            Self::Borrowed(source) => source.len(),
        }
    }

    /// Borrow one source row.
    pub fn get(self, index: usize) -> Option<TimestampedObservationRef<'a>> {
        match self {
            Self::Slice(rows) => {
                let observation = rows.get(index)?;
                Some(TimestampedObservationRef {
                    authority: &observation.document.authority,
                    identity: &observation.document.identity,
                    stamp: observation.stamp,
                    order_key: observation.order_key.as_ref(),
                })
            }
            Self::Borrowed(source) => source.get(index),
        }
    }

    fn fail_progress_reservation(self, requested_bytes: usize) -> bool {
        match self {
            Self::Slice(_) => false,
            Self::Borrowed(source) => source.fail_progress_reservation(requested_bytes),
        }
    }
}

impl TimestampedObservationSource for [TimestampedObservation] {
    fn len(&self) -> usize {
        <[TimestampedObservation]>::len(self)
    }

    fn get(&self, index: usize) -> Option<TimestampedObservationRef<'_>> {
        let observation = <[TimestampedObservation]>::get(self, index)?;
        Some(TimestampedObservationRef {
            authority: &observation.document.authority,
            identity: &observation.document.identity,
            stamp: observation.stamp,
            order_key: observation.order_key.as_ref(),
        })
    }
}

impl<'a> TimestampedReadView<'a> {
    /// Number of observations represented by the view.
    pub fn len(&self) -> usize {
        self.source_indices
            .map_or_else(|| self.source.len(), <[usize]>::len)
    }

    /// Original listing position represented by a compact read position.
    #[implements("FR-643-AC-29")]
    pub fn source_index(&self, index: usize) -> Option<usize> {
        match self.source_indices {
            Some(indices) => indices.get(index).copied(),
            None if index < self.source.len() => Some(index),
            None => None,
        }
    }

    /// Borrow the observation at a compact read position.
    #[implements("FR-643-AC-29")]
    pub fn get(&self, index: usize) -> Option<TimestampedObservationRef<'a>> {
        self.source.get(self.source_index(index)?)
    }

    /// Effective arrival watermark at a compact read position.
    pub fn arrival_at(&self, index: usize) -> Option<u64> {
        let source_index = self.source_index(index)?;
        match self.effective_arrivals {
            Some(arrivals) => arrivals.get(index).copied().flatten(),
            None => self
                .window
                .late
                .arrivals
                .get(source_index)
                .copied()
                .flatten(),
        }
    }

    /// Effective arrival watermark for an original listing position.
    #[implements("FR-643-AC-29")]
    pub fn arrival_for_source_index(&self, source_index: usize) -> Option<u64> {
        let read_index = match self.source_indices {
            Some(indices) => indices.binary_search(&source_index).ok()?,
            None if source_index < self.source.len() => source_index,
            None => return None,
        };
        self.arrival_at(read_index)
    }

    /// Whether the view contains no observations.
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// The listed observation metadata at `index`.
    pub fn position_at(&self, index: usize) -> Option<ObservedPosition> {
        let row = self.get(index)?;
        Some(ObservedPosition {
            identity: document_identity_labels(row.authority, row.identity),
            stamp: row.stamp,
            fingerprint: document_fingerprint_labels(row.authority, row.identity),
        })
    }

    /// Progress and listed rows starting at `from`.
    pub fn progress_from(
        &self,
        from: usize,
    ) -> Result<Option<(ProgressAssertion, Vec<ObservedPosition>)>, usize> {
        let mut positions = Vec::new();
        let requested = self
            .len()
            .saturating_sub(from)
            .saturating_mul(std::mem::size_of::<ObservedPosition>());
        if self.source.fail_progress_reservation(requested) {
            return Err(requested);
        }
        positions
            .try_reserve_exact(self.len().saturating_sub(from))
            .map_err(|_| requested)?;
        for index in from..self.len() {
            let Some(position) = self.position_at(index) else {
                return Ok(None);
            };
            positions.push(position);
        }
        Ok(Some((self.progress, positions)))
    }

    /// The finite trace shape represented by this view.
    pub fn shape(&self) -> Option<TemporalTrace> {
        Some(TemporalTrace::Finite {
            len: u64::try_from(self.len()).ok()?,
        })
    }
}

/// Borrowed timestamped input view used when a clause already owns canonical
/// identity rows and must not materialize a second `TraceInput` listing.
#[derive(Clone, Copy)]
#[doc(hidden)]
pub struct TimestampedReadView<'a> {
    /// The source rows, in the evaluator's read order.
    pub source: TimestampedObservationSourceRef<'a>,
    /// The progress assertion for this read.
    pub progress: ProgressAssertion,
    /// Prefix already validated by the carried admission.
    pub validated_prefix: usize,
    /// The finite-window profile and late-data controls.
    pub window: &'a TimestampedWindow,
    /// Optional original listing positions retained by a borrowed screen.
    /// Metadata in `window` remains indexed by these positions.
    pub source_indices: Option<&'a [usize]>,
    /// Effective arrival watermarks for the compact rows when screening has
    /// inherited omitted entries from earlier observations.
    pub effective_arrivals: Option<&'a [Option<u64>]>,
}

/// The identity of an observation's document for ordering (FR-106): its two
/// labels joined by NUL, which orders as the labels do field by field.
/// A record sample named by its index (FR-330-AC-18) spells the index after
/// its two-digit length, so the identities order as the indices do.
#[doc(hidden)]
pub fn observation_identity(document: &DocumentRef) -> String {
    observation_identity_labels(&document.authority, &document.identity)
}

/// Canonical order identity over borrowed labels.
#[doc(hidden)]
pub fn observation_identity_labels(authority: &str, identity: &str) -> String {
    if let Some((index, _)) = indexed_sample_labels(authority, identity) {
        // The index alone, after its length: the identities order as the
        // indices do, and the content fingerprint is no part of it (FR-993).
        let index = index.to_string();
        return format!("{}\0{:02}:{}", authority, index.len(), index);
    }
    format!("{}\0{}", authority, identity)
}

/// FR-501 "Canonical order": ascending earliest and then latest instant (an
/// observation's interval stamp, or the cover of its stamp), then ascending
/// stamp, then ascending order-authority identity (an observation without an
/// order key after every keyed one), then ascending key within the
/// authority, then ascending observation identity. A total order over
/// distinct observations: the listing order decides nothing. Each entry is
/// the observation's index in `observations` and the observation.
#[doc(hidden)]
pub fn ordered_timestamped_positions<'a>(
    input: &Timestamped<'a>,
) -> Vec<(usize, &'a TimestampedObservation)> {
    fn order(position: &TimestampedObservation) -> Option<(&str, i64)> {
        position
            .order_key
            .as_ref()
            .map(|order| (order.authority.as_str(), order.key))
    }
    let cover = eval_cover(input.window.cover);
    let span = |index: usize, position: &TimestampedObservation| {
        cover.order_span(position.stamp, interval_at(&input.window.late, index))
    };
    let mut positions: Vec<_> = input.observations.iter().enumerate().collect();
    positions.sort_by(|(left_index, left), (right_index, right)| {
        span(*left_index, left)
            .cmp(&span(*right_index, right))
            .then_with(|| left.stamp.cmp(&right.stamp))
            .then_with(|| match (order(left), order(right)) {
                (Some(left), Some(right)) => left.cmp(&right),
                (Some(_), None) => std::cmp::Ordering::Less,
                (None, Some(_)) => std::cmp::Ordering::Greater,
                (None, None) => std::cmp::Ordering::Equal,
            })
            .then_with(|| {
                observation_identity(&left.document).cmp(&observation_identity(&right.document))
            })
    });
    positions
}

/// Ordered positions over a borrowed read source. Already-canonical input is
/// kept as a borrowed range; only an out-of-order input needs a retained index
/// vector. The observations themselves always remain owned by the input.
#[doc(hidden)]
pub struct OrderedTimestampedReadPositions<'view, 'source> {
    input: &'view TimestampedReadView<'source>,
    indices: Option<Vec<(usize, usize)>>,
    len: usize,
}

impl<'view, 'source> OrderedTimestampedReadPositions<'view, 'source> {
    /// Number of valid positions in canonical read order.
    pub fn len(&self) -> usize {
        self.len
    }

    /// Whether this source has no valid positions.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Read positions in canonical order without copying observation metadata.
    pub fn iter(&self) -> OrderedTimestampedReadPositionIter<'_, 'source> {
        let indices = match self.indices.as_ref() {
            Some(indices) => ReadPositionIndices::Sorted(indices.iter()),
            None => ReadPositionIndices::Listed(0..self.input.len()),
        };
        OrderedTimestampedReadPositionIter {
            input: self.input,
            indices,
        }
    }
}

enum ReadPositionIndices<'a> {
    Listed(std::ops::Range<usize>),
    Sorted(std::slice::Iter<'a, (usize, usize)>),
}

/// Iterator over source-owned timestamped rows in canonical order.
pub struct OrderedTimestampedReadPositionIter<'view, 'source> {
    input: &'view TimestampedReadView<'source>,
    indices: ReadPositionIndices<'view>,
}

impl<'view, 'source> Iterator for OrderedTimestampedReadPositionIter<'view, 'source> {
    type Item = (usize, TimestampedObservationRef<'source>);

    fn next(&mut self) -> Option<Self::Item> {
        loop {
            let (read_index, known_source_index) = match &mut self.indices {
                ReadPositionIndices::Listed(indices) => (indices.next()?, None),
                ReadPositionIndices::Sorted(indices) => {
                    let (source_index, read_index) = indices.next()?;
                    (*read_index, Some(*source_index))
                }
            };
            let source_index = match known_source_index {
                Some(source_index) => source_index,
                None => {
                    let Some(source_index) = self.input.source_index(read_index) else {
                        continue;
                    };
                    source_index
                }
            };
            if let Some(observation) = self.input.get(read_index) {
                return Some((source_index, observation));
            }
        }
    }
}

/// FR-501 canonical order over a borrowed read source. Sorted inputs are
/// streamed directly; unsorted inputs retain only source indexes, so the
/// caller's immutable observation metadata is never copied into a second row
/// buffer.
#[implements("FR-501-AC-18", "FR-501-AC-21")]
#[doc(hidden)]
pub fn ordered_timestamped_read_positions<'view, 'source>(
    input: &'view TimestampedReadView<'source>,
) -> OrderedTimestampedReadPositions<'view, 'source> {
    fn order(position: TimestampedObservationRef<'_>) -> Option<(&str, i64)> {
        position
            .order_key
            .map(|order| (order.authority.as_str(), order.key))
    }
    let cover = eval_cover(input.window.cover);
    let compare = |(left_index, left): (usize, TimestampedObservationRef<'_>),
                   (right_index, right): (usize, TimestampedObservationRef<'_>)| {
        cover
            .order_span(left.stamp, interval_at(&input.window.late, left_index))
            .cmp(&cover.order_span(right.stamp, interval_at(&input.window.late, right_index)))
            .then_with(|| left.stamp.cmp(&right.stamp))
            .then_with(|| match (order(left), order(right)) {
                (Some(left), Some(right)) => left.cmp(&right),
                (Some(_), None) => std::cmp::Ordering::Less,
                (None, Some(_)) => std::cmp::Ordering::Greater,
                (None, None) => std::cmp::Ordering::Equal,
            })
            .then_with(|| {
                observation_identity_labels(left.authority, left.identity).cmp(
                    &observation_identity_labels(right.authority, right.identity),
                )
            })
    };

    let mut previous: Option<(usize, TimestampedObservationRef<'source>)> = None;
    let mut len = 0;
    let mut listed_is_ordered = true;
    for read_index in 0..input.len() {
        let Some(source_index) = input.source_index(read_index) else {
            continue;
        };
        let Some(observation) = input.get(read_index) else {
            continue;
        };
        len += 1;
        if previous.is_some_and(|previous| compare(previous, (source_index, observation)).is_gt()) {
            listed_is_ordered = false;
            break;
        }
        previous = Some((source_index, observation));
    }
    if listed_is_ordered {
        return OrderedTimestampedReadPositions {
            input,
            indices: None,
            len,
        };
    }

    let mut indices = Vec::with_capacity(input.len());
    for read_index in 0..input.len() {
        if let (Some(source_index), Some(_)) =
            (input.source_index(read_index), input.get(read_index))
        {
            indices.push((source_index, read_index));
        }
    }
    indices.sort_by(
        |(left_source_index, left_read_index), (right_source_index, right_read_index)| {
            let left = input.get(*left_read_index);
            let right = input.get(*right_read_index);
            match (left, right) {
                (Some(left), Some(right)) => {
                    compare((*left_source_index, left), (*right_source_index, right))
                }
                (Some(_), None) => std::cmp::Ordering::Less,
                (None, Some(_)) => std::cmp::Ordering::Greater,
                (None, None) => std::cmp::Ordering::Equal,
            }
        },
    );
    len = indices.len();
    OrderedTimestampedReadPositions {
        input,
        indices: Some(indices),
        len,
    }
}

#[cfg(test)]
mod ordered_read_position_tests {
    use super::*;
    use crate::spine::progress::{ProgressClosure, ProgressCompleteness};
    use ix_trace_rs::trace;

    fn observation(
        identity: &str,
        stamp: u64,
        order_key: Option<(&str, i64)>,
    ) -> TimestampedObservation {
        TimestampedObservation {
            document: DocumentRef {
                authority: "fixture".to_owned(),
                identity: identity.to_owned(),
            },
            stamp,
            order_key: order_key.map(|(authority, key)| TimestampedOrderKey {
                authority: authority.to_owned(),
                key,
            }),
        }
    }

    fn window() -> TimestampedWindow {
        TimestampedWindow {
            binding: None,
            authoritative_origin: true,
            cover: None,
            missing_valuations: Vec::new(),
            late: LateInputs::default(),
        }
    }

    fn view<'a>(
        observations: &'a [TimestampedObservation],
        window: &'a TimestampedWindow,
    ) -> TimestampedReadView<'a> {
        TimestampedReadView {
            source: TimestampedObservationSourceRef::Slice(observations),
            progress: ProgressAssertion {
                watermark: 0,
                completeness: ProgressCompleteness::Complete { through: 0 },
                scope: ProgressClosure::Closed,
                execution: ProgressClosure::Closed,
            },
            validated_prefix: 0,
            window,
            source_indices: None,
            effective_arrivals: None,
        }
    }

    #[trace("FR-501-AC-18")]
    #[test]
    fn canonical_read_order_streams_without_a_second_position_buffer() {
        let observations = [
            observation("first", 0, None),
            observation("second", 2, None),
            observation("third", 5, None),
        ];
        let window = window();
        let input = view(&observations, &window);

        let ordered = ordered_timestamped_read_positions(&input);
        assert_eq!(ordered.len(), observations.len());
        assert_eq!(ordered.iter().count(), observations.len());
        assert!(ordered.indices.is_none());
    }

    #[trace("FR-501-AC-18", "FR-501-AC-21")]
    #[test]
    fn unsorted_read_positions_keep_stamp_and_same_stamp_key_order() {
        let observations = [
            observation("late", 5, None),
            observation("keyless", 0, None),
            observation("b1", 0, Some(("B", 1))),
            observation("a1", 0, Some(("A", 1))),
        ];
        let window = window();
        let input = view(&observations, &window);
        let ordered = ordered_timestamped_read_positions(&input);

        assert!(ordered.indices.is_some());
        assert_eq!(
            ordered
                .iter()
                .map(|(_, observation)| observation.identity)
                .collect::<Vec<_>>(),
            ["a1", "b1", "keyless", "late"]
        );
    }
}

/// FR-330 Inputs: the `{population, key}` object the clause's `over`
/// parameter names, resolved in the observation at position 0.
#[derive(Clone, Debug)]
pub struct OverObject {
    /// The population identity.
    pub population: fsl_semantics::model::key::PopulationKey,
    /// The object's declared key.
    pub key: String,
}

/// The declared cover of a trace's stamps (FR-501 Inputs).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TimestampedCover {
    /// A stamp is the instant itself.
    Exact,
    /// A counter reading `k` covers `[k, k+1)` widened by `uncertainty` ticks
    /// on each side.
    Counter {
        /// The widening `u`, in ticks.
        uncertainty: u64,
    },
    /// A point stamp `t` covers the closed interval `[t-u, t+u]` (FR-501
    /// "Bounded cover and interval stamps").
    Bounded {
        /// The widening `u`, in ticks.
        uncertainty: u64,
    },
}

/// The cover a trace's stamps are read under, as the evaluator names it.
#[doc(hidden)]
pub fn eval_cover(cover: Option<TimestampedCover>) -> crate::spine_eval_api::SpineClockCover {
    match cover.unwrap_or(TimestampedCover::Exact) {
        TimestampedCover::Exact => ClockCover::Exact,
        TimestampedCover::Counter { uncertainty } => ClockCover::Counter { uncertainty },
        TimestampedCover::Bounded { uncertainty } => ClockCover::Bounded { uncertainty },
    }
}

/// The interval stamp of the observation at input `position`, if any.
#[doc(hidden)]
pub fn interval_at(
    late: &LateInputs,
    position: usize,
) -> Option<crate::spine_eval_api::SpineEvalStampInterval> {
    late.intervals.get(position).copied().flatten()
}

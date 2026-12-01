// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-107: explicitly bounded native consequent observation, independent of
//! semantic accounting and the claim-level separating-witness trail.

use std::mem::size_of;
use std::sync::Arc;

use filament_exact::{NodeKey, Origin, Role};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion, SourceRegionRef};
use ix_trace_rs::implements;

/// Caller-owned observation allowances. Both are required; zero admits nothing.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ConsequentObservationLimits {
    /// Cumulative logical bytes retained by recording and output conversion.
    pub retained_bytes: u64,
    /// Recorder actions and skipped-subtree node/edge visits.
    pub work_units: u64,
}

/// The native state of one authored implication consequent.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConsequentState {
    /// A false antecedent skipped the consequent.
    Skipped,
    /// A true antecedent entered the consequent.
    Entered,
    /// An enclosing native decision skipped this implication's operand.
    NotReached,
}

/// One actual nested body evaluation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ConsequentContextKind {
    /// A binder's body at its native zero-based visit position.
    Element {
        /// The actual zero-based position visited in the native domain.
        index: u64,
    },
    /// The actual selected function or effective-precondition body.
    Call {
        /// The actual selected body occurrence, in its owning package.
        body: OccurrenceKey,
    },
}

/// An actual element/call context; its index in the arena identifies this visit.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConsequentContext {
    /// The enclosing actual context, or the root clause.
    pub parent: Option<usize>,
    /// The native binder/call occurrence.
    pub site: OccurrenceKey,
    /// The actual body entry.
    pub kind: ConsequentContextKind,
}

/// A context reference sharing one arena with the other output events.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConsequentContextRef {
    /// This visit's arena index.
    pub index: usize,
    /// The parent-linked actual visits of the evaluation.
    pub arena: Arc<Vec<ConsequentContext>>,
}

/// Native source-independent identity and state of one consequent occurrence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObservedConsequent {
    /// The authored implication occurrence in its owning package.
    pub implication: OccurrenceKey,
    /// Its consequent's actual occurrence.
    pub consequent: OccurrenceKey,
    /// The actual enclosing context, or the root clause.
    pub context: Option<usize>,
    /// The native decision (published only after all pending decisions settle).
    pub state: ConsequentState,
}

/// Why a complete expanded observation cannot be published.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConsequentObservationRefusal {
    /// Observation bytes/work, addressable storage or allocation were exhausted.
    Limit,
    /// The native node had no authoritative source occurrence.
    Attribution,
    /// Native evaluation did not settle every entered implication.
    Decision,
}

pub(crate) type OccurrenceParts<'a> = (&'a NodeKey, &'a Origin);

pub(crate) enum ContextEntry<'a> {
    Element(u64),
    Call(OccurrenceParts<'a>),
}

/// One request's optional observer. Failure disables recording, not evaluation.
#[derive(Debug)]
pub struct ConsequentObservation {
    limits: ConsequentObservationLimits,
    bytes: u64,
    work: u64,
    failed: Option<ConsequentObservationRefusal>,
    pub(crate) contexts: Vec<ConsequentContext>,
    pub(crate) events: Vec<ObservedConsequent>,
    open: Vec<usize>,
    pub(crate) current: Option<usize>,
}

impl ConsequentObservation {
    #[implements("FR-107-AC-23")]
    pub(crate) fn new(limits: ConsequentObservationLimits) -> Self {
        Self {
            limits,
            bytes: 0,
            work: 0,
            failed: None,
            contexts: Vec::new(),
            events: Vec::new(),
            open: Vec::new(),
            current: None,
        }
    }

    /// Actual body visits, available for native source/package comparisons.
    #[implements("FR-107-AC-21", "FR-107-AC-22")]
    pub fn contexts(&self) -> &[ConsequentContext] {
        &self.contexts
    }

    /// A complete stream, or its whole-observation refusal.
    #[implements("FR-107-AC-23")]
    pub fn events(&self) -> Result<&[ObservedConsequent], ConsequentObservationRefusal> {
        if let Some(failure) = self.failed {
            return Err(failure);
        }
        if !self.open.is_empty() {
            return Err(ConsequentObservationRefusal::Decision);
        }
        Ok(&self.events)
    }

    /// Transfer a complete native stream without cloning its identity records.
    #[implements("FR-107-AC-23")]
    pub fn take_events(&mut self) -> Result<Vec<ObservedConsequent>, ConsequentObservationRefusal> {
        self.events()?;
        Ok(std::mem::take(&mut self.events))
    }

    /// Admit output ownership/work from the same allowance as native recording.
    #[implements("FR-107-AC-23")]
    pub fn admit_output(
        &mut self,
        bytes: usize,
        work: u64,
    ) -> Result<(), ConsequentObservationRefusal> {
        self.admit(bytes, work)
            .then_some(())
            .ok_or(self.failed.unwrap_or(ConsequentObservationRefusal::Limit))
    }

    /// Reserve output/scratch slots before growth. Capacity, including unused
    /// slots, draws on the same byte allowance; payload copies are admitted
    /// separately. Geometric growth bounds total copying by the record count.
    #[implements("FR-107-AC-23")]
    pub fn reserve_output<T>(
        &mut self,
        values: &mut Vec<T>,
    ) -> Result<(), ConsequentObservationRefusal> {
        self.admit_output(0, 0)?;
        if Self::reserve(values, &mut self.bytes, self.limits.retained_bytes) {
            Ok(())
        } else {
            self.fail(ConsequentObservationRefusal::Limit);
            Err(ConsequentObservationRefusal::Limit)
        }
    }

    #[implements("FR-107-AC-23")]
    fn reserve<T>(values: &mut Vec<T>, bytes: &mut u64, bound: u64) -> bool {
        if values.len() < values.capacity() {
            return true;
        }
        let Ok(size) = u64::try_from(size_of::<T>()) else {
            return false;
        };
        if size == 0 {
            return true;
        }
        let available = bound.saturating_sub(*bytes) / size;
        let geometric = values.capacity().max(1);
        let extra =
            usize::try_from(available).map_or(geometric, |available| geometric.min(available));
        if extra == 0 {
            return false;
        }
        let Some(amount) = u64::try_from(extra)
            .ok()
            .and_then(|extra| extra.checked_mul(size))
        else {
            return false;
        };
        let Some(total) = bytes.checked_add(amount).filter(|total| *total <= bound) else {
            return false;
        };
        let previous = values.capacity();
        if values.try_reserve_exact(extra).is_err() {
            return false;
        }
        let actual = values
            .capacity()
            .checked_sub(previous)
            .and_then(|slots| u64::try_from(slots).ok()?.checked_mul(size));
        let Some(actual_total) = actual
            .and_then(|amount| bytes.checked_add(amount))
            .filter(|total| *total <= bound)
        else {
            *values = Vec::new();
            return false;
        };
        debug_assert!(actual_total >= total);
        *bytes = actual_total;
        true
    }

    #[implements("FR-107-AC-23")]
    pub(crate) fn active(&self) -> bool {
        self.failed.is_none()
    }

    #[implements("FR-107-AC-23")]
    pub(crate) fn fail(&mut self, failure: ConsequentObservationRefusal) {
        self.failed.get_or_insert(failure);
    }

    #[implements("FR-107-AC-23")]
    pub(crate) fn admit(&mut self, bytes: usize, work: u64) -> bool {
        if !self.active() {
            return false;
        }
        let next = u64::try_from(bytes)
            .ok()
            .and_then(|bytes| self.bytes.checked_add(bytes))
            .zip(self.work.checked_add(work));
        match next {
            Some((bytes, work))
                if bytes <= self.limits.retained_bytes && work <= self.limits.work_units =>
            {
                self.bytes = bytes;
                self.work = work;
                true
            }
            _ => {
                self.fail(ConsequentObservationRefusal::Limit);
                false
            }
        }
    }

    #[implements("FR-107-AC-23")]
    fn copy_admitted_text(&mut self, text: &str) -> Result<String, ConsequentObservationRefusal> {
        let mut copied = String::new();
        if copied.try_reserve_exact(text.len()).is_err() {
            self.fail(ConsequentObservationRefusal::Limit);
            return Err(ConsequentObservationRefusal::Limit);
        }
        self.admit_output(copied.capacity().saturating_sub(text.len()), 0)?;
        copied.push_str(text);
        Ok(copied)
    }

    #[implements("FR-107-AC-23")]
    fn copy_occurrence(
        &mut self,
        (node, origin): OccurrenceParts<'_>,
    ) -> Result<OccurrenceKey, ConsequentObservationRefusal> {
        let role = origin.role().as_str();
        self.admit_output(role.len(), 0)?;
        let role = self.copy_admitted_text(role)?;
        Ok(OccurrenceKey::new(
            node.clone(),
            Origin::new(Role::new(role), origin.ordinal()),
        ))
    }

    /// Admit both document labels before fallibly copying either one.
    #[implements("FR-107-AC-23")]
    pub fn copy_region(
        &mut self,
        region: SourceRegionRef<'_>,
    ) -> Result<SourceRegion, ConsequentObservationRefusal> {
        let source = region.source();
        let Some(bytes) = source
            .authority()
            .len()
            .checked_add(source.identity().len())
        else {
            self.fail(ConsequentObservationRefusal::Limit);
            return Err(ConsequentObservationRefusal::Limit);
        };
        self.admit_output(bytes, 0)?;
        let authority = self.copy_admitted_text(source.authority())?;
        let identity = self.copy_admitted_text(source.identity())?;
        let owned = RawSourceRef::new(authority, identity)
            .and_then(|source| SourceRegion::new(source, region.start(), region.end()));
        owned.map_err(|_| {
            self.fail(ConsequentObservationRefusal::Attribution);
            ConsequentObservationRefusal::Attribution
        })
    }

    #[implements("FR-107-AC-21", "FR-107-AC-22", "FR-107-AC-23")]
    pub(crate) fn enter(
        &mut self,
        site: OccurrenceParts<'_>,
        kind: ContextEntry<'_>,
    ) -> Option<usize> {
        let previous = self.current;
        if !self.admit(0, 1)
            || !Self::reserve(
                &mut self.contexts,
                &mut self.bytes,
                self.limits.retained_bytes,
            )
        {
            self.fail(ConsequentObservationRefusal::Limit);
            return previous;
        }
        let Ok(site) = self.copy_occurrence(site) else {
            return previous;
        };
        let kind = match kind {
            ContextEntry::Element(index) => ConsequentContextKind::Element { index },
            ContextEntry::Call(body) => {
                let Ok(body) = self.copy_occurrence(body) else {
                    return previous;
                };
                ConsequentContextKind::Call { body }
            }
        };
        let index = self.contexts.len();
        self.contexts.push(ConsequentContext {
            parent: previous,
            site,
            kind,
        });
        self.current = Some(index);
        previous
    }

    #[implements("FR-107-AC-21", "FR-107-AC-23")]
    pub(crate) fn implication(
        &mut self,
        implication: OccurrenceParts<'_>,
        consequent: OccurrenceParts<'_>,
        state: Option<ConsequentState>,
    ) {
        if !self.admit(0, 1)
            || !Self::reserve(
                &mut self.events,
                &mut self.bytes,
                self.limits.retained_bytes,
            )
            || (state.is_none()
                && !Self::reserve(&mut self.open, &mut self.bytes, self.limits.retained_bytes))
        {
            self.fail(ConsequentObservationRefusal::Limit);
            return;
        }
        let Ok(implication) = self.copy_occurrence(implication) else {
            return;
        };
        let Ok(consequent) = self.copy_occurrence(consequent) else {
            return;
        };
        if state.is_none() {
            self.open.push(self.events.len());
        }
        self.events.push(ObservedConsequent {
            implication,
            consequent,
            context: self.current,
            state: state.unwrap_or(ConsequentState::NotReached),
        });
    }

    #[implements("FR-107-AC-21", "FR-107-AC-23")]
    pub(crate) fn decide(&mut self, value: bool) {
        if !self.admit(0, 1) {
            return;
        }
        let event = self.open.pop().and_then(|index| self.events.get_mut(index));
        match event {
            Some(event) if event.context == self.current => {
                event.state = if value {
                    ConsequentState::Entered
                } else {
                    ConsequentState::Skipped
                }
            }
            _ => self.fail(ConsequentObservationRefusal::Decision),
        }
    }

    /// Move actual contexts into the output's shared parent arena.
    #[implements("FR-107-AC-23")]
    pub fn take_contexts(
        &mut self,
    ) -> Result<Arc<Vec<ConsequentContext>>, ConsequentObservationRefusal> {
        self.admit_output(
            size_of::<Vec<ConsequentContext>>() + 2 * size_of::<usize>(),
            1,
        )?;
        Ok(Arc::new(std::mem::take(&mut self.contexts)))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-107-AC-23", "FR-109-AC-17")]
    #[test]
    fn observation_identity_and_source_copies_allocate_only_after_byte_admission() {
        let node = NodeKey::new(
            "fixture",
            vec![filament_exact::PathSegment::Text("site".into())],
            0,
        )
        .unwrap();
        let origin = Origin::new(Role::new("expression"), 7);
        let source = RawSourceRef::new("authority", "source.native").unwrap();
        let region = SourceRegionRef::new(&source, 3, 19).unwrap();
        let role_bytes = origin.role().as_str().len() as u64;
        let source_bytes = (source.authority().len() + source.identity().len()) as u64;
        let _ = allocation_counter::measure(|| {});
        for bytes in [0, role_bytes - 1] {
            let mut observation = ConsequentObservation::new(ConsequentObservationLimits {
                retained_bytes: bytes,
                work_units: 0,
            });
            let mut result = None;
            let allocations = allocation_counter::measure(|| {
                result = Some(observation.copy_occurrence((&node, &origin)))
            });
            assert_eq!(result.unwrap(), Err(ConsequentObservationRefusal::Limit));
            assert_eq!(
                allocations.count_total, 0,
                "a denied role must not be cloned first"
            );
            assert_eq!(observation.bytes, 0);
        }
        for bytes in [0, source_bytes - 1] {
            let mut observation = ConsequentObservation::new(ConsequentObservationLimits {
                retained_bytes: bytes,
                work_units: 0,
            });
            let mut result = None;
            let allocations =
                allocation_counter::measure(|| result = Some(observation.copy_region(region)));
            assert_eq!(result.unwrap(), Err(ConsequentObservationRefusal::Limit));
            assert_eq!(
                allocations.count_total, 0,
                "both labels must be admitted before either copy"
            );
            assert_eq!(observation.bytes, 0);
        }
        let mut observation = ConsequentObservation::new(ConsequentObservationLimits {
            retained_bytes: role_bytes + source_bytes,
            work_units: 0,
        });
        let mut occurrence = None;
        let allocations = allocation_counter::measure(|| {
            occurrence = Some(observation.copy_occurrence((&node, &origin)))
        });
        assert_eq!(allocations.count_total, 1);
        let occurrence = occurrence.unwrap().unwrap();
        assert_eq!(occurrence.node(), &node);
        assert_eq!(occurrence.origin(), &origin);
        let mut copied = None;
        let allocations =
            allocation_counter::measure(|| copied = Some(observation.copy_region(region)));
        assert_eq!(allocations.count_total, 2);
        let copied = copied.unwrap().unwrap();
        assert_eq!(copied.source(), &source);
        assert_eq!((copied.start(), copied.end()), (3, 19));
        assert_eq!(observation.bytes, role_bytes + source_bytes);
    }

    #[trace("FR-107-AC-23")]
    #[test]
    fn observation_counts_unused_capacity_and_admits_the_exact_byte_boundary() {
        let mut observation = ConsequentObservation::new(ConsequentObservationLimits {
            retained_bytes: 24,
            work_units: 10,
        });
        let mut output = Vec::<u64>::new();
        observation.reserve_output(&mut output).unwrap();
        output.push(1);
        observation.reserve_output(&mut output).unwrap();
        assert_eq!(
            (output.len(), output.capacity(), observation.bytes),
            (1, 2, 16)
        );
        output.push(2);
        observation.reserve_output(&mut output).unwrap();
        output.push(3);
        assert_eq!((output.capacity(), observation.bytes), (3, 24));
        assert_eq!(
            observation.reserve_output(&mut output),
            Err(ConsequentObservationRefusal::Limit)
        );
        assert_eq!(
            observation.events(),
            Err(ConsequentObservationRefusal::Limit)
        );
        assert_eq!(output, [1, 2, 3]);
    }

    #[trace("FR-107-AC-23")]
    #[test]
    fn observation_allowances_admit_exactly_and_refuse_the_entire_stream() {
        let mut observation = ConsequentObservation::new(ConsequentObservationLimits {
            retained_bytes: 10,
            work_units: 3,
        });
        assert!(observation.admit(10, 3));
        assert_eq!(observation.events().unwrap(), []);
        assert!(!observation.admit(1, 0));
        assert_eq!(
            observation.events(),
            Err(ConsequentObservationRefusal::Limit)
        );
        assert_eq!((observation.bytes, observation.work), (10, 3));
        let mut observation = ConsequentObservation::new(ConsequentObservationLimits {
            retained_bytes: 10,
            work_units: 3,
        });
        assert!(observation.admit(0, 3));
        assert!(!observation.admit(0, 1));
        assert_eq!(
            observation.events(),
            Err(ConsequentObservationRefusal::Limit)
        );
    }

    #[trace("FR-107-AC-23")]
    #[test]
    fn observation_arithmetic_overflow_refuses_without_allocating_or_panicking() {
        let mut observation = ConsequentObservation::new(ConsequentObservationLimits {
            retained_bytes: u64::MAX,
            work_units: u64::MAX,
        });
        assert!(observation.admit(1, u64::MAX));
        assert!(!observation.admit(0, 1));
        assert_eq!(
            observation.events(),
            Err(ConsequentObservationRefusal::Limit)
        );
        let mut observation = ConsequentObservation::new(ConsequentObservationLimits {
            retained_bytes: u64::MAX,
            work_units: u64::MAX,
        });
        observation.bytes = u64::MAX;
        assert!(!observation.admit(1, 0));
        assert_eq!(
            observation.events(),
            Err(ConsequentObservationRefusal::Limit)
        );
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-107: explicitly bounded native consequent observation, independent of
//! semantic accounting and the claim-level separating-witness trail.

use std::mem::size_of;
use std::sync::Arc;

use filament_semantic_value::provenance::OccurrenceKey;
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
    fn occurrence_bytes(site: &OccurrenceKey) -> usize {
        site.origin().role().as_str().len()
    }

    #[implements("FR-107-AC-21", "FR-107-AC-22", "FR-107-AC-23")]
    pub(crate) fn enter(
        &mut self,
        site: OccurrenceKey,
        kind: ConsequentContextKind,
    ) -> Option<usize> {
        let previous = self.current;
        let body_bytes = match &kind {
            ConsequentContextKind::Call { body } => Self::occurrence_bytes(body),
            ConsequentContextKind::Element { .. } => 0,
        };
        let bytes = size_of::<ConsequentContext>()
            .checked_add(Self::occurrence_bytes(&site))
            .and_then(|n| n.checked_add(body_bytes));
        if !bytes.is_some_and(|bytes| self.admit(bytes, 1))
            || self.contexts.try_reserve_exact(1).is_err()
        {
            self.fail(ConsequentObservationRefusal::Limit);
            return previous;
        }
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
        implication: OccurrenceKey,
        consequent: OccurrenceKey,
        state: Option<ConsequentState>,
    ) {
        let bytes = size_of::<ObservedConsequent>()
            .checked_add(Self::occurrence_bytes(&implication))
            .and_then(|n| n.checked_add(Self::occurrence_bytes(&consequent)))
            .and_then(|n| {
                n.checked_add(if state.is_none() {
                    size_of::<usize>()
                } else {
                    0
                })
            });
        if !bytes.is_some_and(|bytes| self.admit(bytes, 1))
            || self.events.try_reserve_exact(1).is_err()
            || (state.is_none() && self.open.try_reserve_exact(1).is_err())
        {
            self.fail(ConsequentObservationRefusal::Limit);
            return;
        }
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

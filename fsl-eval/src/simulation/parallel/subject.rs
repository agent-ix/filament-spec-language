// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked, closed inputs to the FR-101 parallel explorer.

use std::ops::RangeInclusive;

use filament_semantic_value::catalog::CatalogCode;
use ix_trace_rs::implements;

use super::stage::slot_bytes;

/// Finite scalar exploration data. No caller code or evaluator owner is stored.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParallelDescription {
    /// The state domain is the inclusive interval from zero to this value.
    pub last_state: u32,
    /// Initial states in declaration order.
    pub initial: Vec<u32>,
    /// Guarded rules in evaluation order.
    pub rules: Vec<ParallelRule>,
}

/// One checked guard and its action.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ParallelRule {
    /// Unique transition identity within the subject.
    pub id: u32,
    /// The source states that enable the rule.
    pub from: RangeInclusive<u32>,
    /// The enabled rule's successor or semantic stop.
    pub action: ParallelAction,
}

/// One checked action.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParallelAction {
    /// Emit a fixed destination.
    Assign {
        /// Destination state.
        state: u32,
        /// Optional finding on the expanded source.
        finding: Option<u32>,
    },
    /// Compute a destination by adding a signed offset to the source.
    Add {
        /// The checked offset.
        delta: i32,
        /// Optional finding on the expanded source.
        finding: Option<u32>,
    },
    /// Stop the expansion with a semantic refusal.
    Stop(ParallelDeclaredStop),
}

/// The source-free reasons a checked rule can declare.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ParallelDeclaredStop {
    /// The declared scope is incomplete.
    IncompletePopulation,
    /// A required observation artifact is missing.
    UnavailableObservation,
}

impl ParallelDeclaredStop {
    pub(super) const fn cause(self) -> CatalogCode {
        match self {
            Self::IncompletePopulation => {
                CatalogCode::new("incomplete_population", "incomplete-scope")
            }
            Self::UnavailableObservation => {
                CatalogCode::new("unavailable_observation", "missing-required-artifact")
            }
        }
    }
}

/// Why closed data cannot be admitted as a parallel subject.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ParallelSubjectRefusal {
    /// An initial state is outside the declared state domain.
    #[error("initial state {index} is outside the parallel subject domain")]
    InitialOutsideDomain {
        /// Zero-based index in the initial state list.
        index: usize,
    },
    /// A transition identity is repeated.
    #[error("parallel rule {rule} repeats a transition identity")]
    DuplicateRule {
        /// The repeated rule identity.
        rule: u32,
    },
    /// A guard is empty or outside the state domain.
    #[error("parallel rule {rule} has an empty or out-of-domain guard")]
    InvalidRange {
        /// The invalid rule identity.
        rule: u32,
    },
    /// A rule could emit an out-of-domain destination.
    #[error("parallel rule {rule} can emit an out-of-domain destination")]
    SuccessorOutsideDomain {
        /// The invalid rule identity.
        rule: u32,
    },
    /// The maximum number or size of staged records cannot be represented.
    #[error("parallel expansion size is not representable")]
    ExpansionSizeOverflow,
}

/// A finite subject admitted for isolated parallel expansion.
///
/// Parallel inputs remain closed scalar descriptions; caller-owned evaluator
/// state cannot enter a worker rule or replace the checked subject.
///
/// ```compile_fail,E0308
/// use filament_exact::{StorageBudget, StorageClass};
/// use fsl_eval::simulation::CheckedParallelSubject;
/// let owner = StorageBudget::new(StorageClass::Builder, 16);
/// let callback = move || owner.live();
/// let _ = CheckedParallelSubject::admit(callback);
/// ```
///
/// ```compile_fail,E0308
/// use filament_exact::{StorageBudget, StorageClass};
/// use fsl_eval::simulation::CheckedParallelSubject;
/// let owner = StorageBudget::new(StorageClass::Builder, 16);
/// let _ = CheckedParallelSubject::admit(owner);
/// ```
///
/// ```compile_fail,E0308
/// use filament_exact::{StorageBudget, StorageClass};
/// use fsl_eval::simulation::{ParallelAction, ParallelDescription, ParallelRule};
/// let owner = StorageBudget::new(StorageClass::Builder, 16);
/// let _ = ParallelDescription {
///     last_state: 1,
///     initial: vec![0],
///     rules: vec![ParallelRule {
///         id: 0, from: 0..=0,
///         action: ParallelAction::Assign {
///             state: 1, finding: Some(owner),
///         },
///     }],
/// };
/// ```
///
/// ```compile_fail,E0308
/// use fsl_eval::simulation::{CheckedParallelSubject, TransitionSystem};
/// fn parallel_subject<S: TransitionSystem + Sync>(system: &S) -> &CheckedParallelSubject {
///     system
/// }
/// ```
#[derive(Clone, Debug)]
pub struct CheckedParallelSubject {
    pub(super) initial: Vec<u32>,
    pub(super) rules: Vec<ParallelRule>,
    pub(super) slot_bytes: usize,
}

impl CheckedParallelSubject {
    /// Validate the description and compute a staging envelope for any state.
    ///
    /// # Errors
    /// The first invalid initial or rule, or an unrepresentable staging size.
    #[implements("FR-101-AC-24", "FR-101-AC-25")]
    pub fn admit(data: ParallelDescription) -> Result<Self, ParallelSubjectRefusal> {
        use ParallelSubjectRefusal::*;

        for (index, state) in data.initial.iter().copied().enumerate() {
            if state > data.last_state {
                return Err(InitialOutsideDomain { index });
            }
        }
        let mut ids = std::collections::BTreeSet::new();
        for rule in &data.rules {
            let id = rule.id;
            if !ids.insert(id) {
                return Err(DuplicateRule { rule: id });
            }
            if rule.from.is_empty() || *rule.from.end() > data.last_state {
                return Err(InvalidRange { rule: id });
            }
            if [*rule.from.start(), *rule.from.end()]
                .into_iter()
                .filter_map(|source| rule.action.target(source))
                .any(|target| !(0..=i64::from(data.last_state)).contains(&target))
            {
                return Err(SuccessorOutsideDomain { rule: id });
            }
        }
        let slot_bytes = slot_bytes(data.rules.len()).ok_or(ExpansionSizeOverflow)?;
        Ok(Self {
            initial: data.initial,
            rules: data.rules,
            slot_bytes,
        })
    }

    /// Minimum caller workspace bytes needed to start an expansion.
    #[must_use]
    pub const fn workspace_bytes_per_slot(&self) -> usize {
        self.slot_bytes
    }
}

impl ParallelAction {
    pub(super) fn target(self, state: u32) -> Option<i64> {
        match self {
            Self::Assign { state, .. } => Some(i64::from(state)),
            Self::Add { delta, .. } => Some(i64::from(state) + i64::from(delta)),
            Self::Stop(_) => None,
        }
    }
}

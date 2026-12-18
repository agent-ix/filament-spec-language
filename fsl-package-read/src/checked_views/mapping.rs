// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-527: native-to-TL mapping support classification over the checked
//! temporal clause.
//!
//! The disposition is a total function of the clause's selected profile, the
//! operator kinds in the view's flat `formula()` list and the
//! surrounding-execution closure. The classifier reads nothing else: no
//! backend capability report, no TL version, no formula bytes and no earlier
//! result. `formula()` lists the `filament.op.temporal.*` applications of the
//! clause, so every listed operator is reachable from the clause root and the
//! connectives `not`, `and`, `or` and `implies` carry no direction.

use filament_checked::model::temporal::TemporalProfile;
use filament_contract_model::{
    AdmissionBinding, CheckedArtifactRef, CheckedNodeId, CheckedOperationInterval,
    CheckedPackage as IrCheckedPackage, CheckedSelection,
};

use super::subject::{ActivationArgument, OperatorDirection, TemporalSubjectView};

/// The surrounding-execution closure a mapping request names. It selects the
/// TL row of FR-045's future rows; decision-scope closure is a separate axis
/// this function does not take.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Closure {
    /// The surrounding execution is complete: a closed trace. The legacy
    /// `temporal::Closure` spells this `Closed`; the Contract IR repoint maps it.
    Complete,
    /// The surrounding execution is an open prefix.
    Open,
}

/// Whether the checked clause reaches an operator in one temporal direction.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DirectionPresence {
    /// At least one reachable operator has this direction.
    Present,
    /// No reachable operator has this direction.
    Absent,
}

/// Whether a reachable temporal operator has a closed upper interval bound.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum IntervalExtent {
    /// Every reachable temporal operator has a closed interval `[a, b]`.
    Closed,
    /// At least one reachable temporal operator is interval-less or unbounded.
    Unclosed,
}

/// A TL target named by the reviewed support table.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Target {
    /// `mltl.closed-trace/v1`.
    ClosedTrace,
    /// `mltl.online-prefix/v1`.
    OnlinePrefix,
    /// `mltl.origin-complete-history/v1`: every bounded past operator alone,
    /// under either false-extension profile, whatever the surrounding closure.
    OriginCompleteHistory,
    /// `mltl.infinite-trace/v1`: closed-interval past operators alone, under
    /// the infinite-trace profile, over a lasso trace (FR-045).
    InfiniteTrace,
}

impl Target {
    /// The exact TL profile identity the table names.
    pub const fn identity(self) -> &'static str {
        match self {
            Self::ClosedTrace => "mltl.closed-trace/v1",
            Self::OnlinePrefix => "mltl.online-prefix/v1",
            Self::OriginCompleteHistory => "mltl.origin-complete-history/v1",
            Self::InfiniteTrace => "mltl.infinite-trace/v1",
        }
    }
}

/// A semantic dimension the current TL targets cannot express.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Unmatched {
    /// The timestamped-event finite window; index-based TL profiles extend
    /// atoms false beyond closure.
    FiniteWindow,
    /// A bounded past and a bounded future operator both reachable; no TL
    /// profile evaluates both directions in one formula.
    MixedDirection,
    /// The infinite-trace profile has no finite-trace TL target.
    InfiniteTrace,
    /// Exact rational-time semantics (`filament.temporal.timed/v1`) have no
    /// target in the selected TL table.
    TimedProfile,
}

/// Premises a supported mapping would still have to discharge. Naming them is
/// not discharging them.
pub const OUTSTANDING_PREMISES: &[&str] = &[
    "total Boolean predicate projection",
    "source and clause identity",
    "model, type and predicate bindings",
    "evaluation anchor and immutable capture environment",
    "clock and observation binding",
    "interval",
    "closure and history premises",
    "result dimensions the selected TL wire does not encode",
];

/// The disposition of one mapping request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Support {
    /// The reviewed table names a TL target for this request.
    Supported {
        /// The TL target this request maps to.
        target: Target,
        /// The condition FR-045's fixed-sample future row attaches, and no
        /// other row.
        total_sample_valuation: bool,
        /// Premises a supported mapping would still have to discharge.
        premises: &'static [&'static str],
    },
    /// No current TL target can express this request.
    Unsupported {
        /// Every unmatched dimension, not one summary cause.
        dimensions: Vec<Unmatched>,
    },
}

/// What a classification retains from the native clause. Nothing is
/// substituted or reduced: these are the view's own values.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Retained {
    /// The clause node.
    pub declaration: CheckedNodeId,
    /// The lock row of the selected temporal profile.
    pub profile: CheckedSelection,
    /// The clause's activation.
    pub activation: ActivationArgument,
    /// The unique temporal-clause name, when this declaration has one
    /// uniquely named occurrence. Shared declarations retain no single name.
    pub name: Option<Box<str>>,
}

/// The definition selection the package authenticates for one clause.
///
/// It retains the owner's admitted-package binding and names the package,
/// the clause and the lock's `profile_selections` row
/// the clause's `temporal_profile` law selects. It carries no clock
/// parameters: classification takes no trace, so it authenticates no
/// parameter map. Only the classifier constructs one; its fields are private:
///
/// ```compile_fail,E0451
/// use fsl_package_read::checked_views::AuthenticatedSelection;
/// fn forge(
///     package: &filament_contract_model::CheckedPackage,
///     clause: filament_contract_model::CheckedNodeId,
/// ) -> AuthenticatedSelection {
///     AuthenticatedSelection {
///         package: "forged".into(),
///         admission: package.admission_binding(),
///         clause,
///         definition: filament_contract_model::CheckedArtifactRef {
///             authority: "a".into(),
///             identity: "i".into(),
///         },
///     }
/// }
/// ```
///
/// It has no constructor function either:
///
/// ```compile_fail,E0599
/// use fsl_package_read::checked_views::AuthenticatedSelection;
/// fn forge(clause: filament_contract_model::CheckedNodeId) -> AuthenticatedSelection {
///     AuthenticatedSelection::new("forged", clause)
/// }
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AuthenticatedSelection {
    package: Box<str>,
    admission: AdmissionBinding,
    clause: CheckedNodeId,
    definition: CheckedArtifactRef,
}

impl AuthenticatedSelection {
    /// The identity (name) of the package the selection was read from.
    pub fn package(&self) -> &str {
        &self.package
    }

    /// The opaque binding issued by the selected package's original admission.
    pub fn admission_binding(&self) -> &AdmissionBinding {
        &self.admission
    }

    /// Whether `package` retains the owner admission selected by this value.
    /// A clone retains that admission; an independent read of equal bytes does not.
    pub fn belongs_to(&self, package: &IrCheckedPackage) -> bool {
        package.retains(&self.admission)
    }

    /// The clause node the selection is for.
    pub fn clause(&self) -> &CheckedNodeId {
        &self.clause
    }

    /// The registered temporal definition identity the row selects.
    pub fn definition_identity(&self) -> &str {
        &self.definition.identity
    }

    /// The definition artifact the row selects: authority and identity.
    pub fn definition_artifact(&self) -> &CheckedArtifactRef {
        &self.definition
    }
}

/// One classification: its disposition, the native subject it retains and the
/// selection the package authenticates for the clause.
///
/// `support` and `retained` are plain data. `selection` is sealed, so a
/// consumer first checks the owner's admission binding with [`Self::belongs_to`]
/// and re-classifies from that package before trusting the complete disposition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Classification {
    /// The disposition read from the reviewed support table.
    pub support: Support,
    /// The retained native subject, profile and activation.
    pub retained: Retained,
    selection: AuthenticatedSelection,
}

impl Classification {
    /// The selection the package authenticates for the clause, retained on
    /// every result, supported or not.
    pub fn selection(&self) -> &AuthenticatedSelection {
        &self.selection
    }

    /// Whether `package` retains the owner admission of this classification.
    pub fn belongs_to(&self, package: &IrCheckedPackage) -> bool {
        self.selection.belongs_to(package)
    }
}

/// Why a clause was not classified.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum MappingRefusal {
    /// The view's `profile_selections` row names a definition identity that
    /// is none of the five temporal profiles the `TemporalTrace` family
    /// admits. A package with no row at all is refused by the reader, so it
    /// never reaches here.
    #[error("the lock selects no temporal profile for the clause")]
    NoProfileSelection,
}

/// Classify the clause `subject` against FR-045's support table.
///
/// Unmatched dimensions accumulate: a mixed-direction request under the
/// finite-window profile names both. A past-only request under a
/// false-extension profile maps to the origin-complete-history target
/// whatever the closure; whether the history is complete is a bridge premise.
///
/// Refuses [`MappingRefusal::NoProfileSelection`] when the clause's profile row
/// names none of the five admitted temporal profiles.
///
/// Only the surrounding-execution closure is taken; a decision-scope closure
/// is a different type and does not compile here:
///
/// ```compile_fail,E0308
/// use fsl_package_read::checked_views::{mapping_support, TemporalSubjectView};
/// enum DecisionScope {
///     Complete,
///     Open,
/// }
/// fn call(view: &TemporalSubjectView<'_>) {
///     let _ = mapping_support(view, DecisionScope::Open);
/// }
/// ```
pub fn mapping_support(
    subject: &TemporalSubjectView<'_>,
    surrounding: Closure,
) -> Result<Classification, MappingRefusal> {
    let profile = fsl_semantics::check::temporal_profile_from_identity(
        &subject.profile().definition.identity,
    )
    .ok_or(MappingRefusal::NoProfileSelection)?;
    let (mut future, mut past) = (DirectionPresence::Absent, DirectionPresence::Absent);
    let mut extent = IntervalExtent::Closed;
    for used in subject.formula_graph() {
        match used.direction() {
            Some(OperatorDirection::Future) => future = DirectionPresence::Present,
            Some(OperatorDirection::Past) => past = DirectionPresence::Present,
            None => continue,
        }
        if !matches!(
            used.interval,
            Some(CheckedOperationInterval::Integer { upper: Some(_), .. })
        ) {
            extent = IntervalExtent::Unclosed;
        }
    }
    Ok(Classification {
        support: support_of(profile, future, past, extent, surrounding),
        retained: Retained {
            declaration: subject.declaration().clone(),
            profile: subject.profile().clone(),
            activation: subject.activation().clone(),
            name: subject.name().map(Into::into),
        },
        selection: AuthenticatedSelection {
            package: subject.package().name().into(),
            admission: subject.admission_binding(),
            clause: subject.declaration().clone(),
            definition: subject.profile().definition.clone(),
        },
    })
}

/// FR-045's table, in row order: the disposition of a clause under
/// `profile` whose reachable operators have the named future and past
/// presence, under the surrounding-execution closure `surrounding`.
/// `extent` is whether some reachable temporal operator lacks a closed
/// interval `[a, b]` (interval-less or `[a, *]`); only the infinite-trace
/// bounded-past row reads it. [`mapping_support`] reads the operator directions
/// and intervals from the checked view; a caller holding the checked clause
/// reads them from its formula.
pub fn support_of(
    profile: TemporalProfile,
    future: DirectionPresence,
    past: DirectionPresence,
    extent: IntervalExtent,
    surrounding: Closure,
) -> Support {
    let mut dimensions = Vec::new();
    match profile {
        TemporalProfile::InfiniteTrace
            if past == DirectionPresence::Present
                && future == DirectionPresence::Absent
                && extent == IntervalExtent::Closed =>
        {
            return Support::Supported {
                target: Target::InfiniteTrace,
                total_sample_valuation: false,
                premises: OUTSTANDING_PREMISES,
            };
        }
        TemporalProfile::InfiniteTrace => dimensions.push(Unmatched::InfiniteTrace),
        TemporalProfile::TimestampedEventFiniteWindow => dimensions.push(Unmatched::FiniteWindow),
        TemporalProfile::Timed => dimensions.push(Unmatched::TimedProfile),
        TemporalProfile::EventPositionFalseExtension
        | TemporalProfile::FixedSampleFalseExtension => {}
    }
    if past == DirectionPresence::Present && future == DirectionPresence::Present {
        dimensions.push(Unmatched::MixedDirection);
    }
    if !dimensions.is_empty() {
        return Support::Unsupported { dimensions };
    }
    if past == DirectionPresence::Present {
        return Support::Supported {
            target: Target::OriginCompleteHistory,
            total_sample_valuation: false,
            premises: OUTSTANDING_PREMISES,
        };
    }
    Support::Supported {
        target: match surrounding {
            Closure::Complete => Target::ClosedTrace,
            Closure::Open => Target::OnlinePrefix,
        },
        total_sample_valuation: profile == TemporalProfile::FixedSampleFalseExtension
            && future == DirectionPresence::Present,
        premises: OUTSTANDING_PREMISES,
    }
}

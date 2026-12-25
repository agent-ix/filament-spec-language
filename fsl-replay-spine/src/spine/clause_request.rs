// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-109 Inputs: one clause-run request, its source and its selection, as
//! the request reader builds them and the clause runner reads them.

use filament_exact::{Bounds, Cancel, Stop, StorageBudget, ValueLimits};
use fsl_foundation::SourceIdentity;
use fsl_semantics::model::observation::{ClauseSelection, DocumentRef, ObservationLimits};

use super::trace_input::{OverObject, TraceInput};
use super::TimedObservation;
use super::{DependencyInput, OperationName, RequestClocks, SpineLimits};
use fsl_eval::temporal::ProgressLedger;

/// FR-109's `Function` selection argument value: FR-100's canonical
/// integer, or an object reference resolved in the selection's current
/// snapshot.
#[derive(Clone, Debug)]
pub enum ClauseArgumentValue {
    /// A canonical integer (FR-100's rule): the integer itself, or `0`/`1`
    /// for a `Boolean` parameter.
    Integer(i64),
    /// `{"reference": {population, key}}`.
    Reference {
        /// The population identity.
        population: fsl_semantics::model::key::PopulationKey,
        /// The object's declared key.
        key: String,
    },
    /// Any other FR-650 run value form, read against the parameter's type.
    /// The owner copies and releases it without recursion, at any depth.
    Form(fsl_foundation::unique_json::Deep),
}

/// One `{parameter, value}` argument of a `Function` selection.
#[derive(Clone, Debug)]
pub struct ClauseArgument {
    /// The parameter's declared name.
    pub parameter: String,
    /// The argument's value.
    pub value: ClauseArgumentValue,
}

/// FR-109's selection: a state clause (FR-106's [`ClauseSelection`]), a
/// Boolean function run as a claim, (FR-115) an operation frame, or (FR-330)
/// a temporal clause over a supplied trace.
#[derive(Debug)]
pub enum ClauseRunSelection {
    /// A state clause, admitted per FR-106.
    Clause(ClauseSelection),
    /// A state clause with its selected current snapshot's caller path.
    ClauseWithPath {
        /// The selected state clause.
        selection: ClauseSelection,
        /// The caller's path for its current snapshot, when retained.
        snapshot_path: Option<String>,
    },
    /// A function, called as a claim (FR-109's own `Function` selection).
    Function {
        /// The function's name (FR-100's `function` rule; one segment,
        /// resolved by `super::call::select`).
        name: String,
        /// The call's arguments, one per parameter, in any order.
        arguments: Vec<ClauseArgument>,
        /// The current snapshot each object argument resolves against.
        snapshot: DocumentRef,
        /// The caller's path for the snapshot, when retained by its adapter.
        snapshot_path: Option<String>,
    },
    /// A public-command function claim with canonical arguments and the
    /// caller's supplied-value limits.
    CanonicalFunction {
        /// The selected predicate's name.
        name: String,
        /// Canonical values exactly as the public request supplied them.
        arguments: Vec<super::WireArgument>,
        /// The caller's current snapshot, including its genuine document bytes.
        snapshot: super::SuppliedObservation,
        /// The caller's cumulative supplied-value ceilings.
        supplied: filament_semantic_value::supplied_stop::SuppliedLimits,
    },
    /// FR-115: an operation's frame, checked over one invocation. The
    /// request carries no frame and no permission: the frame comes only from
    /// the compiled package (FSpec FR-013-AC-3).
    Frame {
        /// The operation `M::T::op`.
        operation: OperationName,
        /// The `filament.state.invocation/v1` document, with its pre and post
        /// snapshots in the provision.
        invocation: DocumentRef,
    },
    /// FR-330: a temporal clause, run over a supplied trace.
    Temporal {
        /// The temporal clause's declared name.
        name: String,
        /// The observations the clause is run over.
        trace: TraceInput,
        /// The object the clause's `over` parameter names, resolved in the
        /// observation at position 0.
        over: OverObject,
        /// FR-502: the progress ledger the caller carries from its earlier
        /// requests of this clause; `None` evaluates the trace alone.
        ledger: Option<ProgressLedger>,
    },
    /// FR-641: a temporal clause over a declared record trace subject, run over
    /// a trace of record samples. Each position of `trace` is a sample carried
    /// as [`sample_position`](super::sample_position); the clause's subject
    /// parameter is bound to the sample at each position and no `over` object
    /// exists.
    SampledTemporal {
        /// The temporal clause's declared name.
        name: String,
        /// The samples the clause is run over.
        trace: TraceInput,
        /// FR-502: the progress ledger carried from earlier requests.
        ledger: Option<ProgressLedger>,
    },
}

impl ClauseRunSelection {
    /// Copy this selection under the caller's value bounds and live storage
    /// budget. Exact clock values and model-step delays use checked copies.
    ///
    /// # Errors
    ///
    /// The kernel stop of a rational or model-step copy.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(match self {
            Self::Clause(selection) => Self::Clause(selection.clone()),
            Self::ClauseWithPath {
                selection,
                snapshot_path,
            } => Self::ClauseWithPath {
                selection: selection.clone(),
                snapshot_path: snapshot_path.clone(),
            },
            Self::Function {
                name,
                arguments,
                snapshot,
                snapshot_path,
            } => Self::Function {
                name: name.clone(),
                arguments: arguments.clone(),
                snapshot: snapshot.clone(),
                snapshot_path: snapshot_path.clone(),
            },
            Self::CanonicalFunction {
                name,
                arguments,
                snapshot,
                supplied,
            } => Self::CanonicalFunction {
                name: name.clone(),
                arguments: arguments.clone(),
                snapshot: snapshot.clone(),
                supplied: *supplied,
            },
            Self::Frame {
                operation,
                invocation,
            } => Self::Frame {
                operation: operation.clone(),
                invocation: invocation.clone(),
            },
            Self::Temporal {
                name,
                trace,
                over,
                ledger,
            } => Self::Temporal {
                name: name.clone(),
                trace: checked_trace_copy(trace, bounds, storage)?,
                over: over.clone(),
                ledger: ledger.clone(),
            },
            Self::SampledTemporal {
                name,
                trace,
                ledger,
            } => Self::SampledTemporal {
                name: name.clone(),
                trace: checked_trace_copy(trace, bounds, storage)?,
                ledger: ledger.clone(),
            },
        })
    }

    /// The name an FR-286 `monitor` item carries for this selection: the
    /// clause, function or temporal clause name, or the frame's operation
    /// as `M::T::op`.
    #[must_use]
    pub fn clause_name(&self) -> String {
        match self {
            Self::Clause(selection) | Self::ClauseWithPath { selection, .. } => {
                selection.name.clone()
            }
            Self::CanonicalFunction { name, .. }
            | Self::Function { name, .. }
            | Self::Temporal { name, .. }
            | Self::SampledTemporal { name, .. } => name.clone(),
            Self::Frame { operation, .. } => format!(
                "{}::{}::{}",
                operation.model.as_str(),
                operation.object.as_str(),
                operation.operation.as_str()
            ),
        }
    }

    /// FR-645: the member path, from `clause`, of the part of the request's
    /// trace that the trace refusal `reason` is about; `None` for a selection
    /// that holds no trace.
    pub fn request_pointer(&self, reason: &str) -> Option<String> {
        match self {
            Self::Temporal { trace, .. } | Self::SampledTemporal { trace, .. } => {
                Some(trace.request_pointer(reason))
            }
            Self::Clause(_)
            | Self::ClauseWithPath { .. }
            | Self::Function { .. }
            | Self::CanonicalFunction { .. }
            | Self::Frame { .. } => None,
        }
    }
}

fn checked_trace_copy(
    trace: &TraceInput,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<TraceInput, Stop> {
    Ok(match trace {
        TraceInput::Finite(documents) => TraceInput::Finite(documents.clone()),
        TraceInput::Progressed {
            trace,
            progress,
            lower_boundary,
            binding,
        } => TraceInput::Progressed {
            trace: trace.clone(),
            progress: *progress,
            lower_boundary: *lower_boundary,
            binding: binding.clone(),
        },
        TraceInput::Timestamped {
            observations,
            progress,
            window,
        } => TraceInput::Timestamped {
            observations: observations.clone(),
            progress: *progress,
            window: window.clone(),
        },
        TraceInput::Timed {
            prefix,
            repeat,
            period,
            through,
            binding,
        } => TraceInput::Timed {
            prefix: copy_timed_observations(prefix, bounds, storage)?,
            repeat: copy_timed_observations(repeat, bounds, storage)?,
            period: period
                .as_ref()
                .map(|value| value.checked_copy(bounds, storage))
                .transpose()?,
            through: through
                .as_ref()
                .map(|value| value.checked_copy(bounds, storage))
                .transpose()?,
            binding: binding.clone(),
        },
        TraceInput::Lasso { prefix, repeat } => TraceInput::Lasso {
            prefix: prefix.clone(),
            repeat: repeat.clone(),
        },
        TraceInput::Model {
            initial,
            universes,
            prefix,
            repeat,
            terminal_stutter,
            max_candidates,
        } => TraceInput::Model {
            initial: initial.clone(),
            universes: universes.clone(),
            prefix: prefix
                .iter()
                .map(|step| step.copy_within(bounds, storage))
                .collect::<Result<_, _>>()?,
            repeat: repeat
                .iter()
                .map(|step| step.copy_within(bounds, storage))
                .collect::<Result<_, _>>()?,
            terminal_stutter: *terminal_stutter,
            max_candidates: *max_candidates,
        },
    })
}

fn copy_timed_observations(
    observations: &[TimedObservation],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<TimedObservation>, Stop> {
    observations
        .iter()
        .map(|observation| {
            Ok(TimedObservation {
                document: observation.document.clone(),
                stamp: observation.stamp.checked_copy(bounds, storage)?,
            })
        })
        .collect()
}

/// FR-109 Inputs' unit: the program source, or an I3 extracted source.
///
/// `#[non_exhaustive]`: the `Extracted` variant exists only under the
/// `filament-extraction` feature, and Cargo unifies features across a build,
/// so a downstream match must not rely on which variants it sees.
#[derive(Debug)]
#[non_exhaustive]
pub enum ClauseRunSource {
    /// The unit's source bytes and its four FR-001 labels.
    Program {
        /// The unit's four FR-001 labels.
        identity: SourceIdentity,
        /// The source's display path; only displayed, never opened.
        path: String,
        /// The unit's source bytes.
        bytes: Vec<u8>,
    },
    /// An I3 extracted source (ADR-011 I3, `fsl-source`): the verified body
    /// `fsl_source::extract` returned. Its body, with the body's own
    /// identity and path, is the unit `compile` reads. Its declared fence language
    /// must be `ix:native`, or the run reports
    /// [`ClauseDisposition::UnknownLanguage`](crate::spine::ClauseDisposition::UnknownLanguage)
    /// at stage `compile`.
    #[cfg(feature = "filament-extraction")]
    Extracted(fsl_source::ExtractedSource),
}

/// The unit a [`ClauseRunSource`] compiles, borrowed from it.
#[doc(hidden)]
pub struct Unit<'a> {
    #[doc(hidden)]
    pub identity: &'a SourceIdentity,
    #[doc(hidden)]
    pub path: &'a str,
    #[doc(hidden)]
    pub bytes: &'a [u8],
    /// The I3 extracted clause's declared fence language; `None` for a
    /// program source, whose language is its own header's.
    #[doc(hidden)]
    pub language: Option<&'a str>,
}

/// Internal operations on [`ClauseRunSource`] used by higher replay layers.
#[doc(hidden)]
pub trait ClauseRunSourceExt: Sized {
    fn unit(&self) -> Unit<'_>;
}

impl ClauseRunSourceExt for ClauseRunSource {
    fn unit(&self) -> Unit<'_> {
        match self {
            Self::Program {
                identity,
                path,
                bytes,
            } => Unit {
                identity,
                path,
                bytes,
                language: None,
            },
            #[cfg(feature = "filament-extraction")]
            Self::Extracted(extracted) => {
                let map = extracted.map();
                let body = map.body();
                Unit {
                    identity: body.identity(),
                    path: body.path(),
                    bytes: body.text().as_bytes(),
                    language: Some(extracted.language()),
                }
            }
        }
    }
}

/// FR-109 Inputs: one clause-run request.
pub struct ClauseRunRequest {
    /// The unit: program source bytes, or an I3 extracted source.
    pub source: ClauseRunSource,
    /// The package manifest's top-level name; never derived from source.
    pub package_name: String,
    /// FR-056's package input.
    pub packages: fsl_semantics::model::intake::ModelPackageInput,
    /// FR-099's dependency input.
    pub dependencies: DependencyInput,
    /// FR-106's snapshot provision.
    pub snapshots: fsl_semantics::model::observation::DocumentProvision,
    /// FR-106's invocation provision.
    pub invocations: fsl_semantics::model::observation::DocumentProvision,
    /// The selection.
    pub selection: ClauseRunSelection,
    /// The spine's stage limits.
    pub limits: SpineLimits,
    /// FR-106's observation limits.
    pub observation_limits: ObservationLimits,
    /// The value limits every value of the run fits (FR-100).
    pub accounting: ValueLimits,
    /// The handle every stage of the request polls, shared by compilation,
    /// conversion and execution. The caller arms its deadline before the
    /// request runs; no stage runs without one.
    pub cancel: Cancel,
    /// FR-640: the clock configurations of the unit's clock-bearing
    /// declarations, by clock name; empty when the request supplied none.
    pub clocks: RequestClocks,
}

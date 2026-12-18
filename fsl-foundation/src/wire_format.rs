// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-037: one catalog for native source, input, package and command formats.

use serde::{Serialize, Serializer};

macro_rules! formats {
    ($( $(#[$doc:meta])* $variant:ident => $name:literal ),+ $(,)?) => {
        /// Exact native format selector; profiles and cost models are separate contracts.
        #[derive(Clone, Copy, Debug, Eq, PartialEq)]
        #[non_exhaustive]
        pub enum WireFormat { $( $(#[$doc])* $variant, )+ }

        impl WireFormat {
            /// All native formats named by this catalog, independent of a command's admission.
            pub const ALL: &'static [Self] = &[$(Self::$variant),+];

            /// The format whose label is exactly `label`, if any.
            pub fn from_label(label: &str) -> Option<Self> {
                Self::ALL.iter().copied().find(|format| format.as_str() == label)
            }

            /// Stable byte spelling used by producers and consumers.
            pub const fn as_str(self) -> &'static str {
                match self { $(Self::$variant => $name),+ }
            }
        }
    };
}

formats! {
    /// File-driven native execution request.
    RunRequest => "native-run/1",
    /// Source-only native compilation request.
    CompileRequest => "native-compile/1",
    /// FR-620: an analyze request over every behaviour of a subject.
    AnalyzeRequest => "native-analyze/1",
    /// FSpec FR-833: a prove request over selected claims of a subject.
    ProveRequest => "native-prove/1",
    /// FSpec FR-834: a request to generate target artifacts for selected claims.
    GenerateRequest => "native-generate/1",
    /// FR-644: a monitor request over a stream of observation records.
    MonitorRequest => "native-monitor/1",
    /// FR-862: a replay request in FSpec FR-336's replay request mapping.
    ReplayRequest => "native-replay/1",
    /// Retained frame replay request under legacy accounting.
    FrameReplayRequest => "native-frame-replay/1",
    /// Native execution request under successor accounting.
    RunRequestV2 => "native-run/2",
    /// Native compilation request bound to successor accounting.
    CompileRequestV2 => "native-compile/2",
    /// Analyze request under successor accounting.
    AnalyzeRequestV2 => "native-analyze/2",
    /// Prove request under successor accounting.
    ProveRequestV2 => "native-prove/2",
    /// Generate request bound to successor accounting.
    GenerateRequestV2 => "native-generate/2",
    /// Monitor request under successor accounting.
    MonitorRequestV2 => "native-monitor/2",
    /// Replay request under successor accounting.
    ReplayRequestV2 => "native-replay/2",
    /// Retained frame request under successor accounting.
    FrameReplayRequestV2 => "native-frame-replay/2",
    /// Closed replay report under successor accounting.
    ReplayReportV2 => "native-replay-report/2",
    /// Native clause-run result or command-error envelope.
    RunResult => "native-run-result/2",
    /// Native clause-run result or command-error envelope under successor accounting.
    RunResultV3 => "native-run-result/3",
    /// FR-752: the direct model-based test result document.
    ModelBasedTestResult => "native-model-based-test-result/1",
    /// FR-931: the temporal-lowering result document.
    TlLoweringResult => "native-tl-lowering-result/1",
    /// FR-1030: the refinement-transfer result document.
    RefinementTransferResult => "native-refinement-transfer-result/1",
    /// FSpec FR-492: the planner result an item settles to.
    PlannerResult => "filament.planner-result/v1",
    /// Source-aware rule-model authoring profile.
    RuleModel => "native-rule-model/1",
    /// Rule-model authoring profile with exact IR rational scalar roles.
    RuleModelV2 => "native-rule-model/2",
    /// FR-100: the spine `run` outcome document for a `1-draft` program's
    /// named function call.
    SpineRunResult => "spine-run-result/1",
    /// FSpec FR-301: the `filament-outcome/1` outcome document.
    Outcome => "filament-outcome/1",
    /// Item stream of a native run.
    RunItems => "native-run-items/1",
    /// A model unit accepted by `fsl run`.
    ModelUnit => "native-model-unit/1",
    /// A monitor observation trace.
    MonitorTrace => "filament.monitor-trace/1",
    /// One monitor event record.
    MonitorEvent => "filament.monitor-event/1",
    /// A monitor summary record.
    MonitorSummary => "filament.monitor-summary/1",
    /// A monitor run record.
    MonitorRun => "filament.monitor-run/1",
    /// A saved monitor session state.
    MonitorState => "filament.monitor-state/1",
    /// A protocol recording.
    ProtocolRecording => "filament.protocol-recording/1",
    /// A trace population input of a finite hyper item.
    TracePopulation => "filament.trace-population/1",
    /// A progress ledger.
    ProgressLedger => "filament.progress-ledger/1",
    /// A clause's saved state.
    ClauseState => "filament.clause-state/1",
    /// A clause's saved progress.
    ClauseProgress => "filament.clause-progress/1",
    /// A finite-window correction's evidence ledger.
    EvidenceLedger => "filament.finite-window-evidence-ledger/1",
    /// Checked-handoff selection document.
    HandoffSelection => "filament.checked-handoff.selection/1",
    /// Checked-handoff inventory document.
    HandoffInventory => "filament.checked-handoff.inventory/1",
    /// Checked-handoff mutations document.
    HandoffMutations => "filament.checked-handoff.mutations/1",
    /// Checked-handoff dependencies document.
    HandoffDependencies => "filament.checked-handoff.dependencies/1",
    /// Checked-handoff equality document.
    HandoffEquality => "filament.checked-handoff.equality/1",
    /// Checked-handoff identities document.
    HandoffIdentities => "filament.checked-handoff.identities/8",
}

/// A label that is not the one a document admits.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct UnsupportedLabel {
    /// The only format the document admits.
    pub expected: WireFormat,
}

impl core::fmt::Display for UnsupportedLabel {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(formatter, "the format `{}`", self.expected.as_str())
    }
}

impl WireFormat {
    /// The legacy request whose members a successor envelope selects.
    pub const fn legacy_request(self) -> Option<Self> {
        Some(match self {
            Self::RunRequestV2 => Self::RunRequest,
            Self::CompileRequestV2 => Self::CompileRequest,
            Self::AnalyzeRequestV2 => Self::AnalyzeRequest,
            Self::ProveRequestV2 => Self::ProveRequest,
            Self::GenerateRequestV2 => Self::GenerateRequest,
            Self::MonitorRequestV2 => Self::MonitorRequest,
            Self::ReplayRequestV2 => Self::ReplayRequest,
            _ => return None,
        })
    }

    /// The one label rule: `found` is exactly this format's label.
    ///
    /// # Errors
    ///
    /// [`UnsupportedLabel`] naming this format when `found` is any other text.
    pub fn admit(self, found: &str) -> Result<(), UnsupportedLabel> {
        if found == self.as_str() {
            Ok(())
        } else {
            Err(UnsupportedLabel { expected: self })
        }
    }
}

impl core::fmt::Display for WireFormat {
    fn fmt(&self, formatter: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        formatter.write_str(self.as_str())
    }
}

impl Serialize for WireFormat {
    fn serialize<S: Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

#[cfg(test)]
mod tests {
    use super::WireFormat;

    /// The label set is generated from the type: every variant of `ALL`
    /// has a distinct `name/version` label that parses back to itself. No
    /// criterion governs format labels (ADR-037 is the decision), so the test
    /// carries no trace tag.
    #[test]
    fn every_format_label_is_unique_versioned_and_round_trips() {
        let mut seen = alloc::collections::BTreeSet::new();
        for format in WireFormat::ALL {
            let label = format.as_str();
            let (name, version) = label.rsplit_once('/').expect("label has a version");
            let digits = version.strip_prefix('v').unwrap_or(version);
            assert!(!name.is_empty(), "{label}");
            assert!(
                !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()),
                "{label}"
            );
            assert!(seen.insert(label), "duplicate label {label}");
            assert_eq!(WireFormat::from_label(label), Some(*format));
        }
        assert_eq!(WireFormat::from_label("native-run/9"), None);
        for label in [
            "native-model-based-test-result/1",
            "native-tl-lowering-result/1",
            "native-refinement-transfer-result/1",
            "filament.planner-result/v1",
        ] {
            let format = WireFormat::from_label(label).expect("catalogued");
            assert_eq!(format.admit(label), Ok(()));
            assert_eq!(
                WireFormat::RunResult.admit(label).unwrap_err().expected,
                WireFormat::RunResult
            );
        }
    }
}

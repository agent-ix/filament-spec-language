// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-side lowering for TLA+ and Lean exports (ADR-043).
#![cfg_attr(not(test), deny(unreachable_pub))]

pub mod evidence;
mod lower;
mod map;
pub mod outcome;
pub mod tools;

/// The selected output-mapping target.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Target {
    /// TLA+ output under `filament.output.tla2/v1`.
    Tla,
    /// Lean 4 output under `filament.output.lean4/v1`.
    Lean,
}
impl Target {
    /// The mapping profile identity.
    pub const fn profile(self) -> &'static str {
        match self {
            Self::Tla => "filament.output.tla2/v1",
            Self::Lean => "filament.output.lean4/v1",
        }
    }
    /// The target family.
    pub const fn family(self) -> &'static str {
        match self {
            Self::Tla => "tla",
            Self::Lean => "lean",
        }
    }
    /// Parse the mapping profile identity.
    pub fn of_profile(profile: &str) -> Option<Self> {
        [Self::Tla, Self::Lean]
            .into_iter()
            .find(|target| target.profile() == profile)
    }
}
/// Minimum fidelity requested for an export.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Floor {
    /// Accept any mapper disposition.
    Any,
    /// Reject unrepresented or refused obligations.
    Conditional,
    /// Require every obligation to be preserved.
    Preserved,
}
/// Limits effective for one export.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EffectiveLimits {
    /// Maximum bytes in the generated output.
    pub output_bytes: u64,
    /// Maximum checked-package nodes to visit.
    pub nodes: u64,
    /// Maximum mapper work units.
    pub work_units: u64,
}
/// Caller-supplied export limits.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ExportRequestLimits {
    /// Caller override for generated output bytes.
    pub output_bytes: Option<u64>,
    /// Caller override for checked-package nodes.
    pub nodes: Option<u64>,
    /// Caller override for mapper work units.
    pub work_units: Option<u64>,
}
/// Default output-byte ceiling.
pub const DEFAULT_OUTPUT_BYTES: u64 = fsl_replay::spine::EMIT_OUTPUT_BYTES_DEFAULT;
/// Default node ceiling.
pub const DEFAULT_NODES: u64 = 100_000;
/// Default work-unit ceiling.
pub const DEFAULT_WORK_UNITS: u64 = 16_777_216;
impl ExportRequestLimits {
    /// Resolve missing request limits to the producer defaults.
    pub fn effective(self) -> EffectiveLimits {
        EffectiveLimits {
            output_bytes: self.output_bytes.unwrap_or(DEFAULT_OUTPUT_BYTES),
            nodes: self.nodes.unwrap_or(DEFAULT_NODES),
            work_units: self.work_units.unwrap_or(DEFAULT_WORK_UNITS),
        }
    }
}
/// Selection passed from request admission to the producer.
pub struct MapSelection<'a> {
    /// Output profile selected by request admission.
    pub target: Target,
    /// Obligation names selected by request admission.
    pub obligations: &'a [String],
    /// Protocol subjects selected by request admission.
    pub protocols: &'a [fsl_analyze::analyze::document::ProtocolSelection],
    /// Whether the request supplied replicated-role universes.
    pub has_universes: bool,
}
/// A producer refusal that the edge maps to its public run cause.
#[derive(Debug, thiserror::Error)]
pub enum ExportError {
    /// The mapper encountered an internal invariant failure.
    #[error("the export mapper does not lower {construct}: {reason}")]
    Mapper {
        /// The checked construct the mapper could not process.
        construct: String,
        /// Why the mapper could not process it.
        reason: String,
    },
    /// The mapper rejected a request selection.
    #[error("invalid export request member {path}: {cause}: {reason}")]
    Request {
        /// JSON pointer of the refused request member.
        path: String,
        /// Stable request refusal cause.
        cause: &'static str,
        /// Explanation of the invalid selection.
        reason: String,
    },
}
/// Result type returned by producer mapping functions.
pub type Result<T> = std::result::Result<T, ExportError>;
/// FSpec FR-298 disposition of one obligation record.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Disposition {
    /// The obligation is represented without additional conditions.
    Preserved,
    /// The obligation is represented under stated conditions.
    Conditional,
    /// The selected target cannot state the obligation.
    Unrepresented,
    /// The mapper refused the obligation.
    Refused,
}
impl Disposition {
    /// Stable wire spelling.
    pub const fn name(self) -> &'static str {
        match self {
            Self::Preserved => "preserved",
            Self::Conditional => "conditional",
            Self::Unrepresented => "unrepresented",
            Self::Refused => "refused",
        }
    }
}
/// One mapped obligation record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Record {
    /// Authored obligation name.
    pub obligation: String,
    /// Mapper result for this obligation.
    pub disposition: Disposition,
    /// Conditions attached to the mapped obligation.
    pub conditions: Vec<serde_json::Value>,
    /// Causes attached to the mapped obligation.
    pub causes: Vec<serde_json::Value>,
    /// Half-open byte ranges in the generated text that represent it.
    pub regions: Vec<(usize, usize)>,
}
impl Record {
    /// Whether this record fails the requested fidelity floor.
    pub fn fails(&self, floor: Floor) -> bool {
        match floor {
            Floor::Any => false,
            Floor::Conditional => matches!(
                self.disposition,
                Disposition::Unrepresented | Disposition::Refused
            ),
            Floor::Preserved => self.disposition != Disposition::Preserved,
        }
    }
    /// Encode the stable wire record.
    pub fn value(&self) -> serde_json::Value {
        serde_json::json!({ "obligation": self.obligation, "disposition": self.disposition.name(), "conditions": self.conditions, "causes": self.causes, "regions": self.regions.iter().map(|(start,end)| serde_json::json!([start,end])).collect::<Vec<_>>() })
    }
}
/// What the producer made of the request.
pub enum Mapped {
    /// Assembled target text and its records.
    Assembled {
        /// Complete target source text.
        text: String,
        /// Stable mapping from source names to target names.
        name_map: Vec<serde_json::Value>,
        /// One disposition record per selected obligation.
        records: Vec<Record>,
        /// First supported construct that this build cannot lower.
        unlowered: Option<Unlowered>,
        /// Mapper work charged for this result.
        work: u64,
        /// Output regions charged for this result.
        regions_written: u64,
    },
    /// A denied producer charge.
    Incomplete {
        /// The setting whose limit stopped mapping.
        setting: &'static str,
        /// The effective limit for that setting.
        bound: u64,
    },
}
/// An obligation construct this build does not lower.
pub struct Unlowered {
    /// Obligation whose construct was not lowered.
    pub obligation: String,
    /// Name of the construct.
    pub construct: String,
    /// Specific construct detail when available.
    pub detail: String,
    /// Checked node identity for the construct.
    pub node: String,
    /// Source locus associated with the construct.
    pub locus: serde_json::Value,
    /// Whether this represents an internal mapper fault.
    pub fault: bool,
}
pub use map::{mangle, map_package, module_name, package_clauses, ClauseFact, PopulationBound};

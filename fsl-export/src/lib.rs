// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-side lowering for TLA+ and Lean exports (ADR-043).
#![cfg_attr(not(test), deny(unreachable_pub))]

pub mod evidence;
mod layout;
mod lower;
mod map;
pub mod outcome;
mod source;
pub mod tools;

pub use source::{map_compiled_package, produce_compiled_source_export};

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
    pub(crate) output_bytes: u64,
    /// Maximum checked-package nodes to visit.
    pub(crate) nodes: u64,
    /// Combined classification and target definition allowance.
    pub(crate) steps: u64,
}
/// One export request admitted strictly by the command edge.
#[derive(Debug)]
pub struct ExportRequest {
    /// Selected output mapping profile.
    pub target: Target,
    /// Authored obligations selected for mapping.
    pub obligations: Vec<String>,
    /// Minimum mapping fidelity requested.
    pub floor: Floor,
    /// The requested observer (FSpec FR-817); this build runs none.
    pub observer: Option<String>,
    /// Initial snapshot path, when supplied.
    pub initial: Option<String>,
    /// Request-level mapping limits.
    pub limits: ExportRequestLimits,
    /// Output path from the request, when supplied.
    pub output: Option<String>,
    /// The protocol subjects named for clauses whose activation requires them.
    pub protocols: Vec<fsl_analyze::analyze::document::ProtocolSelection>,
    /// The replicated-role universes supplied by the caller.
    pub universes: Vec<fsl_analyze::analyze::document::DocumentSelection>,
}
/// Caller-supplied export limits.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ExportRequestLimits {
    /// Caller override for generated output bytes.
    pub output_bytes: Option<u64>,
    /// Caller override for checked-package nodes.
    pub nodes: Option<u64>,
    /// Caller override for classification and emitted definition steps.
    pub steps: Option<u64>,
}
/// Default output-byte ceiling.
pub(crate) const DEFAULT_OUTPUT_BYTES: u64 = fsl_replay::spine::EMIT_OUTPUT_BYTES_DEFAULT;
/// Default node ceiling.
pub(crate) const DEFAULT_NODES: u64 = 100_000;
/// Default classification and definition step ceiling.
pub(crate) const DEFAULT_STEPS: u64 = fsl_foundation::Setting::ExportSteps
    .default_bound()
    .expect("export has a published step ceiling");
impl ExportRequestLimits {
    /// Resolve missing request limits to the producer defaults.
    pub fn effective(self) -> EffectiveLimits {
        EffectiveLimits {
            output_bytes: self.output_bytes.unwrap_or(DEFAULT_OUTPUT_BYTES),
            nodes: self.nodes.unwrap_or(DEFAULT_NODES),
            steps: self.steps.unwrap_or(DEFAULT_STEPS),
        }
    }
}
/// Selection passed from request admission to the producer.
pub struct MapSelection<'a> {
    /// Output profile selected by request admission.
    target: Target,
    floor: Floor,
    /// Obligation names selected by request admission.
    obligations: &'a [String],
    /// Protocol subjects selected by request admission.
    protocols: &'a [fsl_analyze::analyze::document::ProtocolSelection],
    /// Whether the request supplied replicated-role universes.
    has_universes: bool,
}

impl<'a> MapSelection<'a> {
    /// Build the producer selection after the command has admitted its request.
    pub fn new(
        target: Target,
        obligations: &'a [String],
        protocols: &'a [fsl_analyze::analyze::document::ProtocolSelection],
        has_universes: bool,
    ) -> Self {
        Self {
            target,
            floor: Floor::Any,
            obligations,
            protocols,
            has_universes,
        }
    }

    /// Set the fidelity floor that must admit the records before writing.
    pub fn with_floor(mut self, floor: Floor) -> Self {
        self.floor = floor;
        self
    }
}
/// A producer refusal that the edge maps to its public run cause.
#[derive(Debug, thiserror::Error)]
pub enum ExportError {
    /// The bounded route stopped while mapping the export.
    #[error("the export route stopped: {0:?}")]
    Stopped(filament_exact::Stop),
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
impl From<filament_exact::Stop> for ExportError {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Stopped(stop)
    }
}
/// Result type returned by producer mapping functions.
pub type Result<T> = std::result::Result<T, ExportError>;
/// FSpec FR-298 disposition of one obligation record.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Disposition {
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
    pub(crate) const fn name(self) -> &'static str {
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
    obligation: String,
    /// Mapper result for this obligation.
    disposition: Disposition,
    /// Conditions attached to the mapped obligation.
    conditions: Vec<serde_json::Value>,
    /// Causes attached to the mapped obligation.
    causes: Vec<serde_json::Value>,
    /// Half-open byte ranges in the generated text that represent it.
    regions: Vec<(usize, usize)>,
}
impl Record {
    /// Whether the mapper preserved this obligation or stated a conditional representation.
    pub fn supports_any_target(&self) -> bool {
        matches!(
            self.disposition,
            Disposition::Preserved | Disposition::Conditional
        )
    }
    /// The authored obligation name.
    pub fn obligation(&self) -> &str {
        &self.obligation
    }
    /// Stable spelling of this record's disposition for an edge diagnostic.
    pub fn disposition_name(&self) -> &'static str {
        self.disposition.name()
    }
    /// Whether this record fails the requested fidelity floor.
    pub(crate) fn fails(&self, floor: Floor) -> bool {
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
    pub(crate) fn value(&self) -> serde_json::Value {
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
        /// Distinct package nodes projected for this result.
        projected_nodes: u64,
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
    obligation: String,
    /// Name of the construct.
    construct: String,
    /// Specific construct detail when available.
    detail: String,
    /// Checked node identity for the construct.
    node: String,
    /// Source locus associated with the construct.
    locus: serde_json::Value,
    /// Whether this represents an internal mapper fault.
    fault: bool,
}

impl Unlowered {
    /// Build the first unsupported construct result returned by the mapper.
    pub fn new(
        obligation: String,
        construct: String,
        detail: String,
        node: String,
        locus: serde_json::Value,
        fault: bool,
    ) -> Self {
        Self {
            obligation,
            construct,
            detail,
            node,
            locus,
            fault,
        }
    }
}
pub(crate) use fsl_foundation::identifier_mangling::{mangle, module_name};
pub use map::{map_package, package_clauses, ClauseFact, PopulationBound};

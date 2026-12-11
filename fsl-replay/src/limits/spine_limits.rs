// SPDX-License-Identifier: AGPL-3.0-or-later
//! The compile stage ceilings a request carries (FR-255): data the envelopes
//! and the spine both name, so it lives below the spine.

use filament_exact::ScalarLimits;
use filament_semantic_value::checking::CheckingLimits;
use fsl_foundation::Setting;
use fsl_semantics::check::AssemblyLimits;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::implements;

/// The stage limits one spine compile runs under: S1's, I1's, S3's and the
/// import read's own limits types, each defaulting to that stage's published default. S2
/// and the v2 emitter take none: S1's limits bound what S2 builds. The import
/// read's native-join storage ceiling uses the FR-255
/// `i2.native_join_storage` default at the compile entry.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct SpineLimits {
    /// S1: the lexer and parser ceilings.
    pub source: fsl_cst::SyntaxLimits,
    /// I1: domain package normalization ceilings.
    pub model: ModelNormalizationLimits,
    /// S3: the checker's ceilings.
    pub checking: CheckingLimits,
    /// The S4 source resolution's ceilings (FR-099).
    pub dependencies: DependencyLimits,
    /// The assembler's ceilings: decimal scale and the type-environment
    /// ceilings records, tuples and object types are admitted under (FR-082).
    pub assembly: AssemblyLimits,
    /// The I2 reader's ceilings for each library's emitted package the
    /// compile imports (`i2.*`).
    pub imports: fsl_package_base::V2ReadLimits,
    /// The progress ledger's ceilings (FR-502).
    pub progress: ProgressLimits,
    /// E4's ceiling on the canonical bytes of each emitted package
    /// (`emit.output_bytes`, FR-264 Behavior 5): the library compiles of the
    /// closure and the unit itself.
    pub package: PackageEmissionLimits,
    /// The export limits a caller supplied (`export.*`, FR-1015): each is
    /// `None` until given, so a request that also names one is refused.
    pub export: ExportLimits,
    /// The `export_evidence.*` limits of a target-tool run (FR-1022).
    pub evidence: EvidenceLimits,
}

/// `i2.native_join_storage` default, in logical ownership units (FR-255,
/// FR-358). The outer compile entry supplies this finite ceiling; lower layers
/// do not derive or default it.
pub const I2_NATIVE_JOIN_STORAGE_DEFAULT: u64 = 16_777_216;

/// `emit.output_bytes` default, in canonical bytes (FR-255, FR-264). The outer
/// compile entry supplies this finite ceiling; the emit entries below it do
/// not derive or default it.
pub const EMIT_OUTPUT_BYTES_DEFAULT: u64 = 16_777_216;

impl Default for SpineLimits {
    fn default() -> Self {
        Self {
            source: fsl_cst::SyntaxLimits::default(),
            model: ModelNormalizationLimits::default(),
            checking: CheckingLimits::default(),
            dependencies: DependencyLimits::default(),
            assembly: AssemblyLimits::default(),
            imports: fsl_package_base::V2ReadLimits::bounded(I2_NATIVE_JOIN_STORAGE_DEFAULT),
            progress: ProgressLimits::default(),
            package: PackageEmissionLimits::default(),
            export: ExportLimits::default(),
            evidence: EvidenceLimits::default(),
        }
    }
}

/// FR-255: every compile stage's settings, each owned by one part.
impl fsl_foundation::SettingLimits for SpineLimits {
    fn bounds(&self) -> Vec<(fsl_foundation::Setting, u64)> {
        let mut bounds = self.source.bounds();
        bounds.extend(self.model.bounds());
        bounds.extend(fsl_semantics::check::checking_bounds(&self.checking));
        bounds.extend(self.dependencies.bounds());
        bounds.extend(self.assembly.bounds());
        bounds.extend(self.imports.bounds());
        bounds.extend(self.progress.bounds());
        bounds.extend(self.package.bounds());
        bounds.extend(self.export.bounds());
        bounds.extend(self.evidence.bounds());
        bounds
    }

    fn set_bound(&mut self, setting: fsl_foundation::Setting, bound: u64) -> bool {
        self.source.set_bound(setting, bound)
            || self.model.set_bound(setting, bound)
            || fsl_semantics::check::set_checking_bound(&mut self.checking, setting, bound)
            || self.dependencies.set_bound(setting, bound)
            || self.assembly.set_bound(setting, bound)
            || self.imports.set_bound(setting, bound)
            || self.progress.set_bound(setting, bound)
            || self.package.set_bound(setting, bound)
            || self.export.set_bound(setting, bound)
            || self.evidence.set_bound(setting, bound)
    }
}

/// The `export.*` limits a caller supplied beside a request (FR-255,
/// FR-1015). A limit not given is `None`, so the export can tell a setting
/// the caller gave from one it defaults, and refuse one given twice.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ExportLimits {
    /// `export.output_bytes`, the bytes of the target text.
    pub output_bytes: Option<u64>,
    /// `export.nodes`, the nodes of the dependency closures read.
    pub nodes: Option<u64>,
    /// `export.work_units`, one per node mapped and per region written.
    pub work_units: Option<u64>,
}

/// FR-255: the `export.*` settings that were given.
impl fsl_foundation::SettingLimits for ExportLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        [
            (Setting::ExportOutputBytes, self.output_bytes),
            (Setting::ExportNodes, self.nodes),
            (Setting::ExportWorkUnits, self.work_units),
        ]
        .into_iter()
        .filter_map(|(setting, bound)| bound.map(|bound| (setting, bound)))
        .collect()
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let slot = match setting {
            Setting::ExportOutputBytes => &mut self.output_bytes,
            Setting::ExportNodes => &mut self.nodes,
            Setting::ExportWorkUnits => &mut self.work_units,
            _ => return false,
        };
        *slot = Some(bound);
        true
    }
}

/// The ceilings on one target-tool run over an export (`export_evidence.*`,
/// FR-1022, FR-255): wall-clock seconds, peak summed resident bytes of the
/// tool's process group, bytes of its output and bytes of each artifact
/// read. They are outside the request key and each is used as given.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EvidenceLimits {
    /// `export_evidence.max_wall_time`, whole seconds. Defaults to 120.
    pub max_wall_time: u64,
    /// `export_evidence.max_memory`, bytes. Defaults to 2147483648.
    pub max_memory: u64,
    /// `export_evidence.max_output`, bytes. Defaults to 4194304.
    pub max_output: u64,
    /// `export_evidence.max_artifact`, bytes. Defaults to 16777216.
    pub max_artifact: u64,
}

impl Default for EvidenceLimits {
    fn default() -> Self {
        let published = |setting: Setting| setting.default_bound().unwrap_or(u64::MAX);
        Self {
            max_wall_time: published(Setting::ExportEvidenceMaxWallTime),
            max_memory: published(Setting::ExportEvidenceMaxMemory),
            max_output: published(Setting::ExportEvidenceMaxOutput),
            max_artifact: published(Setting::ExportEvidenceMaxArtifact),
        }
    }
}

/// FR-255: the `export_evidence.*` settings.
impl fsl_foundation::SettingLimits for EvidenceLimits {
    #[implements("FR-255-AC-59")]
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![
            (Setting::ExportEvidenceMaxWallTime, self.max_wall_time),
            (Setting::ExportEvidenceMaxMemory, self.max_memory),
            (Setting::ExportEvidenceMaxOutput, self.max_output),
            (Setting::ExportEvidenceMaxArtifact, self.max_artifact),
        ]
    }

    #[implements("FR-255-AC-59")]
    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let slot = match setting {
            Setting::ExportEvidenceMaxWallTime => &mut self.max_wall_time,
            Setting::ExportEvidenceMaxMemory => &mut self.max_memory,
            Setting::ExportEvidenceMaxOutput => &mut self.max_output,
            Setting::ExportEvidenceMaxArtifact => &mut self.max_artifact,
            _ => return false,
        };
        *slot = bound;
        true
    }
}

/// The progress ledger's ceiling (FR-502).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProgressLimits {
    /// The positions the ledger may list as covered, set by
    /// `progress.covered_positions`. Defaults to 1000000.
    pub covered_positions: u64,
}

/// FR-255: the `progress.*` settings.
impl fsl_foundation::SettingLimits for ProgressLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        vec![(Setting::ProgressCoveredPositions, self.covered_positions)]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        if setting != Setting::ProgressCoveredPositions {
            return false;
        }
        self.covered_positions = bound;
        true
    }
}

impl Default for ProgressLimits {
    fn default() -> Self {
        Self {
            covered_positions: fsl_eval::temporal::DEFAULT_COVERED_POSITIONS,
        }
    }
}

/// The S4 source resolution's ceilings (FR-099): caller-configurable
/// resource limits on the import graph, each used as given. A library
/// compile is charged the full S1 to S4 limits as its own unit.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DependencyLimits {
    /// A node count of the library compiles in the closure, set by
    /// `dependency.libraries`. Defaults to 4096.
    pub libraries: usize,
    /// An edge count of the imports resolved across the closure, set by
    /// `dependency.import_edges`. Defaults to 16384.
    pub import_edges: usize,
    /// The summed input bytes of the library sources compiled, set by
    /// `dependency.source_bytes`. Defaults to 16777216.
    pub source_bytes: usize,
}

/// FR-255: the `dependency.*` settings.
impl fsl_foundation::SettingLimits for DependencyLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        let wide = |bound: usize| u64::try_from(bound).unwrap_or(u64::MAX);
        vec![
            (Setting::DependencyLibraries, wide(self.libraries)),
            (Setting::DependencyImportEdges, wide(self.import_edges)),
            (Setting::DependencySourceBytes, wide(self.source_bytes)),
        ]
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let bound = usize::try_from(bound).unwrap_or(usize::MAX);
        match setting {
            Setting::DependencyLibraries => self.libraries = bound,
            Setting::DependencyImportEdges => self.import_edges = bound,
            Setting::DependencySourceBytes => self.source_bytes = bound,
            _ => return false,
        }
        true
    }
}

impl Default for DependencyLimits {
    fn default() -> Self {
        Self {
            libraries: 4096,
            import_edges: 16384,
            source_bytes: 16_777_216,
        }
    }
}

/// The limits value [`package`] takes (FR-275, FR-277): E4's ceiling on the
/// canonical bytes one emission writes, `emit.output_bytes` (FR-264
/// Behavior 5). This outer configuration states the published default.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[non_exhaustive]
pub struct PackageEmissionLimits {
    /// Inclusive canonical bytes of one emitted package, set by
    /// `emit.output_bytes`. Defaults to 16777216.
    pub output_bytes: u64,
    /// Cumulative work of one consuming-use metadata producer.
    pub use_location_work_units: u64,
    /// Cumulative logical ownership of its rows and scratch state.
    pub use_location_storage: u64,
}

impl Default for PackageEmissionLimits {
    fn default() -> Self {
        Self {
            output_bytes: EMIT_OUTPUT_BYTES_DEFAULT,
            use_location_work_units: fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_WORK_UNITS,
            use_location_storage: fsl_foundation::setting::DEFAULT_EMIT_USE_LOCATION_STORAGE,
        }
    }
}

impl PackageEmissionLimits {
    /// These limits with `emit.output_bytes` set to `bound`, including zero.
    #[must_use]
    pub const fn with_output_bytes(mut self, bound: u64) -> Self {
        self.output_bytes = bound;
        self
    }

    /// The emit entries' ceiling for these limits.
    #[must_use]
    pub const fn emit(self) -> fsl_package_base::EmitLimits {
        fsl_package_base::EmitLimits::new(self.output_bytes)
            .with_use_location_limits(self.use_location_work_units, self.use_location_storage)
    }
}

/// FR-255: the `emit.output_bytes` setting, mapped through the emit limits.
impl fsl_foundation::SettingLimits for PackageEmissionLimits {
    fn bounds(&self) -> Vec<(fsl_foundation::Setting, u64)> {
        self.emit().bounds()
    }

    fn set_bound(&mut self, setting: fsl_foundation::Setting, bound: u64) -> bool {
        let mut emit = self.emit();
        let changed = emit.set_bound(setting, bound);
        self.output_bytes = emit.output_bytes;
        self.use_location_work_units = emit.use_location_work_units;
        self.use_location_storage = emit.use_location_storage;
        changed
    }
}

/// FR-100: the default `work_units` limit when a request omits it.
pub const DEFAULT_WORK_UNITS: u64 = 1_000_000;

/// FR-100's default `work_units` with every other accounting counter at
/// `u64::MAX`.
pub fn default_accounting(work_units: u64) -> ScalarLimits {
    ScalarLimits {
        integer_bits: u64::MAX,
        decimal_digits: u64::MAX,
        scale_expansion: u64::MAX,
        text_input_bytes: u64::MAX,
        text_scalars: u64::MAX,
        normalized_scalars: u64::MAX,
        unit_edges: u64::MAX,
        value_occurrences: u64::MAX,
        work_units,
        result_units: u64::MAX,
        projection_bytes: u64::MAX,
    }
}

/// The S1 limit a request names that is above this executor's reader
/// limit (ADR-013 O-26: "a limit above the reader limit").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct LimitAboveReader {
    /// The request's `s1.input_bytes` entry.
    pub requested: u64,
    /// The reader limit: `replay.input_bytes`, the most bytes any admitted
    /// request can carry.
    pub reader: u64,
}

#[cfg(test)]
mod tests {
    use fsl_foundation::{Setting, SettingLimits};
    use ix_trace_rs::trace;

    use super::SpineLimits;

    /// FR-255-AC-15/16 (TC-721): the outer import limits own the published
    /// native-join storage default and accept the named setting independently.
    #[trace("FR-255-AC-15", "FR-255-AC-16", "TC-721")]
    #[test]
    fn native_join_storage_uses_its_named_setting_and_default() {
        let mut limits = SpineLimits::default();
        assert_eq!(limits.imports.storage, 16_777_216);
        assert!(limits
            .bounds()
            .contains(&(Setting::I2NativeJoinStorage, 16_777_216)));
        assert!(limits.set_bound(Setting::I2NativeJoinStorage, 4096));
        assert_eq!(limits.imports.storage, 4096);
        assert_eq!(limits.imports.work, 1_000_000);
    }

    /// FR-255-AC-51: strict-read heap bytes have an independent setting.
    #[trace("FR-255-AC-51", "TC-721")]
    #[test]
    fn strict_read_storage_uses_its_named_setting_and_default() {
        let mut limits = SpineLimits::default();
        assert_eq!(
            limits.imports.read_storage_bytes,
            fsl_foundation::DEFAULT_I2_READ_STORAGE_BYTES
        );
        assert!(limits.bounds().contains(&(
            Setting::I2ReadStorageBytes,
            fsl_foundation::DEFAULT_I2_READ_STORAGE_BYTES
        )));
        assert!(limits.set_bound(Setting::I2ReadStorageBytes, 0));
        assert_eq!(limits.imports.read_storage_bytes, 0);
        assert_eq!(limits.imports.storage, 16_777_216);
    }
}

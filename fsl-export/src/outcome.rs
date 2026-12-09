// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stable export outcome construction shared by the producer and command edge.

use crate::{Disposition, EffectiveLimits, ExportError, Floor, Mapped, Record, Target, Unlowered};
use filament_semantic_value::catalog::Category;
use ix_trace_rs::implements;
use serde_json::{json, Value};

/// Metadata needed to write the package row of an assembled export.
pub struct OutcomeMetadata<'a> {
    /// Selected output profile.
    pub target: Target,
    /// Minimum mapping fidelity requested by the caller.
    pub floor: Floor,
    /// Effective request limits.
    pub limits: EffectiveLimits,
    /// Source package identity named by the export.
    pub source_identity: &'a str,
    /// Source package version named by the export.
    pub source_version: &'a str,
    /// Generator application identity.
    pub generator_identity: &'a str,
    /// Generator application version.
    pub generator_version: &'a str,
}

/// One diagnostic attached to a composed export outcome.
pub struct CompositionDiagnostic {
    /// Optional catalogued cause.
    pub cause: Option<&'static str>,
    /// Stable diagnostic category.
    pub category: &'static str,
    /// Human-readable diagnostic message.
    pub message: String,
    /// Optional diagnostic details object.
    pub details: Option<Value>,
}

/// Pure export outcome fields produced from one mapped result.
pub struct ComposedOutcome {
    /// `filament.export-outcome/v1` object before edge-owned output metadata.
    pub export: Value,
    /// Outcome category used by the command edge.
    pub category: Category,
    /// Bytes of target text eligible to be written on success.
    pub output_bytes: usize,
    /// Whether the requested observer is unsupported and has no mapping stage.
    pub unsupported_observer: bool,
    /// Optional lifecycle diagnostic derived from the export refusal.
    pub diagnostic: Option<CompositionDiagnostic>,
}

/// Compose the producer-owned portion of the export outcome.
///
/// Output paths, writes, and lifecycle wrappers remain owned by the caller.
#[implements("FR-1015-AC-7", "FR-1015-AC-8", "FR-286-AC-22")]
pub fn compose(
    mapped: &Mapped,
    metadata: &OutcomeMetadata<'_>,
    observer: Option<&str>,
    obligations: &[String],
) -> Result<ComposedOutcome, ExportError> {
    if let Some(observer) = observer {
        let can_observe = matches!(
            mapped,
            Mapped::Assembled { unlowered: None, records, .. }
                if records.iter().all(|record| record.disposition != Disposition::Unrepresented)
        );
        if !can_observe || observer != "tlc" || metadata.target != Target::Tla {
            let path = "/request/export/observer";
            let reason = format!("observer `{observer}` is not run by this build");
            let export = json!({
                "format": "filament.export-outcome/v1",
                "mapping_profile_id": metadata.target.profile(),
                "target_family": metadata.target.family(),
                "status": "refused",
                "records": [],
                "refusal": {
                    "code": "unsupported_projection",
                    "cause": "unsupported-requested-capability",
                    "capability": "observer",
                    "observer": observer,
                    "reason": reason,
                    "details": {"path": path},
                },
            });
            return Ok(ComposedOutcome {
                export,
                category: Category::Unsupported,
                output_bytes: 0,
                unsupported_observer: true,
                diagnostic: Some(CompositionDiagnostic {
                    cause: Some("unsupported-requested-capability"),
                    category: "unsupported_projection",
                    message: reason,
                    details: Some(json!({"path": path})),
                }),
            });
        }
    }

    let mut export = json!({
        "format": "filament.export-outcome/v1",
        "mapping_profile_id": metadata.target.profile(),
        "target_family": metadata.target.family(),
    });
    let category = match mapped {
        Mapped::Assembled {
            text,
            name_map,
            records,
            unlowered,
            work,
            regions_written,
        } => assembled(
            &mut export,
            metadata,
            records,
            text,
            name_map,
            unlowered.as_ref(),
            work.saturating_add(*regions_written),
        )?,
        Mapped::Incomplete { setting, bound } => {
            incomplete(&mut export, setting, *bound);
            Category::Incomplete
        }
    };
    let output_bytes = match (mapped, category) {
        (Mapped::Assembled { text, .. }, Category::Success) => text.len(),
        _ => 0,
    };
    if category == Category::Success {
        if let (Some("tlc"), Mapped::Assembled { text, .. }) = (observer, mapped) {
            export["observer"] = crate::tools::observe_tlc(text, obligations);
        }
    }
    let diagnostic = if export["refusal"]["code"] == "unimplemented_capability" {
        let refusal = &export["refusal"];
        let text = |member: &str| refusal[member].as_str().unwrap_or_default().to_owned();
        Some(CompositionDiagnostic {
            cause: Some("unimplemented-meaning"),
            category: "unimplemented_capability",
            message: format!("the export does not lower {}", text("construct")),
            details: Some(json!({"capability": text("capability")})),
        })
    } else {
        None
    };
    Ok(ComposedOutcome {
        export,
        category,
        output_bytes,
        unsupported_observer: false,
        diagnostic,
    })
}

/// Write the standard incomplete export fields.
pub fn incomplete(export: &mut Value, setting: &str, bound: u64) {
    export["status"] = json!("incomplete");
    export["cause"] = json!({
        "type": "limit-reached",
        "limit": setting.strip_prefix("export.").unwrap_or(setting),
        "value": bound,
        "setting": setting,
    });
    export["records"] = json!([]);
}

/// Fill an outcome with the stable package and text for a successful mapping.
///
/// # Errors
///
/// Returns a mapper error when a representable construct was not lowered.
#[implements("FR-1015-AC-7", "FR-1015-AC-8")]
pub fn assembled(
    export: &mut Value,
    metadata: &OutcomeMetadata<'_>,
    records: &[Record],
    text: &str,
    name_map: &[Value],
    unlowered: Option<&Unlowered>,
    work: u64,
) -> Result<Category, ExportError> {
    if let Some(unlowered) = unlowered {
        if unlowered.fault {
            return Err(ExportError::Mapper {
                construct: unlowered.construct.clone(),
                reason: format!(
                    "obligation `{}` is representable in {} and the mapper broke its own invariant{}",
                    unlowered.obligation,
                    metadata.target.profile(),
                    if unlowered.detail.is_empty() {
                        String::new()
                    } else {
                        format!(": {}", unlowered.detail)
                    }
                ),
            });
        }
        let family = metadata.target.family();
        export["status"] = json!("refused");
        export["refusal"] = json!({
            "code": "unimplemented_capability",
            "cause": "unimplemented-meaning",
            "capability": format!("export:{family}:{}", unlowered.construct),
            "target": family,
            "construct": unlowered.construct,
            "node": unlowered.node,
            "locus": unlowered.locus,
        });
        return Ok(Category::Unsupported);
    }
    export["records"] = json!(records.iter().map(Record::value).collect::<Vec<_>>());
    let failing: Vec<Value> = records
        .iter()
        .filter(|record| record.fails(metadata.floor))
        .map(Record::value)
        .collect();
    if !failing.is_empty() {
        export["status"] = json!("refused");
        export["refusal"] = json!({
            "code": "unsupported_projection",
            "cause": "below-fidelity-floor",
            "failing": failing,
        });
        return Ok(Category::Unsupported);
    }
    if work > metadata.limits.work_units {
        incomplete(export, "export.work_units", metadata.limits.work_units);
        return Ok(Category::Incomplete);
    }
    if u64::try_from(text.len()).map_or(true, |length| length > metadata.limits.output_bytes) {
        incomplete(export, "export.output_bytes", metadata.limits.output_bytes);
        return Ok(Category::Incomplete);
    }
    export["status"] = json!("assembled");
    export["package"] = json!({
        "source_package": {
            "identity": metadata.source_identity,
            "version": metadata.source_version,
        },
        "target_profile": metadata.target.profile(),
        "generator": {
            "identity": metadata.generator_identity,
            "version": metadata.generator_version,
        },
        "limits": {
            "export.output_bytes": metadata.limits.output_bytes,
            "export.nodes": metadata.limits.nodes,
            "export.work_units": metadata.limits.work_units,
        },
    });
    export["module"] = json!(crate::module_name(metadata.source_identity));
    export["target_text"] = json!(text);
    export["name_map"] = json!(name_map);
    export["observer"] = Value::Null;
    Ok(Category::Success)
}

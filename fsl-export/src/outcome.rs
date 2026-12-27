// SPDX-License-Identifier: AGPL-3.0-or-later
//! Stable export outcome construction shared by the producer and command edge.

use crate::{Disposition, EffectiveLimits, ExportError, Floor, Mapped, Record, Target, Unlowered};
use filament_semantic_value::catalog::Category;
use ix_trace_rs::implements;
use serde_json::{json, Value};

/// Metadata needed to write the package row of an assembled export.
pub struct OutcomeMetadata<'a> {
    /// Selected output profile.
    target: Target,
    /// Minimum mapping fidelity requested by the caller.
    floor: Floor,
    /// Effective request limits.
    limits: EffectiveLimits,
    /// Source package identity named by the export.
    source_identity: &'a str,
    /// Source package version named by the export.
    source_version: &'a str,
    /// Generator application identity.
    generator_identity: &'a str,
    /// Generator application version.
    generator_version: &'a str,
}

impl<'a> OutcomeMetadata<'a> {
    /// Construct metadata after the command edge admits the export request.
    pub fn new(
        target: Target,
        floor: Floor,
        limits: EffectiveLimits,
        source_identity: &'a str,
        source_version: &'a str,
        generator_identity: &'a str,
        generator_version: &'a str,
    ) -> Self {
        Self {
            target,
            floor,
            limits,
            source_identity,
            source_version,
            generator_identity,
            generator_version,
        }
    }
}

/// One diagnostic attached to a composed export outcome.
pub struct CompositionDiagnostic {
    /// Optional catalogued cause.
    cause: Option<&'static str>,
    /// Stable diagnostic category.
    category: &'static str,
    /// Human-readable diagnostic message.
    message: String,
    /// Optional diagnostic details object.
    details: Option<Value>,
}

impl CompositionDiagnostic {
    /// Consume the diagnostic into fields understood by the lifecycle edge.
    pub fn into_parts(self) -> (Option<&'static str>, &'static str, String, Option<Value>) {
        (self.cause, self.category, self.message, self.details)
    }
}

/// Pure export outcome fields produced from one mapped result.
pub struct ComposedOutcome {
    /// `filament.export-outcome/v1` object before edge-owned output metadata.
    export: Value,
    /// Outcome category used by the command edge.
    category: Category,
    /// Bytes of target text eligible to be written on success.
    output_bytes: usize,
    /// Whether the requested observer is unsupported and has no mapping stage.
    unsupported_observer: bool,
    /// Optional lifecycle diagnostic derived from the export refusal.
    diagnostic: Option<CompositionDiagnostic>,
}

impl ComposedOutcome {
    /// Consume the composition into fields handled by the command lifecycle.
    pub fn into_parts(self) -> (Value, Category, usize, bool, Option<CompositionDiagnostic>) {
        (
            self.export,
            self.category,
            self.output_bytes,
            self.unsupported_observer,
            self.diagnostic,
        )
    }
}

/// A requested observer whose backend this build runs and whose tool the
/// host provides, admitted before the export is mapped.
pub struct AdmittedObserver {
    /// The observer's request spelling.
    name: String,
    /// The host tool it runs.
    probed: crate::tools::Probed,
    cancel: filament_exact::Cancel,
}

/// Admit the requested observer before the export is metered or
/// classified (FR-1015): an observer this build has no backend for refuses
/// `unsupported-requested-capability`, and one whose backend is built and
/// whose tool the host lacks refuses `tool-unavailable` naming the tool. The
/// refusal does not depend on the mapping, so a limit the mapping would
/// reach never changes it.
///
/// # Errors
///
/// The composed refusal, with no package and no target text.
#[implements("FR-1015-AC-10", "FR-1015-AC-20")]
#[ix_trace_rs::string_edge]
pub fn admit_observer(
    target: Target,
    observer: Option<&str>,
) -> Result<Option<AdmittedObserver>, Box<ComposedOutcome>> {
    admit_observer_with_cancel(target, observer, &filament_exact::Cancel::new())
}

/// Admit the observer with the cancellation handle of the enclosing route.
pub fn admit_observer_with_cancel(
    target: Target,
    observer: Option<&str>,
    cancel: &filament_exact::Cancel,
) -> Result<Option<AdmittedObserver>, Box<ComposedOutcome>> {
    let Some(observer) = observer else {
        return Ok(None);
    };
    if observer != "tlc" || target != Target::Tla {
        return Err(Box::new(observer_refusal(
            target,
            observer,
            None,
            format!("observer `{observer}` is not run by this build"),
        )));
    }
    match crate::tools::probe_tlc(cancel) {
        Ok(probed) => Ok(Some(AdmittedObserver {
            name: observer.to_owned(),
            probed,
            cancel: cancel.clone(),
        })),
        Err(unavailable) => Err(Box::new(observer_refusal(
            target,
            observer,
            Some(unavailable.tool),
            unavailable.reason,
        ))),
    }
}

/// Compose the producer-owned portion of the export outcome.
///
/// Output paths, writes, and lifecycle wrappers remain owned by the caller.
/// `observer` was admitted by [`admit_observer`] before mapping. An incomplete
/// mapping retains its limit and runs no observer. An assembled mapping that
/// the admitted observer cannot observe refuses the export.
#[implements(
    "FR-1015-AC-7",
    "FR-1015-AC-8",
    "FR-286-AC-22",
    "FR-756-AC-3",
    "FR-756-AC-4"
)]
#[ix_trace_rs::string_edge]
pub fn compose(
    mapped: &Mapped,
    metadata: &OutcomeMetadata<'_>,
    observer: Option<&AdmittedObserver>,
    obligations: &[String],
) -> Result<ComposedOutcome, ExportError> {
    compose_with_observer(
        mapped,
        metadata,
        observer.map(|observer| {
            (observer.name.as_str(), move |text: &str| {
                crate::tools::observe_tlc(&observer.probed, text, obligations, &observer.cancel)
            })
        }),
    )
}

#[ix_trace_rs::string_edge]
fn compose_with_observer(
    mapped: &Mapped,
    metadata: &OutcomeMetadata<'_>,
    observer: Option<(&str, impl FnOnce(&str) -> Value)>,
) -> Result<ComposedOutcome, ExportError> {
    let mut export = json!({
        "format": "filament.export-outcome/v1",
        "mapping_profile_id": metadata.target.profile(),
        "target_family": metadata.target.family(),
    });
    let unlowered_detail = match mapped {
        Mapped::Assembled { unlowered, .. } => {
            unlowered.as_ref().map_or("", |value| value.detail.as_str())
        }
        Mapped::Incomplete { .. } => "",
    };
    let category = match mapped {
        Mapped::Assembled {
            text,
            name_map,
            records,
            unlowered,
            projected_nodes: _,
            regions_written: _,
        } => assembled(
            &mut export,
            metadata,
            records,
            text,
            name_map,
            unlowered.as_ref(),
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
    if let (Category::Success, Some((name, observe)), Mapped::Assembled { records, text, .. }) =
        (category, observer, mapped)
    {
        if records
            .iter()
            .any(|record| record.disposition == Disposition::Unrepresented)
        {
            return Ok(observer_refusal(
                metadata.target,
                name,
                None,
                format!("observer `{name}` does not run on this export's mapping"),
            ));
        }
        export["observer"] = observe(text);
    }
    let diagnostic = if export["refusal"]["code"] == "unimplemented_capability" {
        let refusal = &export["refusal"];
        let text = |member: &str| refusal[member].as_str().unwrap_or_default().to_owned();
        let construct = text("construct");
        let message = if matches!(construct.as_str(), "model/package" | "value/parameter")
            && !unlowered_detail.is_empty()
        {
            format!("the export does not lower {construct}: {unlowered_detail}")
        } else {
            format!("the export does not lower {construct}")
        };
        Some(CompositionDiagnostic {
            cause: Some("unimplemented-meaning"),
            category: "unimplemented_capability",
            message,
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
pub(crate) fn incomplete(export: &mut Value, setting: &str, bound: u64) {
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
pub(crate) fn assembled(
    export: &mut Value,
    metadata: &OutcomeMetadata<'_>,
    records: &[Record],
    text: &str,
    name_map: &[Value],
    unlowered: Option<&Unlowered>,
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
            "export.steps": metadata.limits.steps,
        },
    });
    export["module"] = json!(crate::module_name(metadata.source_identity));
    export["target_text"] = json!(text);
    export["name_map"] = json!(name_map);
    export["observer"] = Value::Null;
    Ok(Category::Success)
}

/// The export outcome of an observer the build cannot run (`tool` absent)
/// or whose tool the host does not provide (`tool` present): refused,
/// category unsupported, with no package, no target text and no stage.
#[implements("FR-1015-AC-10", "FR-1015-AC-20")]
fn observer_refusal(
    target: Target,
    observer: &str,
    tool: Option<&str>,
    reason: String,
) -> ComposedOutcome {
    let path = "/request/export/observer";
    let cause = if tool.is_some() {
        "tool-unavailable"
    } else {
        "unsupported-requested-capability"
    };
    let refusal = match tool {
        Some(tool) => json!({
            "code": "unsupported_projection",
            "cause": cause,
            "capability": "observer",
            "observer": observer,
            "tool": tool,
            "reason": reason,
            "details": {"path": path},
        }),
        None => json!({
            "code": "unsupported_projection",
            "cause": cause,
            "capability": "observer",
            "observer": observer,
            "reason": reason,
            "details": {"path": path},
        }),
    };
    let export = json!({
        "format": "filament.export-outcome/v1",
        "mapping_profile_id": target.profile(),
        "target_family": target.family(),
        "status": "refused",
        "records": [],
        "refusal": refusal,
    });
    ComposedOutcome {
        export,
        category: Category::Unsupported,
        output_bytes: 0,
        unsupported_observer: true,
        diagnostic: Some(CompositionDiagnostic {
            cause: Some(cause),
            category: "unsupported_projection",
            message: reason,
            details: Some(json!({"path": path})),
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1015-AC-11", "FSpec-FR-817-AC-11")]
    fn a_denied_charge_does_not_run_an_admitted_observer() {
        let limits = crate::ExportRequestLimits {
            steps: Some(1),
            ..Default::default()
        }
        .effective();
        let metadata = OutcomeMetadata::new(
            Target::Tla,
            Floor::Conditional,
            limits,
            "counter",
            "1",
            "test",
            "1",
        );
        let mapped = Mapped::Incomplete {
            setting: "export.steps",
            bound: 1,
        };
        let (export, category, bytes, unsupported_observer, diagnostic) = compose_with_observer(
            &mapped,
            &metadata,
            Some(("tlc", |_: &str| {
                panic!("an incomplete mapping must not run TLC")
            })),
        )
        .unwrap()
        .into_parts();
        assert_eq!(category, Category::Incomplete);
        assert_eq!(bytes, 0);
        assert!(!unsupported_observer);
        assert!(diagnostic.is_none());
        assert_eq!(export["records"], json!([]));
        assert_eq!(
            export["cause"],
            json!({"type": "limit-reached", "limit": "steps",
            "setting": "export.steps", "value": 1})
        );
        for member in ["observer", "package", "target_text"] {
            assert!(export.get(member).is_none(), "{export}");
        }
    }

    #[test]
    #[trace("FR-1015-AC-7", "FSpec-FR-817-AC-3", "FSpec-FR-817-AC-10")]
    fn mapping_refusals_keep_their_causes_with_an_admitted_observer() {
        let metadata = OutcomeMetadata::new(
            Target::Tla,
            Floor::Conditional,
            crate::ExportRequestLimits::default().effective(),
            "counter",
            "1",
            "test",
            "1",
        );
        let low_fidelity = Record {
            obligation: "SlowEnough".to_owned(),
            disposition: Disposition::Unrepresented,
            conditions: Vec::new(),
            causes: Vec::new(),
            regions: Vec::new(),
        };
        let unimplemented = Unlowered::new(
            "Equal".to_owned(),
            "claim/hyperproperty".to_owned(),
            String::new(),
            "Equal".to_owned(),
            Value::Null,
            false,
        );
        for (records, unlowered, code, cause) in [
            (
                vec![low_fidelity],
                None,
                "unsupported_projection",
                "below-fidelity-floor",
            ),
            (
                vec![],
                Some(unimplemented),
                "unimplemented_capability",
                "unimplemented-meaning",
            ),
        ] {
            let mapped = Mapped::Assembled {
                text: String::new(),
                name_map: Vec::new(),
                records,
                unlowered,
                projected_nodes: 1,
                regions_written: 0,
            };
            let (export, category, bytes, unsupported_observer, _) = compose_with_observer(
                &mapped,
                &metadata,
                Some(("tlc", |_: &str| {
                    panic!("a refused mapping must not run TLC")
                })),
            )
            .unwrap()
            .into_parts();
            assert_eq!(category, Category::Unsupported);
            assert_eq!(bytes, 0);
            assert!(!unsupported_observer);
            assert_eq!(export["refusal"]["code"], code, "{export}");
            assert_eq!(export["refusal"]["cause"], cause, "{export}");
            for member in ["observer", "package", "target_text"] {
                assert!(export.get(member).is_none(), "{export}");
            }
        }
    }
}

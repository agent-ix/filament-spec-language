// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use ix_trace_rs::implements;

#[implements("FR-621-AC-42")]
fn recording_read_native_prefix(
    error: &AnalyzeReadError,
) -> Option<&fsl_replay::NativeProtocolPrefixRefusal> {
    match error {
        AnalyzeReadError::NativePrefix(source) => Some(source),
        AnalyzeReadError::RecordingPreparation(failure) => failure.native_prefix(),
        AnalyzeReadError::Cancelled(_)
        | AnalyzeReadError::Limit { .. }
        | AnalyzeReadError::NativeJoin(_)
        | AnalyzeReadError::ReplayLimit
        | AnalyzeReadError::Stopped(_)
        | AnalyzeReadError::ReplayStopped(_)
        | AnalyzeReadError::Context(_)
        | AnalyzeReadError::Unsupported(_)
        | AnalyzeReadError::Json(_)
        | AnalyzeReadError::Outcome(_)
        | AnalyzeReadError::Record(_)
        | AnalyzeReadError::Item(_)
        | AnalyzeReadError::Assignments(_)
        | AnalyzeReadError::Request(_)
        | AnalyzeReadError::Canonical(_)
        | AnalyzeReadError::CanonicalRead(_)
        | AnalyzeReadError::Meaning(_)
        | AnalyzeReadError::Output(_)
        | AnalyzeReadError::Identity(_)
        | AnalyzeReadError::SourceTarget(_)
        | AnalyzeReadError::PackageTarget(_)
        | AnalyzeReadError::InductionCertificate(_)
        | AnalyzeReadError::Evaluation(_) => None,
    }
}

#[implements("FR-621-AC-35")]
pub(super) fn recording_read_details(
    error: &AnalyzeReadError,
) -> serde_json::Map<String, serde_json::Value> {
    use serde_json::{json, Map, Value};
    use AnalyzeReadError as Read;
    let mut details = Map::new();
    match error {
        Read::Stopped(stop) => details = kernel_stop_details(stop),
        Read::ReplayStopped(stop) => match stop {
            fsl_replay_base::outcome::Stop::Cancelled(cause) => {
                details = kernel_stop_details(&filament_exact::Stop::Cancelled { cause: *cause });
            }
            fsl_replay_base::outcome::Stop::Limit(limit) => {
                details = package_read_limit_details(limit, None);
            }
            fsl_replay_base::outcome::Stop::Stopped(record) => {
                if let Some(setting) = record.setting {
                    details.insert("setting".to_owned(), json!(setting));
                }
                if let Some(bound) = record.bound {
                    details.insert("bound".to_owned(), json!(bound.to_string()));
                }
                if let Some(needed) = record.needed {
                    let amount = match needed.amount {
                        filament_exact::Needed::Exact(amount) => {
                            json!({"kind": "exact", "amount": amount.to_string()})
                        }
                        filament_exact::Needed::AtLeast(amount) => {
                            json!({"kind": "at-least", "amount": amount.to_string()})
                        }
                        filament_exact::Needed::Unrepresentable => {
                            json!({"kind": "unrepresentable"})
                        }
                    };
                    details.insert("needed".to_owned(), amount);
                }
            }
        },
        Read::NativePrefix(native) => {
            details = recording_native_prefix_details(native);
        }
        Read::RecordingPreparation(failure) => {
            if let Some(native) = failure.native_prefix() {
                details = recording_native_prefix_details(native);
            }
            details.insert(
                "item_index".to_owned(),
                json!(failure.request_index().get()),
            );
        }
        Read::NativeJoin(native) => {
            if let Some(limit) = native.limit() {
                details = package_read_limit_details(limit, None);
            }
        }
        Read::Outcome(fsl_replay::OutcomeReadError::Recording { pointer, locus, .. }) => {
            details.insert("pointer".to_owned(), json!(pointer));
            details.insert("locus".to_owned(), json!(locus));
        }
        Read::Outcome(fsl_replay::OutcomeReadError::Schema(reason)) => {
            details.insert("pointer".to_owned(), json!(reason.at));
        }
        Read::Context(pointer) => {
            details.insert("pointer".to_owned(), json!(pointer));
        }
        Read::Outcome(fsl_replay::OutcomeReadError::Member { path, .. }) => {
            details.insert("pointer".to_owned(), json!(path));
        }
        Read::Record(error) => {
            details.insert("pointer".to_owned(), json!(error.pointer));
            details.insert("item_index".to_owned(), json!(error.item_index));
        }
        Read::Assignments(error) => {
            if let Some(pointer) = error.catalog().2 {
                details.insert("pointer".to_owned(), json!(pointer));
            }
        }
        Read::Request(error) => {
            details.insert("pointer".to_owned(), json!(error.pointer));
        }
        Read::Cancelled(source) => {
            details.insert(
                "source".to_owned(),
                json!(match source {
                    filament_exact::CancelCause::Requested => "requested",
                    filament_exact::CancelCause::Deadline => "deadline",
                }),
            );
        }
        Read::Limit { resource, limit } => {
            details.insert("resource".to_owned(), json!(resource));
            details.insert("value".to_owned(), json!(limit.to_string()));
        }
        Read::ReplayLimit => {
            details.insert("resource".to_owned(), json!("replay-cases"));
        }
        Read::Unsupported(pointer) => {
            details.insert("pointer".to_owned(), json!(pointer));
        }
        Read::Json(error) => {
            details.insert("line".to_owned(), json!(error.line()));
            details.insert("column".to_owned(), json!(error.column()));
        }
        Read::Evaluation(error) => {
            details.insert("stage".to_owned(), json!(error.stage()));
            details.insert("invariant".to_owned(), json!(error.invariant()));
            for (name, value) in error.named() {
                details.insert((*name).to_owned(), json!(value));
            }
        }
        Read::CanonicalRead(error)
        | Read::Outcome(fsl_replay::OutcomeReadError::Canonical(error)) => {
            details = recording_canonical_read_details(error);
        }
        Read::Canonical(filament_canonical::Error::Limit(limit))
        | Read::Meaning(analyze::AnalyzeMeaningError::Canonical(
            filament_canonical::Error::Limit(limit),
        )) => {
            details = recording_canonical_limit_details(limit);
        }
        Read::Output(fsl_foundation::canonical_json::CanonicalJsonError::UnsafeInteger {
            pointer,
            value,
        }) => {
            details.insert("pointer".to_owned(), json!(pointer));
            details.insert("value".to_owned(), Value::String(value.clone()));
        }
        Read::Outcome(
            fsl_replay::OutcomeReadError::Encoding(_)
            | fsl_replay::OutcomeReadError::SchemaDefinition(_)
            | fsl_replay::OutcomeReadError::Diagnostics(_),
        )
        | Read::Item(_)
        | Read::InductionCertificate(_)
        | Read::Identity(_)
        | Read::SourceTarget(_)
        | Read::PackageTarget(_)
        | Read::Canonical(_)
        | Read::Meaning(analyze::AnalyzeMeaningError::Unavailable)
        | Read::Meaning(analyze::AnalyzeMeaningError::Utf8(_))
        | Read::Meaning(analyze::AnalyzeMeaningError::Canonical(_))
        | Read::Output(_) => {}
    }
    details
}

fn write_stop_amount(
    header: &mut fsl_replay::outcome::RecordingHeaderStorage,
    field: &str,
    amount: filament_exact::Needed,
) -> bool {
    use filament_exact::Needed;
    match amount {
        Needed::Exact(amount) => header.set_u128(field, u128::from(amount)),
        Needed::AtLeast(amount) => {
            header.set_u128(field, u128::from(amount))
                & header.set_static("detail", "needed at least")
        }
        Needed::Unrepresentable => header.set_static(field, "unrepresentable"),
    }
}

pub(super) fn kernel_record(
    stop: &filament_exact::Stop,
) -> std::result::Result<fsl_foundation::stop_record::StopRecord, fsl_foundation::stop_record::NotAStop> {
    use filament_exact::{PhysicalStop, Stop, StorageClass};
    use fsl_foundation::stop_record::{storage_setting, StopRecord};
    let class = match stop {
        Stop::Physical(PhysicalStop::WorkspaceLimit { class, .. }) => *class,
        _ => StorageClass::Workspace,
    };
    StopRecord::from_kernel(stop.clone(), storage_setting(class))
}

pub(super) fn kernel_stop_details(
    stop: &filament_exact::Stop,
) -> serde_json::Map<String, serde_json::Value> {
    use filament_exact::{Needed, PhysicalStop, Stop};
    use serde_json::{json, Map};

    let needed = |needed| match needed {
        Needed::Exact(amount) => json!({"kind": "exact", "amount": amount.to_string()}),
        Needed::AtLeast(amount) => json!({"kind": "at-least", "amount": amount.to_string()}),
        Needed::Unrepresentable => json!({"kind": "unrepresentable"}),
    };
    match stop {
        Stop::Cancelled { cause } => {
            Map::from_iter([("source".to_owned(), json!(cancel_cause_name(*cause)))])
        }
        Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => {
            Map::from_iter([("requested".to_owned(), json!(requested_bytes))])
        }
        Stop::Physical(PhysicalStop::Capacity { requested }) => {
            Map::from_iter([("needed".to_owned(), needed(*requested))])
        }
        Stop::Semantic(_) => Map::new(),
        _ => match configured_kernel_stop(stop) {
            Some((setting, bound, size)) => Map::from_iter([
                ("setting".to_owned(), json!(setting)),
                ("bound".to_owned(), json!(bound.to_string())),
                ("needed".to_owned(), needed(size)),
            ]),
            None => Map::new(),
        },
    }
}

// Recording headers keep their existing fields while naming the same
// configured owner and quantity as the portable stop.
fn configured_kernel_stop(
    stop: &filament_exact::Stop,
) -> Option<(&'static str, u64, filament_exact::Needed)> {
    let record = kernel_record(stop).ok()?;
    Some((record.setting?, record.bound?, record.needed?.amount))
}

fn write_kernel_stop(
    header: &mut fsl_replay::outcome::RecordingHeaderStorage,
    stop: &filament_exact::Stop,
) -> bool {
    use filament_exact::{PhysicalStop, Stop};
    match stop {
        Stop::Cancelled { cause } => header.set_static("source", cancel_cause_name(*cause)),
        Stop::Physical(PhysicalStop::Allocation { requested_bytes }) => {
            header.set_numeric("requested", *requested_bytes as u128)
        }
        Stop::Physical(PhysicalStop::Capacity { requested }) => {
            write_stop_amount(header, "requested", *requested)
        }
        Stop::Semantic(_) => true,
        _ => configured_kernel_stop(stop).is_some_and(|(setting, bound, needed)| {
            header.set_static("setting", setting)
                & header.set_u128("bound", u128::from(bound))
                & write_stop_amount(header, "actual", needed)
        }),
    }
}

#[implements("FR-621-AC-42")]
pub(super) fn finish_recording_acquisition_headers(
    error: &AnalyzeReadError,
    affected_original: Option<fsl_foundation::RequestIndex>,
    mut storage: fsl_replay::outcome::RecordingFailureStorage,
) -> Option<std::sync::Arc<Vec<fsl_replay::OutcomeItem>>> {
    use AnalyzeReadError as Read;
    if let Some(index) = affected_original {
        if !storage.attribute_entry(index) {
            return None;
        }
    }
    for (index, header) in storage.headers_mut() {
        let attributed = affected_original == Some(index);
        let mut valid = header.set_str("locus", "");
        match error {
            Read::NativePrefix(_) | Read::RecordingPreparation(_)
                if let Some(native) = recording_read_native_prefix(error) =>
            {
                use fsl_eval::simulation::model::{
                    ModelKeyError as Key, ModelKeyExpansionError as Expansion,
                };
                use fsl_foundation::diagnostic::EncodingRefusal;
                use fsl_replay::NativeProtocolPrefixRefusal as Prefix;
                if let Some(limit) = recording_native_prefix_encoding_limit(native) {
                    valid &= header.set_static("kind", limit.kind().catalog_cause());
                    valid &= header.set_u128("bound", u128::from(limit.configured_bound()));
                    valid &= header.set_u128("actual", limit.actual());
                    valid &= header.set_static("setting", limit.setting().name());
                } else {
                    match native {
                        Prefix::NumberHintMismatch { pointer } if attributed => {
                            valid &= header.set_str("pointer", pointer);
                        }
                        Prefix::JsonRead(error) => {
                            use filament_canonical::ReadError as E;
                            match error {
                                E::Limit(limit) => {
                                    valid &= header.set_display("resource", limit.kind);
                                    valid &= header.set_u128("bound", u128::from(limit.bound));
                                    valid &= header.set_u128("actual", u128::from(limit.required));
                                }
                                E::Malformed { offset, .. } => {
                                    valid &= header.set_numeric("offset", *offset as u128)
                                }
                                E::NumberOutOfRange {
                                    pointer,
                                    lexeme,
                                    offset,
                                } => {
                                    valid &= header.set_numeric("offset", *offset as u128);
                                    if attributed {
                                        valid &= header.set_str("pointer", pointer);
                                        valid &= header.set_str("value", lexeme);
                                    }
                                }
                                E::DuplicateName { pointer, offset } => {
                                    valid &= header.set_numeric("offset", *offset as u128);
                                    if attributed {
                                        valid &= header.set_str("pointer", pointer);
                                    }
                                }
                                E::Allocation { requested }
                                | E::ReservationDenied { requested } => {
                                    valid &= header.set_numeric("requested", *requested as u128)
                                }
                                _ => {}
                            }
                        }
                        Prefix::Stopped { stop, locus } => {
                            valid &= write_kernel_stop(header, stop);
                            if let Some(locus) = locus {
                                valid &= header.set_static("native_form", locus.form);
                            }
                        }
                        Prefix::Key(Key::Stopped(stop))
                        | Prefix::Expansion(Expansion::Key(Key::Stopped(stop))) => {
                            valid &= write_stop_record(header, stop);
                        }
                        Prefix::Key(Key::Encoding(EncodingRefusal::Allocation { requested }))
                        | Prefix::Expansion(Expansion::Key(Key::Encoding(
                            EncodingRefusal::Allocation { requested },
                        ))) => {
                            valid &= header.set_numeric("requested", *requested as u128);
                        }
                        Prefix::Expansion(Expansion::Expansion(stop)) => {
                            if let Some(requested) = stop.allocation_requested() {
                                valid &= header.set_numeric("requested", requested as u128);
                            }
                            if let Some(limit) = stop.limit() {
                                valid &= header.set_static("resource", limit.limit_name());
                            }
                        }
                        Prefix::Fault(invariant) => {
                            valid &= header.set_static("invariant", invariant)
                        }
                        _ => {}
                    }
                }
            }
            Read::NativeJoin(native) => {
                if let Some(limit) = native.limit() {
                    valid &= header.set_static("kind", limit.kind().catalog_cause());
                    valid &= header.set_u128("bound", u128::from(limit.configured_bound()));
                    valid &= header.set_u128("actual", limit.actual());
                    valid &= header.set_static("setting", limit.setting().name());
                }
            }
            Read::Cancelled(source) => {
                valid &= header.set_str(
                    "source",
                    match source {
                        filament_exact::CancelCause::Requested => "requested",
                        filament_exact::CancelCause::Deadline => "deadline",
                    },
                )
            }
            Read::Outcome(fsl_replay::OutcomeReadError::Recording { pointer, locus, .. })
                if attributed =>
            {
                valid &= header.set_str("pointer", pointer);
                valid &= header.set_str("locus", locus);
            }
            Read::Outcome(fsl_replay::OutcomeReadError::Schema(reason)) if attributed => {
                valid &= header.set_str("pointer", &reason.at)
            }
            Read::Record(refusal) if attributed => {
                valid &= header.set_str("pointer", &refusal.pointer);
                valid &= header.set_numeric("item_index", refusal.item_index as u128);
            }
            Read::Limit { resource, limit } => {
                valid &= header.set_static("resource", resource);
                valid &= header.set_u128("value", u128::from(*limit));
            }
            Read::ReplayLimit => valid &= header.set_static("resource", "replay-cases"),
            Read::Stopped(stop) => valid &= write_kernel_stop(header, stop),
            Read::ReplayStopped(stop) => match stop {
                fsl_replay_base::outcome::Stop::Cancelled(cause) => {
                    valid &= header.set_static("source", cancel_cause_name(*cause));
                }
                fsl_replay_base::outcome::Stop::Limit(limit) => {
                    valid &= header.set_static("kind", limit.kind().catalog_cause());
                    valid &= header.set_u128("bound", u128::from(limit.configured_bound()));
                    valid &= header.set_u128("actual", limit.actual());
                    valid &= header.set_static("setting", limit.setting().name());
                }
                fsl_replay_base::outcome::Stop::Stopped(record) => {
                    if let Some(setting) = record.setting {
                        valid &= header.set_static("setting", setting);
                    }
                    if let Some(bound) = record.bound {
                        valid &= header.set_u128("bound", u128::from(bound));
                    }
                    if let Some(needed) = record.needed {
                        valid &= write_stop_amount(header, "actual", needed.amount);
                    }
                }
            },
            Read::RecordingPreparation(failure) => {
                valid &= header.set_numeric("item_index", failure.request_index().get() as u128)
            }
            Read::Outcome(_)
            | Read::NativePrefix(_)
            | Read::Record(_)
            | Read::Item(_)
            | Read::InductionCertificate(_)
            | Read::Assignments(_)
            | Read::Request(_)
            | Read::Canonical(_)
            | Read::CanonicalRead(_)
            | Read::Meaning(_)
            | Read::Output(_)
            | Read::Json(_)
            | Read::Context(_)
            | Read::Unsupported(_)
            | Read::Identity(_)
            | Read::SourceTarget(_)
            | Read::PackageTarget(_)
            | Read::Evaluation(_) => {}
        }
        if let Read::RecordingPreparation(failure) = error {
            valid &= header.set_numeric("item_index", failure.request_index().get() as u128);
        }
        if !valid {
            return None;
        }
    }
    let code = recording_read_code(error);
    storage.finish_acquisition(
        filament_semantic_value::catalog::CatalogCode::new(
            code.as_str(),
            recording_read_cause(error).unwrap_or(""),
        ),
        code.category(),
    )
}

fn write_stop_record(
    header: &mut fsl_replay::outcome::RecordingHeaderStorage,
    stop: &fsl_foundation::stop_record::StopRecord,
) -> bool {
    let mut valid = header.set_static("source", stop.cause.as_str());
    if let Some(setting) = stop.setting {
        valid &= header.set_static("setting", setting);
    }
    if let Some(bound) = stop.bound {
        valid &= header.set_u128("bound", u128::from(bound));
    }
    if let Some(needed) = stop.needed {
        valid &= write_stop_amount(header, "actual", needed.amount);
    }
    valid
}

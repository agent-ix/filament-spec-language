// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
#![expect(
    clippy::result_large_err,
    reason = "typed ModelRefusal preserves declaration-key context without allocating on each refusal"
)]
//! Outer adapter from FCD package documents to FSL's FCD-free model input.

use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::sync::Arc;

pub use agent_ix_extraction_frontend::ArtifactInput;
use filament_exact::{Bounds, StorageBudget};
use fsl_forms::cst::ParserContext;
pub use fsl_foundation::IntakeLimits;
pub use fsl_semantics::model::intake::{ModelPackageDocument, ModelPackageInput, ReadFailure};
use fsl_semantics::model::normalize::ModelRefusal;
pub use fsl_semantics::model::normalize::ModelRefusalCause;
use fsl_semantics::model::normalize::Refusals;
use ix_trace_rs::implements;

/// A package input with the original bytes of its direct package documents.
pub type PackageInputWithBytes = (ModelPackageInput, BTreeMap<String, Vec<u8>>);

/// Lower Quire flow reports into generated native model inputs.
pub mod flow_report;
pub mod hybrid;
mod inventory;
mod model_unit;
pub use inventory::{
    package_input_from_inventory, transition_tables, InventoryArtifact, InventoryPackage,
    InventoryPackageFailure, TransitionRow, TransitionTable, TRANSITION_ROW_SUFFIX,
};
pub use model_unit::{
    compile_model_unit, compile_model_unit_with_causes, is_model_unit_source,
    package_input_from_sources, CompileFailure, CompiledModelUnit,
};

/// Reads Semantic IR documents or compiles model units into FSL's neutral input.
///
/// FCD parsing and semantic validation happen at this outer boundary. The
/// returned documents contain only serde values; FSL still performs its own
/// selection and reader checks.
#[implements("NFR-141-AC-10", "NFR-141-AC-5", "NFR-141-AC-30")]
pub fn package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ModelPackageInput, ReadFailure<ModelRefusal>> {
    package_input_inner(documents, false, bounds, storage).map(|(input, _)| input)
}

/// Reads package documents while retaining the exact bytes of direct package
/// JSON inputs, keyed by the identity extracted by the normal intake path.
/// Model-unit sources are compiled to neutral documents and therefore have no
/// original package-document bytes in the returned map.
#[implements("FR-517-AC-2")]
pub fn package_input_with_original_bytes<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<PackageInputWithBytes, ReadFailure<ModelRefusal>> {
    package_input_inner(documents, true, bounds, storage)
}

fn package_input_inner<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
    retain_original_bytes: bool,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<PackageInputWithBytes, ReadFailure<ModelRefusal>> {
    let mut input = ModelPackageInput::new();
    let mut original_bytes = BTreeMap::new();
    let context = ParserContext::new();
    for bytes in documents {
        bounds.poll().map_err(ReadFailure::Stopped)?;
        if model_unit::looks_like_model_unit(&context, bytes) {
            let compiled = model_unit::compile_model_unit_bytes(&context, bytes, bounds, storage)?;
            insert_compiled_document(&mut input, compiled, bounds, storage)?;
        } else {
            let identity = insert_document(&mut input, bytes, bounds, storage)?;
            if retain_original_bytes {
                original_bytes.insert(identity, bytes.to_vec());
            }
        }
    }
    Ok((input, original_bytes))
}

/// Reads the domain-package documents from a replay provision, leaving state
/// snapshot documents for the observation reader.
pub fn package_input_from_documents<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ModelPackageInput, ReadFailure<ModelRefusal>> {
    package_input(
        documents
            .into_iter()
            .filter(|bytes| fsl_semantics::model::observation::document_reference(bytes).is_none()),
        bounds,
        storage,
    )
}

/// Parses, validates, and converts one FCD-backed package document into the
/// neutral document consumed by FSL semantics.
#[implements("FR-260-AC-2", "FR-260-AC-6", "FR-506-AC-2")]
pub fn parse_document(
    bytes: &[u8],
    limits: IntakeLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ModelPackageDocument, ReadFailure<ModelRefusal>> {
    read_document(bytes, limits, bounds, storage).map_err(|failure| match failure {
        ReadFailure::Refused((summary, _)) => ReadFailure::Refused(summary),
        ReadFailure::Stopped(stop) => ReadFailure::Stopped(stop),
    })
}

/// Reads duplicate-free JSON into the existing neutral package value without
/// applying FCD schema or model-unit rules. The checker applies its own FSL
/// package reader to the returned value.
#[implements("FR-056-AC-13", "FR-056-AC-14")]
pub fn parse_neutral_document(bytes: &[u8]) -> Result<ModelPackageDocument, ModelRefusal> {
    fsl_semantics::model::intake::parse_neutral_document(bytes)
}

#[cfg(test)]
#[path = "neutral_adapter_tests.rs"]
mod neutral_adapter_tests;

/// Parses a package while retaining every typed reader refusal in reader order.
/// The FCD reader sorts diagnostics by their byte-ordered JSON pointers
/// (FR-056-AC-73). Diagnostics on a member with a duplicate identity remain
/// detail of that member's one conflicting-binding refusal (FR-056).
///
/// # Errors
/// Returns the nonempty reader refusal list, or one byte/collection-limit refusal.
#[implements("FR-056-AC-19", "FR-056-AC-73")]
pub fn parse_document_with_causes(
    bytes: &[u8],
    limits: IntakeLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ModelPackageDocument, ReadFailure<Refusals>> {
    read_document(bytes, limits, bounds, storage).map_err(|failure| match failure {
        ReadFailure::Refused((_, causes)) => ReadFailure::Refused(causes),
        ReadFailure::Stopped(stop) => ReadFailure::Stopped(stop),
    })
}

fn single_refusal(refusal: ModelRefusal) -> (ModelRefusal, Refusals) {
    (refusal.clone(), Refusals::new(refusal, Vec::new()))
}

/// A refusal with no further causes, or the caller's stop.
type DocumentFailure = ReadFailure<(ModelRefusal, Refusals)>;

fn refused(refusal: ModelRefusal) -> DocumentFailure {
    ReadFailure::Refused(single_refusal(refusal))
}

#[implements("FR-260-AC-2", "FR-260-AC-6", "FR-506-AC-2")]
fn read_document(
    bytes: &[u8],
    limits: IntakeLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ModelPackageDocument, DocumentFailure> {
    let actual = u64::try_from(bytes.len()).unwrap_or(u64::MAX);
    if actual > limits.input_bytes {
        return Err(refused(ModelRefusal {
            code: fsl_foundation::Code::ResourceExhausted,
            cause: ModelRefusalCause::IntakeLimitExceeded {
                limit: fsl_semantics::model::normalize::IntakeLimit::InputBytes,
                bound: limits.input_bytes,
                actual,
            },
            detail: format!(
                "package document is {actual} bytes; limit is {}",
                limits.input_bytes
            ),
        }));
    }
    let value = parse_and_validate(bytes, bounds, storage)?;
    let document = ModelPackageDocument::from_value(value);
    document
        .check_collection_maxima(limits.sequence_maximum)
        .map_err(refused)?;
    Ok(document)
}

/// Reads shared input buffers without copying them before parsing or compilation.
#[implements("NFR-141-AC-5", "NFR-141-AC-10", "NFR-141-AC-30")]
pub fn package_input_shared(
    documents: impl IntoIterator<Item = Arc<Vec<u8>>>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ModelPackageInput, ReadFailure<ModelRefusal>> {
    let mut input = ModelPackageInput::new();
    let context = ParserContext::new();
    for bytes in documents {
        bounds.poll().map_err(ReadFailure::Stopped)?;
        if model_unit::looks_like_model_unit(&context, bytes.as_slice()) {
            let compiled =
                model_unit::compile_model_unit_bytes(&context, bytes.as_slice(), bounds, storage)?;
            insert_compiled_document(&mut input, compiled, bounds, storage)?;
        } else {
            insert_document(&mut input, bytes.as_slice(), bounds, storage)?;
        }
    }
    Ok(input)
}

fn insert_compiled_document(
    input: &mut ModelPackageInput,
    compiled: CompiledModelUnit,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), ReadFailure<ModelRefusal>> {
    let document = parse_document(
        compiled.bytes(),
        IntakeLimits {
            input_bytes: u64::MAX,
            sequence_maximum: u32::MAX,
        },
        bounds,
        storage,
    )?;
    input
        .insert(
            compiled.identity().to_owned(),
            document,
            compiled.bytes().len() as u64,
        )
        .map_err(|_| {
            ReadFailure::Refused(ModelRefusal {
                code: fsl_foundation::Code::InvalidPackage,
                cause: ModelRefusalCause::ConflictingPackage {
                    identity: compiled.identity().to_owned(),
                },
                detail: format!(
                    "two supplied domain packages declare identity {:?}; one domain package is supplied per identity",
                    compiled.identity()
                ),
            })
        })
}

fn insert_document(
    input: &mut ModelPackageInput,
    bytes: &[u8],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<String, ReadFailure<ModelRefusal>> {
    let document = parse_document(
        bytes,
        IntakeLimits {
            input_bytes: u64::MAX,
            sequence_maximum: u32::MAX,
        },
        bounds,
        storage,
    )?;
    let identity = document
        .tree()
        .get("package")
        .and_then(|package| package.get("identity"))
        .and_then(serde_json::Value::as_str)
        .ok_or_else(|| refusal("package document has no package.identity"))?
        .to_owned();
    input
        .insert(identity.clone(), document, bytes.len() as u64)
        .map_err(|_| ModelRefusal {
            code: fsl_foundation::Code::InvalidPackage,
            cause: ModelRefusalCause::ConflictingPackage {
                identity: identity.clone(),
            },
            detail: format!("two supplied domain packages declare identity {identity:?}"),
        })?;
    Ok(identity)
}

fn refusal(detail: impl Into<String>) -> ModelRefusal {
    ModelRefusal {
        code: fsl_foundation::Code::InvalidModelBinding,
        cause: ModelRefusalCause::MalformedDeclaration,
        detail: detail.into(),
    }
}

#[implements(
    "FR-260-AC-2",
    "FR-056-AC-19",
    "FR-056-AC-13",
    "FR-056-AC-14",
    "FR-505-AC-1"
)]
#[implements("FSpec-FR-154-AC-10")]
fn parse_and_validate(
    bytes: &[u8],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<serde_json::Value, DocumentFailure> {
    let text = std::str::from_utf8(bytes).map_err(|error| refused(refusal(error.to_string())))?;
    let parsed = agent_ix_semantic_ir::json::parse_rejecting_duplicates_with(
        text,
        agent_ix_semantic_ir::json::ReadLimits {
            max_bytes: bytes.len(),
            max_depth: None,
        },
    )
    .map_err(|error| {
        match filament_canonical::read(bytes, u64::try_from(bytes.len()).unwrap_or(u64::MAX)) {
            Err(
                shared @ (filament_canonical::ReadError::NumberOutOfRange { .. }
                | filament_canonical::ReadError::Allocation { .. }
                | filament_canonical::ReadError::Limit(_)),
            ) => reader_refusal(shared, bytes.len()),
            _ => refusal(format!(
                "package document is malformed JSON at byte {}: {}",
                error.offset, error.message
            )),
        }
    })
    .map_err(refused)?;
    if let Some((pointer, inexact, lexeme)) = first_inexact_number(&parsed) {
        return Err(refused(noncanonical_number(pointer, inexact, lexeme)));
    }
    let envelope = agent_ix_semantic_ir::json::Json::Object(vec![("ir".to_owned(), parsed)]);
    let ir = envelope
        .get("ir")
        .expect("the validation envelope contains ir");

    let mut diagnostics: Vec<_> = agent_ix_semantic_ir::decide(&envelope)
        .diagnostics
        .into_iter()
        .filter(|diagnostic| diagnostic.severity == agent_ix_semantic_ir::diag::Severity::Error)
        .collect();
    let identity_overrides = repeated_parameter_identity_diagnostics(ir, &diagnostics);
    diagnostics.extend(identity_overrides);
    diagnostics.sort_by(|left, right| left.pointer.cmp(&right.pointer));
    if !diagnostics.is_empty() {
        if let Some(found) = repeated_rational_bound_refusals(ir, &diagnostics, bounds, storage) {
            return Err(match found {
                Ok(refusals) => ReadFailure::Refused(refusals),
                Err(stop) => ReadFailure::Stopped(stop),
            });
        }
        let causes = grouped_reader_refusals(&envelope, &diagnostics);
        let first = causes
            .iter()
            .next()
            .expect("reader rejection has an error diagnostic");
        let diagnostic_refusals: Vec<_> = diagnostics
            .iter()
            .map(|diagnostic| fcd_refusal(&envelope, diagnostic))
            .collect();
        let mut refusal = fcd_validation_refusal(&diagnostics);
        refusal.code = first.code;
        refusal.cause = first.cause.clone();
        refusal.detail = format!(
            "FCD validation refused package:\n{}",
            diagnostics
                .iter()
                .zip(&diagnostic_refusals)
                .map(|(diagnostic, refusal)| {
                    let message = &diagnostic.message;
                    let message = match &refusal.cause {
                        ModelRefusalCause::IntakeMissingDeclaration { reference, .. }
                            if reference != message =>
                        {
                            std::borrow::Cow::Owned(format!("{message} (reference: {reference})"))
                        }
                        _ => std::borrow::Cow::Borrowed(message.as_str()),
                    };
                    format!(
                        "{} at {} (owner {}): {} [{} / {}]",
                        diagnostic.code,
                        diagnostic.pointer,
                        diagnostic.owner,
                        message,
                        refusal.code.as_str(),
                        refusal.cause.as_str()
                    )
                })
                .collect::<Vec<_>>()
                .join("\n")
        );
        return Err(ReadFailure::Refused((refusal, causes)));
    }
    value_from_json(ir).map_err(|error| refused(refusal(error.to_string())))
}

/// Preserve FR-154-AC-14's duplicate-parameter precedence when FCD's
/// schema-first pass stops at a name diagnostic before emitting its
/// duplicate-identity rule. This returns only the missing collision
/// diagnostic; all FCD diagnostics remain in the shared grouping path.
#[implements("FSpec-FR-154-AC-14")]
fn repeated_parameter_identity_diagnostics(
    ir: &agent_ix_semantic_ir::json::Json,
    diagnostics: &[agent_ix_semantic_ir::diag::Located],
) -> Vec<agent_ix_semantic_ir::diag::Located> {
    use agent_ix_semantic_ir::json::Json;

    let Some(types) = ir.get("types").and_then(Json::as_array) else {
        return Vec::new();
    };
    let mut missing = Vec::new();
    for (type_index, type_value) in types.iter().enumerate() {
        let Some(operations) = type_value.get("operations").and_then(Json::as_array) else {
            continue;
        };
        for (operation_index, operation) in operations.iter().enumerate() {
            let Some(parameters) = operation.get("params").and_then(Json::as_array) else {
                continue;
            };
            let mut first = BTreeMap::<&str, usize>::new();
            let mut emitted = HashSet::<&str>::new();
            for (parameter_index, parameter) in parameters.iter().enumerate() {
                let Some(identity) = parameter.get("identity").and_then(Json::as_str) else {
                    continue;
                };
                let Some(first_index) = first.get(identity).copied() else {
                    first.insert(identity, parameter_index);
                    continue;
                };
                let name_schema_failed = (first_index..=parameter_index).any(|index| {
                    let name_pointer = format!(
                        "/ir/types/{type_index}/operations/{operation_index}/params/{index}/name"
                    );
                    diagnostics.iter().any(|diagnostic| {
                        diagnostic.code == agent_ix_semantic_ir::schema::SCHEMA_VIOLATION
                            && diagnostic.pointer == name_pointer
                    })
                });
                if emitted.contains(identity)
                    || diagnostics.iter().any(|diagnostic| {
                        diagnostic.code == agent_ix_semantic_ir::rules::DUPLICATE_IDENTITY
                            && diagnostic.owner == identity
                    })
                    || !name_schema_failed
                {
                    continue;
                }
                emitted.insert(identity);
                missing.push(agent_ix_semantic_ir::diag::Located {
                    pointer: format!(
                        "/ir/types/{type_index}/operations/{operation_index}/params/{parameter_index}/identity"
                    ),
                    code: agent_ix_semantic_ir::rules::DUPLICATE_IDENTITY,
                    severity: agent_ix_semantic_ir::diag::Severity::Error,
                    message: "a repeated parameter identity takes precedence over its name checks"
                        .to_owned(),
                    owner: identity.to_owned(),
                    blocking: true,
                    locus: parameter.get("origin").cloned(),
                });
            }
        }
    }
    missing
}

/// A repeated Rational bound can repeat its generated identity as well as its
/// keyword. Report the value-type checker's first defect per declaration, in
/// input order, when these repetitions account for every shared error.
/// Other identity collisions and schema defects retain the shared diagnosis.
#[implements("FR-505-AC-2", "FR-505-AC-8")]
#[ix_trace_rs::string_edge]
fn repeated_rational_bound_refusals(
    ir: &agent_ix_semantic_ir::json::Json,
    diagnostics: &[agent_ix_semantic_ir::diag::Located],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Option<Result<(ModelRefusal, Refusals), filament_exact::Stop>> {
    let position = |diagnostic: &agent_ix_semantic_ir::diag::Located| {
        if diagnostic.code != agent_ix_semantic_ir::rules::DUPLICATE_IDENTITY {
            return None;
        }
        let (owner, bound) = diagnostic
            .pointer
            .strip_prefix("/ir/types/")?
            .split_once("/constraints/")?;
        Some((
            owner.parse::<usize>().ok()?,
            bound.strip_suffix("/identity")?.parse::<usize>().ok()?,
        ))
    };
    let mut by_owner = BTreeMap::<usize, BTreeSet<usize>>::new();
    for diagnostic in diagnostics {
        let (owner, index) = position(diagnostic)?;
        by_owner.entry(owner).or_default().insert(index);
    }

    let package = ir.get("package")?.get("identity")?.as_str()?;
    let types = ir.get("types")?;
    let mut refusals = by_owner.into_iter().map(|(owner, positions)| {
        let definition = types.at(owner)?;
        // Core Data runs uniqueness only after the schema establishes the meaning.
        if definition.get("scalar")?.as_str()? != "rational" {
            return None;
        }
        let constraints = definition.get("constraints")?.as_array()?;
        if *positions.last()? >= constraints.len() {
            return None;
        }
        // Core Data reports each claim after the first. A cross-owner collision
        // therefore produces a diagnostic with no prior local claim somewhere.
        let mut seen = HashSet::new();
        let mut positions = positions.into_iter().peekable();
        for (index, bound) in constraints.iter().enumerate() {
            let keyword = bound.get("keyword")?.as_str()?;
            let identity = bound.get("identity")?.as_str()?;
            let repeated = !seen.insert((keyword, identity));
            if positions.next_if_eq(&index).is_some()
                && (!repeated
                    || !matches!(
                        keyword,
                        "minNumerator" | "maxNumerator" | "minDenominator" | "maxDenominator"
                    ))
            {
                return None;
            }
        }

        let node = definition.get("identity")?.as_str()?;
        let value = value_from_json(definition).ok()?;
        match fsl_semantics::model::intake::read_value_type(
            package,
            &value,
            node,
            &format!("$.types[{owner}]"),
            bounds,
            storage,
        ) {
            Err(ReadFailure::Refused(refusal)) => Some(Ok(refusal)),
            Err(ReadFailure::Stopped(stop)) => Some(Err(stop)),
            Ok(_) => None,
        }
    });
    let first = match refusals.next()?? {
        Ok(first) => first,
        Err(stop) => return Some(Err(stop)),
    };
    let mut rest = Vec::new();
    for item in refusals {
        match item? {
            Ok(refusal) => rest.push(refusal),
            Err(stop) => return Some(Err(stop)),
        }
    }
    Some(Ok((first.clone(), Refusals::new(first, rest))))
}

#[implements(
    "FR-056-AC-19",
    "FR-056-AC-73",
    "FSpec-FR-154-AC-10",
    "FSpec-FR-154-AC-14"
)]
fn grouped_reader_refusals(
    document: &agent_ix_semantic_ir::json::Json,
    diagnostics: &[agent_ix_semantic_ir::diag::Located],
) -> Refusals {
    let repeated_identities: HashSet<_> = diagnostics
        .iter()
        .filter(|diagnostic| diagnostic.code == agent_ix_semantic_ir::rules::DUPLICATE_IDENTITY)
        .map(|diagnostic| diagnostic.owner.as_str())
        .collect();
    let repeated_identity_name = |diagnostic: &agent_ix_semantic_ir::diag::Located| {
        let pointer = diagnostic.pointer.strip_suffix("/name")?;
        let tokens = pointer
            .strip_prefix("/ir/")?
            .split('/')
            .map(|token| token.replace("~1", "/").replace("~0", "~"))
            .collect::<Vec<_>>();
        let ir = document.get("ir").unwrap_or(document);
        value_at_tokens(ir, &tokens)
            .and_then(|parameter| parameter.get("identity"))
            .and_then(agent_ix_semantic_ir::json::Json::as_str)
    };
    // AC-14 suppresses the schema's malformed-name check for a repeated
    // identity. Keep semantic diagnostics at the same pointer (such as
    // DUPLICATE_PARAM) so the colliding entry retains its complete detail.
    let suppress_repeated_name = |diagnostic: &agent_ix_semantic_ir::diag::Located| {
        diagnostic.code == agent_ix_semantic_ir::schema::SCHEMA_VIOLATION
            && diagnostic.pointer.ends_with("/name")
            && (repeated_identities.contains(diagnostic.owner.as_str())
                || repeated_identity_name(diagnostic)
                    .is_some_and(|identity| repeated_identities.contains(identity)))
    };
    let parent = |pointer: &str| {
        pointer
            .rsplit_once('/')
            .map(|(member, _)| member.to_owned())
    };
    let entries = diagnostics.iter().filter_map(|diagnostic| {
        if suppress_repeated_name(diagnostic) {
            return None;
        }
        let conflicting_identity = diagnostics.iter().find(|candidate| {
            candidate.code == agent_ix_semantic_ir::rules::DUPLICATE_IDENTITY
                && parent(&candidate.pointer) == parent(&diagnostic.pointer)
        });
        if conflicting_identity.is_some()
            && diagnostic.code != agent_ix_semantic_ir::rules::DUPLICATE_IDENTITY
        {
            return None;
        }
        let mut refusal = fcd_refusal(document, diagnostic);
        if let Some(identity) = conflicting_identity {
            for detail in diagnostics.iter().filter(|detail| {
                detail.code != agent_ix_semantic_ir::rules::DUPLICATE_IDENTITY
                    && !suppress_repeated_name(detail)
                    && parent(&detail.pointer) == parent(&identity.pointer)
            }) {
                refusal.detail.push('\n');
                refusal
                    .detail
                    .push_str(&fcd_refusal(document, detail).detail);
            }
        }
        Some(refusal)
    });
    let entries: Vec<_> = entries.collect();
    let order = declaration_report_order(&entries);
    let mut slots: Vec<_> = entries.into_iter().map(Some).collect();
    let mut ordered = order
        .into_iter()
        .map(|position| slots[position].take().expect("each position is taken once"));
    let first = ordered
        .next()
        .expect("reader rejection has an error diagnostic");
    Refusals::new(first, ordered.collect())
}

/// The rank of a declaration refusal kind in FSpec FR-154's "Declaration
/// refusals" table: within one node every failing check reports in table
/// order, so a malformed declaration (the form rows) reports before a
/// reference naming no node (`missing-name`), that before two nodes sharing
/// one identity (`conflicting-binding`), and that before a multiplicity with
/// `lower > upper` (`unpreserved-model-meaning`, the table's last row). A
/// repeated identity suppresses schema name diagnostics for every member that
/// carries that identity, as FR-154-AC-14 requires; other reader diagnostics
/// on that name path remain attached to the conflicting-binding entry.
/// FR-154-AC-10 states this order for a relationship declaration: malformed
/// declaration, unresolved end type, duplicate identity, reversed
/// multiplicity. [`fcd_refusal`] maps every reader diagnostic to one of these
/// four kinds. Other refusal kinds rank last until explicitly ordered.
#[implements("FSpec-FR-154-AC-10")]
fn declaration_refusal_rank(cause: &ModelRefusalCause) -> u8 {
    match cause {
        ModelRefusalCause::IntakeMalformedDeclaration { .. } => 0,
        ModelRefusalCause::IntakeMissingDeclaration { .. } => 1,
        ModelRefusalCause::ConflictingBinding { .. } => 2,
        ModelRefusalCause::UnpreservedModelMeaning { .. } => 3,
        _ => u8::MAX,
    }
}

/// The node a declaration refusal names, when it names one.
fn declaration_refusal_node(refusal: &ModelRefusal) -> Option<&str> {
    match &refusal.cause {
        ModelRefusalCause::IntakeMalformedDeclaration { node, .. }
        | ModelRefusalCause::IntakeMissingDeclaration { node, .. }
        | ModelRefusalCause::UnpreservedModelMeaning { node, .. } => Some(node),
        ModelRefusalCause::ConflictingBinding { key, .. } => Some(&key.node),
        _ => None,
    }
}

/// The positions of `refusals` (in reader order) in intake report order:
/// nodes stay at the first FCD diagnostic's byte-sorted pointer position
/// (FR-056-AC-5, FR-056-AC-73), then refusals within one node follow
/// [`declaration_refusal_rank`], with ties retaining reader order. A refusal
/// that names no node is a node of its own.
#[implements("FSpec-FR-154-AC-10", "FR-056-AC-5")]
fn declaration_report_order(refusals: &[ModelRefusal]) -> Vec<usize> {
    let mut first_position = BTreeMap::new();
    let mut order: Vec<_> = refusals
        .iter()
        .enumerate()
        .map(|(position, refusal)| {
            let node_position = match declaration_refusal_node(refusal) {
                Some(node) => *first_position.entry(node).or_insert(position),
                None => position,
            };
            let rank = declaration_refusal_rank(&refusal.cause);
            (node_position, rank, position)
        })
        .collect();
    order.sort_unstable();
    order.into_iter().map(|(_, _, position)| position).collect()
}

/// Inspect the producer tree in source order before schema validation or
/// serde conversion. A non-finite double is a reader fault and precedes a
/// finite but inexact number found earlier in the document.
#[implements("FR-056-AC-13", "FR-056-AC-14")]
fn first_inexact_number(
    root: &agent_ix_semantic_ir::json::Json,
) -> Option<(
    fsl_foundation::diagnostic::JsonPointer,
    fsl_semantics::model::refusal::Inexact,
    &str,
)> {
    use agent_ix_semantic_ir::json::Json;
    use fsl_foundation::diagnostic::JsonPointer;
    enum Step<'a> {
        Member(&'a str),
        Element(usize),
    }
    enum Children<'a> {
        Items(std::iter::Enumerate<std::slice::Iter<'a, Json>>),
        Members(std::slice::Iter<'a, (String, Json)>),
    }
    let mut first = None;
    let mut open: Vec<(Option<Step<'_>>, Children<'_>)> = Vec::new();
    let mut next = Some((None, root));
    loop {
        if let Some((step, value)) = next.take() {
            match value {
                Json::Number(lexeme) => {
                    if let Some(inexact) =
                        fsl_semantics::model::intake::number_lexeme_inexactness(lexeme)
                    {
                        let pointer = open
                            .iter()
                            .filter_map(|(step, _)| step.as_ref())
                            .chain(step.as_ref())
                            .fold(JsonPointer::root(), |pointer, step| match step {
                                Step::Member(name) => pointer.key(name),
                                Step::Element(index) => pointer.key(&index.to_string()),
                            });
                        let issue = (pointer, inexact, lexeme.as_str());
                        if !lexeme.parse::<f64>().is_ok_and(f64::is_finite) {
                            return Some(issue);
                        }
                        if first.is_none() {
                            first = Some(issue);
                        }
                    }
                }
                Json::Array(items) => open.push((step, Children::Items(items.iter().enumerate()))),
                Json::Object(members) => open.push((step, Children::Members(members.iter()))),
                Json::Null | Json::Bool(_) | Json::Str(_) => {}
            }
        }
        let Some((_, children)) = open.last_mut() else {
            return first;
        };
        let child = match children {
            Children::Items(items) => items
                .next()
                .map(|(index, item)| (Step::Element(index), item)),
            Children::Members(members) => members
                .next()
                .map(|(name, value)| (Step::Member(name), value)),
        };
        match child {
            Some((step, value)) => next = Some((Some(step), value)),
            None => {
                open.pop();
            }
        }
    }
}

#[implements("FR-056-AC-13", "FR-056-AC-14")]
fn noncanonical_number(
    document_pointer: fsl_foundation::diagnostic::JsonPointer,
    inexact: fsl_semantics::model::refusal::Inexact,
    lexeme: &str,
) -> ModelRefusal {
    ModelRefusal {
        code: fsl_foundation::Code::NoncanonicalWire,
        detail: format!(
            "package document number {lexeme} at {:?} has no exact RFC 8785 spelling",
            document_pointer.as_str()
        ),
        cause: ModelRefusalCause::NoncanonicalNumber {
            inexact,
            document_pointer,
        },
    }
}

#[implements("FR-056-AC-13", "FR-056-AC-14")]
fn reader_refusal(error: filament_canonical::ReadError, actual: usize) -> ModelRefusal {
    use filament_canonical::ReadError;
    use fsl_semantics::model::refusal::Inexact;
    match error {
        ReadError::NumberOutOfRange {
            pointer, lexeme, ..
        } => match pointer.parse() {
            Ok(pointer) => noncanonical_number(
                pointer,
                fsl_semantics::model::intake::number_lexeme_inexactness(&lexeme)
                    .unwrap_or(Inexact::Number),
                &lexeme,
            ),
            Err(_) => refusal(format!(
                "package number has an invalid reader pointer: {pointer}"
            )),
        },
        ReadError::Allocation { requested } => ModelRefusal {
            code: fsl_foundation::Code::ResourceExhausted,
            cause: ModelRefusalCause::AllocationFailed { requested },
            detail: format!("package document read could not allocate {requested} bytes"),
        },
        ReadError::Limit(limit) => ModelRefusal {
            code: fsl_foundation::Code::ResourceExhausted,
            cause: ModelRefusalCause::IntakeLimitExceeded {
                limit: fsl_semantics::model::normalize::IntakeLimit::InputBytes,
                bound: u64::try_from(actual).unwrap_or(u64::MAX),
                actual: limit.required,
            },
            detail: "package document read exceeded its input byte bound".to_owned(),
        },
        other => refusal(format!("package document could not be read: {other}")),
    }
}

/// Retains every blocking FCD diagnostic while mapping the first refusal to
/// FR-154's typed malformed-declaration payload at the byte intake boundary.
#[implements("FR-260-AC-6")]
fn fcd_validation_refusal(diagnostics: &[agent_ix_semantic_ir::diag::Located]) -> ModelRefusal {
    let first = diagnostics
        .iter()
        .find(|diagnostic| diagnostic.severity == agent_ix_semantic_ir::diag::Severity::Error)
        .expect("FCD validation refusal has at least one error diagnostic");
    let (artifact, span) = located_span(first);
    let node = if first.owner.is_empty() {
        "$".to_owned()
    } else {
        first.owner.clone()
    };
    let member = fcd_member_path(&first.pointer);
    let detail = diagnostics
        .iter()
        .map(|diagnostic| format!("{diagnostic:?}"))
        .collect::<Vec<_>>()
        .join("\n");
    ModelRefusal {
        code: fsl_foundation::Code::InvalidModelBinding,
        cause: ModelRefusalCause::IntakeMalformedDeclaration {
            node,
            artifact,
            span,
            member,
        },
        detail: format!("FCD validation refused package:\n{detail}"),
    }
}

fn fcd_member_path(pointer: &str) -> fsl_semantics::model::normalize::MemberPath {
    let pointer = pointer.strip_prefix("/ir").unwrap_or(pointer);
    let mut path = String::from("$");
    for segment in pointer.split('/').filter(|segment| !segment.is_empty()) {
        let decoded = segment.replace("~1", "/").replace("~0", "~");
        if let Ok(index) = decoded.parse::<usize>() {
            path.push_str(&format!("[{index}]"));
        } else {
            path.push('.');
            path.push_str(&decoded);
        }
    }
    fsl_semantics::model::normalize::MemberPath::from_document_location(&path)
}

#[implements("FR-056-AC-33", "FR-105-AC-21")]
fn located_span(
    diagnostic: &agent_ix_semantic_ir::diag::Located,
) -> (Option<String>, Option<fsl_foundation::SourceCoordinates>) {
    let Some(source) = &diagnostic.locus else {
        return (None, None);
    };
    let artifact = source
        .get("sourceIdentity")
        .and_then(agent_ix_semantic_ir::json::Json::as_str)
        .map(str::to_owned);
    let coordinate = |name| {
        let integer = source.get(name)?.as_i64()?;
        let Ok(value) = u64::try_from(integer) else {
            return None;
        };
        core::num::NonZeroU64::new(value)
    };
    let point = |line, column| {
        Some(fsl_foundation::SourcePoint {
            line: coordinate(line)?,
            column: coordinate(column)?,
        })
    };
    let span = point("startLine", "startColumn").map(|start| fsl_foundation::SourceCoordinates {
        start,
        end: point("endLine", "endColumn").unwrap_or(start),
    });
    (artifact, span)
}

#[implements(
    "FR-056-AC-19",
    "FR-056-AC-5",
    "FR-056-AC-30",
    "FR-260-AC-6",
    "FR-512-AC-4",
    "FR-512-AC-7",
    "FR-710-AC-4"
)]
#[implements("FSpec-FR-154-AC-41", "FSpec-FR-154-AC-10")]
#[ix_trace_rs::string_edge]
#[implements("FR-056-AC-65")]
fn fcd_refusal(
    document: &agent_ix_semantic_ir::json::Json,
    diagnostic: &agent_ix_semantic_ir::diag::Located,
) -> ModelRefusal {
    use fsl_semantics::model::refusal::MemberPath;

    let semantic = (diagnostic.code == agent_ix_semantic_ir::rules::CONSTRAINT_NOT_APPLICABLE)
        .then(|| agent_ix_semantic_ir::rules::Document::read(document))
        .flatten();
    let document = if diagnostic.pointer.starts_with("/ir/") {
        document.get("ir").unwrap_or(document)
    } else {
        document
    };
    let package = document
        .get("package")
        .and_then(|package| package.get("identity"))
        .and_then(agent_ix_semantic_ir::json::Json::as_str)
        .unwrap_or("unknown-package")
        .to_owned();
    let tokens = diagnostic
        .pointer
        .strip_prefix("/ir/")
        .map(|pointer| {
            pointer
                .split('/')
                .map(|token| token.replace("~1", "/").replace("~0", "~"))
                .collect::<Vec<_>>()
        })
        .unwrap_or_default();
    let (node, reference, origin) = fcd_diagnostic_context(document, &tokens);
    let location = document_location(&tokens);
    let member_location = if diagnostic.code == agent_ix_semantic_ir::rules::INVALID_MULTIPLICITY {
        location.strip_suffix(".upper").unwrap_or(&location)
    } else {
        &location
    };
    let member = MemberPath::from_document_location(member_location);
    let existing_redefinition = diagnostic.code == "agent-ix.semantic-ir.UNRESOLVED_FEATURE_REF"
        && tokens.last().is_some_and(|member| member == "redefines")
        && reference
            .as_deref()
            .is_some_and(|reference| model_member_exists(document, reference));
    let unresolved_reference =
        matches!(
            diagnostic.code,
            "agent-ix.semantic-ir.UNRESOLVED_DIMENSION_REF"
                | "agent-ix.semantic-ir.UNRESOLVED_UNIT_REF"
                | "agent-ix.semantic-ir.UNRESOLVED_FEATURE_REF"
                | agent_ix_semantic_ir::constructs::UNRESOLVED_CONSTRUCT_REF
                | agent_ix_semantic_ir::rules::DANGLING_CLAUSE_REF
                | agent_ix_semantic_ir::rules::UNRESOLVED_OPTION_INNER
        ) || (matches!(
            diagnostic.code,
            agent_ix_semantic_ir::rules::UNRESOLVED_TYPE_REF
                | agent_ix_semantic_ir::rules::UNRESOLVED_RELATIONSHIP_TARGET
        ) && package_type_is_absent(document, &package, reference.as_deref()));
    let unresolved_reference = unresolved_reference && !existing_redefinition;

    let (code, cause) = if diagnostic.code == "agent-ix.semantic-ir.DUPLICATE_IDENTITY" {
        // FR-056/FR-512 locate a repeated member at the declaration's
        // second array entry. FCD's diagnostic still names its identity leaf.
        let member = match tokens.as_slice() {
            [.., collection, index, identity]
                if matches!(
                    collection.as_str(),
                    "fields" | "operations" | "params" | "variants"
                ) && index.parse::<usize>().is_ok()
                    && identity == "identity" =>
            {
                MemberPath::from_document_location(
                    location.strip_suffix(".identity").unwrap_or(&location),
                )
            }
            _ => member,
        };
        (
            fsl_foundation::Code::InvalidModelBinding,
            ModelRefusalCause::ConflictingBinding {
                key: filament_checked::key::DeclarationKey {
                    package,
                    node: node.unwrap_or_else(|| diagnostic.owner.clone()),
                },
                member: Some(member),
            },
        )
    } else if diagnostic.code == agent_ix_semantic_ir::rules::INVALID_MULTIPLICITY {
        // FR-154 "A multiplicity has `lower > upper`": the declaration is
        // well formed but its meaning cannot be preserved (FR-154-AC-10).
        let (artifact, span) = located_span(diagnostic);
        (
            fsl_foundation::Code::InvalidModelBinding,
            ModelRefusalCause::UnpreservedModelMeaning {
                node: node.unwrap_or_else(|| diagnostic.owner.clone()),
                artifact,
                span,
                member,
            },
        )
    } else if unresolved_reference {
        (
            fsl_foundation::Code::MissingDeclaration,
            ModelRefusalCause::IntakeMissingDeclaration {
                node: node.unwrap_or_else(|| diagnostic.owner.clone()),
                reference: reference.unwrap_or_else(|| diagnostic.message.clone()),
                origin: origin.unwrap_or(serde_json::Value::Null),
                path: diagnostic
                    .pointer
                    .strip_prefix("/ir")
                    .unwrap_or(&diagnostic.pointer)
                    .parse()
                    .unwrap_or_else(|_| fsl_foundation::diagnostic::JsonPointer::root()),
                member,
            },
        )
    } else if semantic.as_ref().is_some_and(|semantic| {
        value_at_tokens(document, &tokens)
            .and_then(|constraint| constraint.get("appliesTo"))
            .and_then(agent_ix_semantic_ir::json::Json::as_str)
            .and_then(|subject| semantic.resolve(subject))
            .is_some_and(|resolved| {
                matches!(resolved,
                agent_ix_semantic_ir::rules::Resolved::Node(node)
                    if node.get("kind").and_then(agent_ix_semantic_ir::json::Json::as_str)
                        == Some("option"))
            })
    }) {
        let (artifact, span) = located_span(diagnostic);
        (
            fsl_foundation::Code::InvalidModelBinding,
            ModelRefusalCause::IntakeMalformedDeclaration {
                node: node.unwrap_or_else(|| diagnostic.owner.clone()),
                artifact,
                span,
                member: member.name("appliesTo"),
            },
        )
    } else if let Some(cause) = parameter_presence_cause(document, &tokens, diagnostic) {
        (fsl_foundation::Code::InvalidModelBinding, cause)
    } else {
        let located = fcd_validation_refusal(std::slice::from_ref(diagnostic));
        (located.code, located.cause)
    };

    ModelRefusal {
        code,
        cause,
        detail: format!(
            "{} at {}: {}",
            diagnostic.code, diagnostic.pointer, diagnostic.message
        ),
    }
}

/// A parameter presence failure belongs to its operation's authored locus.
#[implements("FR-056-AC-65")]
#[ix_trace_rs::string_edge]
fn parameter_presence_cause(
    document: &agent_ix_semantic_ir::json::Json,
    tokens: &[String],
    diagnostic: &agent_ix_semantic_ir::diag::Located,
) -> Option<ModelRefusalCause> {
    use fsl_semantics::model::refusal::{MemberPath, MemberRoot};
    let [types, _, operations, _, params, index, rest @ ..] = tokens else {
        return None;
    };
    if types != "types" || operations != "operations" || params != "params" {
        return None;
    }
    let parameter = value_at_tokens(document, &tokens[..6])?;
    parameter.as_object()?;
    // A container pointer may name an earlier binding defect. Presence is
    // interpreted only after the parameter's binding prerequisites exist.
    let at_presence = matches!(rest, [presence] if presence == "presence")
        || (rest.is_empty()
            && parameter.get("presence").is_none()
            && ["identity", "name", "typeRef"]
                .iter()
                .all(|member| parameter.get(member).is_some()));
    if !at_presence {
        return None;
    }
    let operation = value_at_tokens(document, &tokens[..4])?;
    let mut located = diagnostic.clone();
    located.locus = operation
        .get("origin")
        .and_then(|origin| origin.get("source"))
        .cloned();
    let (artifact, span) = located_span(&located);
    Some(ModelRefusalCause::IntakeMalformedDeclaration {
        node: operation.get("identity")?.as_str()?.to_owned(),
        artifact,
        span,
        member: MemberPath::new(MemberRoot::Operation)
            .name("params")
            .index(index.parse::<usize>().ok()?)
            .name("presence"),
    })
}

#[implements("FR-056-AC-5", "FR-056-AC-19")]
#[ix_trace_rs::string_edge]
fn package_type_is_absent(
    document: &agent_ix_semantic_ir::json::Json,
    package: &str,
    reference: Option<&str>,
) -> bool {
    use agent_ix_semantic_ir::json::Json;
    let Some(reference) = reference.filter(|reference| {
        fsl_semantics::model::intake::type_identity_segment(package, reference).is_some()
    }) else {
        return false;
    };
    let Some(types) = document.get("types").and_then(Json::as_array) else {
        return false;
    };
    !types
        .iter()
        .any(|node| node.get("identity").and_then(Json::as_str) == Some(reference))
}

#[implements("FR-710-AC-4")]
fn model_member_exists(document: &agent_ix_semantic_ir::json::Json, identity: &str) -> bool {
    use agent_ix_semantic_ir::json::Json;

    let Some(Json::Array(types)) = document.get("types") else {
        return false;
    };
    types.iter().any(|owner| {
        ["fields", "operations"].into_iter().any(|collection| {
            let Some(Json::Array(members)) = owner.get(collection) else {
                return false;
            };
            members
                .iter()
                .any(|member| member.get("identity").and_then(Json::as_str) == Some(identity))
        })
    })
}

fn fcd_diagnostic_context(
    document: &agent_ix_semantic_ir::json::Json,
    tokens: &[String],
) -> (Option<String>, Option<String>, Option<serde_json::Value>) {
    use agent_ix_semantic_ir::json::Json;

    let node = (0..tokens.len()).rev().find_map(|length| {
        value_at_tokens(document, &tokens[..length])
            .filter(|candidate| candidate.get("identity").is_some())
    });
    let identity = node
        .and_then(|node| node.get("identity"))
        .and_then(Json::as_str)
        .map(str::to_owned);
    let reference = value_at_tokens(document, tokens)
        .and_then(Json::as_str)
        .map(str::to_owned);
    let origin = node
        .and_then(|node| node.get("origin"))
        .and_then(|origin| value_from_json(origin).ok());
    (identity, reference, origin)
}

fn value_at_tokens<'a>(
    root: &'a agent_ix_semantic_ir::json::Json,
    tokens: &[String],
) -> Option<&'a agent_ix_semantic_ir::json::Json> {
    use agent_ix_semantic_ir::json::Json;

    tokens.iter().try_fold(root, |value, token| match value {
        Json::Object(_) => value.get(token),
        Json::Array(items) => items.get(token.parse::<usize>().ok()?),
        _ => None,
    })
}

fn document_location(tokens: &[String]) -> String {
    let mut location = String::from("$");
    for token in tokens {
        if token.bytes().all(|byte| byte.is_ascii_digit()) {
            location.push('[');
            location.push_str(token);
            location.push(']');
        } else {
            location.push('.');
            location.push_str(token);
        }
    }
    location
}

/// Why a read package document has no `serde_json` value.
#[derive(Debug, thiserror::Error)]
enum ValueTreeError {
    #[error("package number {lexeme} has no serde_json representation")]
    Number { lexeme: String },
    #[error("package document has no root value")]
    NoRoot,
}

#[implements("FR-260-AC-5")]
fn value_from_json(
    root: &agent_ix_semantic_ir::json::Json,
) -> Result<serde_json::Value, ValueTreeError> {
    use agent_ix_semantic_ir::json::Json;

    enum Work<'a> {
        Visit(&'a Json),
        Array(usize),
        Object(&'a [(String, Json)]),
    }
    let mut work = vec![Work::Visit(root)];
    let mut values = Vec::<serde_json::Value>::new();
    while let Some(item) = work.pop() {
        match item {
            Work::Visit(Json::Null) => values.push(serde_json::Value::Null),
            Work::Visit(Json::Bool(value)) => values.push(serde_json::Value::Bool(*value)),
            Work::Visit(Json::Str(value)) => values.push(serde_json::Value::String(value.clone())),
            Work::Visit(Json::Number(lexeme)) => {
                let number = lexeme.parse::<serde_json::Number>().ok();
                let Some(number) = number else {
                    return Err(ValueTreeError::Number {
                        lexeme: lexeme.clone(),
                    });
                };
                values.push(serde_json::Value::Number(number));
            }
            Work::Visit(Json::Array(items)) => {
                work.push(Work::Array(items.len()));
                work.extend(items.iter().rev().map(Work::Visit));
            }
            Work::Visit(Json::Object(members)) => {
                work.push(Work::Object(members));
                work.extend(members.iter().rev().map(|(_, value)| Work::Visit(value)));
            }
            Work::Array(length) => {
                let children = values.split_off(values.len() - length);
                values.push(serde_json::Value::Array(children));
            }
            Work::Object(members) => {
                let children = values.split_off(values.len() - members.len());
                let mut object = serde_json::Map::new();
                for ((key, _), value) in members.iter().zip(children) {
                    object.insert(key.clone(), value);
                }
                values.push(serde_json::Value::Object(object));
            }
        }
    }
    values.pop().ok_or(ValueTreeError::NoRoot)
}

#[cfg(test)]
mod conversion_tests {
    use super::{fcd_refusal, value_from_json, ReadFailure};
    use fsl_semantics::model::normalize::ModelRefusalCause;
    use ix_trace_rs::trace;

    fn test_limits() -> (filament_exact::Bounds, filament_exact::StorageBudget) {
        let values = filament_exact::ValueLimits {
            integer_bits: 1 << 16,
            decimal_digits: 1 << 16,
            scale_expansion: 1 << 16,
            text_input_bytes: 1 << 16,
            text_scalars: 1 << 16,
            normalized_scalars: 1 << 16,
            unit_edges: 1 << 16,
            value_occurrences: 1 << 16,
        };
        (
            filament_exact::Bounds::new(values, filament_exact::Cancel::new()),
            filament_exact::StorageBudget::new(filament_exact::StorageClass::Workspace, 1 << 34),
        )
    }

    /// The refusal of a failure; a stop under the generous test limits is a
    /// test failure.
    fn refusal_of<R>(failure: ReadFailure<R>) -> R {
        match failure {
            ReadFailure::Refused(refusal) => refusal,
            ReadFailure::Stopped(stop) => panic!("the generous limits stopped intake: {stop:?}"),
        }
    }

    #[trace("FR-517-AC-2")]
    #[test]
    fn package_intake_retains_original_bytes_by_the_shared_identity() {
        let fixture = include_bytes!("../../tests/fixtures/spine-model.semantic-ir.json");
        let mut bytes = b" \n".to_vec();
        bytes.extend_from_slice(fixture);
        let (bounds, storage) = test_limits();
        let (documents, original_bytes) =
            super::package_input_with_original_bytes([bytes.as_slice()], &bounds, &storage)
                .expect("the package document admits");

        assert!(documents.get("acme/orders").is_some());
        assert_eq!(
            original_bytes.get("acme/orders"),
            Some(&bytes),
            "retained bytes are exact and are keyed by the identity intake extracted"
        );
    }

    #[trace("FR-056-AC-19", "FR-506-AC-2")]
    #[test]
    fn reader_cause_lists_preserve_valid_documents_and_single_failures() {
        let bytes = include_bytes!("../../tests/fixtures/spine-model.semantic-ir.json");
        let limits = super::IntakeLimits::default();
        let (bounds, storage) = test_limits();
        let document = super::parse_document_with_causes(bytes, limits, &bounds, &storage)
            .expect("the complete model document admits");
        assert_eq!(
            document.tree(),
            &serde_json::from_slice::<serde_json::Value>(bytes).unwrap()
        );

        for (input, limits) in [
            (b"{".as_slice(), limits),
            (bytes.as_slice(), limits.with_input_bytes(1)),
            (bytes.as_slice(), limits.with_sequence_maximum(0)),
        ] {
            let summary = refusal_of(
                super::parse_document(input, limits, &bounds, &storage)
                    .expect_err("the input refuses"),
            );
            let causes = refusal_of(
                super::parse_document_with_causes(input, limits, &bounds, &storage)
                    .expect_err("the same input refuses through the ordered API"),
            );
            assert_eq!(causes.iter().collect::<Vec<_>>(), vec![&summary]);
        }
    }

    fn parsed(text: &str) -> agent_ix_semantic_ir::json::Json {
        agent_ix_semantic_ir::json::parse_rejecting_duplicates_with(
            text,
            agent_ix_semantic_ir::json::ReadLimits {
                max_bytes: text.len(),
                max_depth: None,
            },
        )
        .expect("the fixture is valid JSON")
    }

    #[trace("FR-056-AC-19")]
    #[test]
    fn unresolved_fcd_reference_keeps_the_fr_154_missing_declaration_mapping() {
        let document = parsed(
            r#"{"package":{"identity":"test/package"},"units":[{"identity":"ix://test/package/Unit","target":"ix://test/package/Missing","origin":{"generated":{"generatorIdentity":"ix://test/generator","generatorVersion":"1.0.0","inputIdentities":[]}}}]}"#,
        );
        let diagnostic = agent_ix_semantic_ir::diag::Located {
            pointer: "/ir/units/0/target".to_owned(),
            code: "agent-ix.semantic-ir.UNRESOLVED_UNIT_REF",
            severity: agent_ix_semantic_ir::diag::Severity::Error,
            message: "the unit target is absent".to_owned(),
            owner: "ix://test/package/Unit".to_owned(),
            blocking: true,
            locus: None,
        };

        let refusal = fcd_refusal(&document, &diagnostic);

        assert_eq!(refusal.code, fsl_foundation::Code::MissingDeclaration);
        assert!(matches!(
            refusal.cause,
            ModelRefusalCause::IntakeMissingDeclaration {
                ref node,
                ref reference,
                ref path,
                ..
            } if node == "ix://test/package/Unit"
                && reference == "ix://test/package/Missing"
                && path.as_str() == "/units/0/target"
        ));
    }

    #[trace("FR-056-AC-19")]
    #[test]
    fn duplicate_fcd_identity_keeps_the_fr_512_conflicting_binding_mapping() {
        let document = parsed(
            r#"{"package":{"identity":"test/package"},"types":[{"identity":"ix://test/package/Widget"},{"identity":"ix://test/package/Widget"}]}"#,
        );
        let diagnostic = agent_ix_semantic_ir::diag::Located {
            pointer: "/ir/types/1/identity".to_owned(),
            code: "agent-ix.semantic-ir.DUPLICATE_IDENTITY",
            severity: agent_ix_semantic_ir::diag::Severity::Error,
            message: "the identity is already declared".to_owned(),
            owner: "ix://test/package/Widget".to_owned(),
            blocking: true,
            locus: None,
        };

        let refusal = fcd_refusal(&document, &diagnostic);

        assert_eq!(refusal.code, fsl_foundation::Code::InvalidModelBinding);
        assert!(matches!(
            refusal.cause,
            ModelRefusalCause::ConflictingBinding {
                key,
                member: Some(_)
            } if key.package == "test/package" && key.node == "ix://test/package/Widget"
        ));
    }

    #[trace("TC-730", "FR-260-AC-5")]
    #[test]
    fn adapter_converts_a_hundred_thousand_deep_reader_tree_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let depth = 100_000;
                let text = format!("{}null{}", "[".repeat(depth), "]".repeat(depth));
                let reader_tree = parsed(&text);
                let value = value_from_json(&reader_tree).expect("the value converts");
                let mut nested = &value;
                for _ in 0..depth {
                    nested = nested
                        .as_array()
                        .and_then(|items| items.first())
                        .expect("the nested array is present at each level");
                }
                assert_eq!(nested, &serde_json::Value::Null);
                filament_canonical::drop_value(value);
            })
            .expect("the test thread starts")
            .join()
            .expect("the adapter conversion does not overflow the stack");
    }

    #[trace("TC-730", "FR-260-AC-5")]
    #[test]
    fn shallow_reader_tree_preserves_serde_value_semantics() {
        let text = r#"{"a":[1,2.50,"x\\n",null,true,[],{}],"b":{"c":[[false]]},"z":0}"#;
        let expected = serde_json::from_str::<serde_json::Value>(text).unwrap();
        assert_eq!(value_from_json(&parsed(text)).unwrap(), expected);
    }

    // Pointers that name an identified member (`/types/0/operations/0`,
    // `.../params/0`, `/types/0/relationships`) resolve to the enclosing type
    // today, and no test asserts "member resolves to member" any more. This
    // test pins only the pointer-to-member-path spelling.
    #[trace("FR-056-AC-19", "FR-260-AC-6")]
    #[test]
    fn a_semantic_ir_pointer_maps_to_its_member_path() {
        for (pointer, spelling) in [
            ("/ir/types/3/fields/0", "TypeDefinition.fields[0]"),
            (
                "/ir/populations/1/members/0",
                "PopulationDefinition.members[0]",
            ),
            ("/ir/package/identity", "$.package.identity"),
            ("/ir/unmapped", "$.unmapped"),
            ("/ir", "$"),
            ("", "$"),
            (
                "/ir/types/3/identityFields",
                "TypeDefinition.identityFields",
            ),
            ("/ir/constructs/2/kind/name", "constructs[].kind.name"),
            ("/ir/types/3/operations/1/pre/0", "Operation.pre[0]"),
            (
                "/ir/types/3/operations/1/post/2/text",
                "Operation.post[2].text",
            ),
            (
                "/ir/types/3/operations/1/params/0",
                "TypeDefinition.operations[1].params[0]",
            ),
        ] {
            assert_eq!(
                super::fcd_member_path(pointer),
                spelling.parse().expect("a well-formed member path"),
                "{pointer}"
            );
        }
    }

    #[trace("FR-056-AC-19")]
    #[test]
    fn a_member_pointer_resolves_to_the_deepest_identified_node() {
        let document = parsed(
            r#"{"types":[{"identity":"ix://acme/orders/T","fields":[{"identity":"ix://acme/orders/T/f"}],"operations":[{"identity":"ix://acme/orders/T/op","params":[{"identity":"ix://acme/orders/T/op/p"}]}]}]}"#,
        );
        let owner = |path: &str| {
            let tokens: Vec<String> = path.split('/').map(str::to_owned).collect();
            super::fcd_diagnostic_context(&document, &tokens).0
        };
        assert_eq!(
            owner("types/0/fields/0/typeRef").as_deref(),
            Some("ix://acme/orders/T/f")
        );
        assert_eq!(
            owner("types/0/operations/0/params/0/typeRef").as_deref(),
            Some("ix://acme/orders/T/op/p")
        );
        assert_eq!(
            owner("types/0/operations").as_deref(),
            Some("ix://acme/orders/T")
        );
    }
}

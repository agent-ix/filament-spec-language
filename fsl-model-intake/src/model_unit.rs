// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-710: compile an FSL model unit to its FR-154 domain-package document.
#![expect(
    clippy::result_large_err,
    reason = "typed ModelRefusal preserves declaration-key context without allocating on each refusal"
)]

use fsl_forms::cst::{
    self, CompleteCause, CompleteCode, CompleteDiagnostic, FormsSource, ParserContext,
};
use fsl_foundation::diagnostic::{Code, Diagnostic};
use fsl_foundation::{Phase, Source, SourceIdentity, Span};
use ix_trace_rs::implements;
use serde_json::{json, Value};

use agent_ix_extraction_frontend::identity::PackageIdentity;
use filament_exact::{Bounds, Stop, StorageBudget};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::intake::ReadFailure;
use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};

mod compile;
mod systems;

/// Why a model unit did not compile: the diagnostics it earned, or the
/// caller's stop.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CompileFailure<D = CompleteDiagnostic> {
    /// The unit is not a valid model unit.
    Diagnostics(Vec<D>),
    /// The caller's bounds, cancellation or storage stopped compilation.
    Stopped(Stop),
}

impl<D> From<Vec<D>> for CompileFailure<D> {
    fn from(diagnostics: Vec<D>) -> Self {
        Self::Diagnostics(diagnostics)
    }
}

impl<D> From<Stop> for CompileFailure<D> {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// A model unit compiled to the Semantic IR document FR-154 admits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CompiledModelUnit {
    identity: String,
    bytes: Vec<u8>,
}

/// Whether bytes begin with an FSL model-unit header and `domain` selection.
#[ix_trace_rs::string_edge]
#[implements("NFR-141-AC-10")]
pub(super) fn looks_like_model_unit(context: &ParserContext, bytes: &[u8]) -> bool {
    let Ok(text) = std::str::from_utf8(bytes) else {
        return false;
    };
    // A JSON domain package is no model unit and is not parsed as FSL. A
    // unit may open with comments, so the header is read from the tokens.
    if text.trim_start().starts_with('{') {
        return false;
    }
    let Ok(parsed) = context.parse_with_defaults(
        SourceIdentity::new("filament", "model-unit-probe"),
        "model-unit.fsl",
        bytes,
    ) else {
        return false;
    };
    let cst = parsed.cst();
    let token_views = cst.tokens();
    let tokens = token_views
        .iter()
        .filter(|token| token.class() == cst::TokenClass::Token)
        .map(|token| token.spelling())
        .collect::<Vec<_>>();
    tokens.first().is_some_and(|token| *token == b"language")
        && tokens.get(5).is_some_and(|token| *token == b"domain")
}

/// Whether source bytes are an admitted FSL model unit with a `domain` identity.
#[implements("NFR-141-AC-10")]
pub fn is_model_unit_source(bytes: &[u8]) -> bool {
    looks_like_model_unit(&ParserContext::new(), bytes)
}

/// Compile one anonymous model-unit byte source using its domain as the
/// source identity label.
#[implements("NFR-141-AC-10")]
pub(super) fn compile_model_unit_bytes(
    context: &ParserContext,
    bytes: &[u8],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CompiledModelUnit, ReadFailure<ModelRefusal>> {
    let probe = context
        .parse_with_defaults(
            SourceIdentity::new("filament", "model-unit-probe"),
            "model-unit.fsl",
            bytes,
        )
        .map_err(|diagnostic| refusal(format!("{diagnostic}")))?;
    let tokens = probe
        .cst()
        .tokens()
        .iter()
        .filter(|token| token.class() == cst::TokenClass::Token)
        .map(|token| String::from_utf8_lossy(token.spelling()).into_owned())
        .collect::<Vec<_>>();
    let identity = tokens
        .get(6)
        .and_then(|value| serde_json::from_str::<String>(value).ok())
        .ok_or_else(|| refusal("model-unit domain identity is missing"))?;
    let source = cst::diagnostic::read_source_with_defaults(
        SourceIdentity::new("filament", identity),
        "model-unit.fsl",
        bytes,
    )
    .map_err(|error| refusal(format!("{error}")))?;
    let parsed = context
        .parse_source_with_defaults(source)
        .map_err(|diagnostic| refusal(format!("{diagnostic}")))?;
    compile_model_unit_with_causes(
        &parsed,
        ModelNormalizationLimits::default(),
        bounds,
        storage,
    )
    .map_err(|failure| match failure {
        CompileFailure::Diagnostics(diagnostics) => {
            ReadFailure::Refused(refusal(diagnostics.first().map_or_else(
                || "model-unit compilation failed".to_owned(),
                ToString::to_string,
            )))
        }
        CompileFailure::Stopped(stop) => ReadFailure::Stopped(stop),
    })
}

/// Compile already-labelled sources to package input, preserving each source
/// identity in node origins. Documents are bound to the caller's selected
/// identity; FSL admission checks it against the compiled domain identity.
#[implements("NFR-141-AC-10")]
#[implements("FR-710-AC-8")]
pub fn package_input_from_sources<'a>(
    sources: impl IntoIterator<Item = (&'a str, &'a Source)>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<ModelPackageInput, ReadFailure<ModelRefusal>> {
    let mut documents = Vec::new();
    let parser_context = ParserContext::new();
    for (selected_identity, source) in sources {
        bounds.poll().map_err(ReadFailure::Stopped)?;
        let parsed = parser_context
            .parse_source_with_defaults(source.clone())
            .map_err(|diagnostic| refusal(located(source, &diagnostic)))?;
        let compiled = compile_model_unit_with_causes(
            &parsed,
            ModelNormalizationLimits::default(),
            bounds,
            storage,
        )
        .map_err(|failure| match failure {
            CompileFailure::Diagnostics(diagnostics) => {
                ReadFailure::Refused(refusal(diagnostics.first().map_or_else(
                    || "model-unit compilation failed".to_owned(),
                    |diagnostic| located(source, diagnostic),
                )))
            }
            CompileFailure::Stopped(stop) => ReadFailure::Stopped(stop),
        })?;
        documents.push((selected_identity.to_owned(), compiled));
    }
    let mut packages = ModelPackageInput::new();
    for (identity, compiled) in documents {
        bounds.poll().map_err(ReadFailure::Stopped)?;
        let parsed = super::package_input([compiled.bytes()], bounds, storage)?;
        let document = parsed
            .get(compiled.identity())
            .ok_or_else(|| refusal("compiled package identity changed"))?;
        if packages
            .insert_shared(
                identity.clone(),
                std::sync::Arc::clone(document),
                compiled.bytes().len() as u64,
            )
            .is_err()
        {
            return Err(ReadFailure::Refused(ModelRefusal {
                code: fsl_foundation::Code::InvalidPackage,
                cause: ModelRefusalCause::ConflictingPackage {
                    identity: identity.clone(),
                },
                detail: format!("two supplied model units select identity {identity:?}"),
            }));
        }
    }
    Ok(packages)
}

/// The diagnostic as `file:line:column: code: message`, so a refusal of one
/// model among several names the file and the place.
fn located(source: &Source, diagnostic: &CompleteDiagnostic) -> String {
    let place = diagnostic
        .byte_span()
        .and_then(|span| source.position(span.start));
    match place {
        Some(place) => format!(
            "{}:{}:{}: {}: {}",
            source.path(),
            place.line,
            place.column,
            diagnostic.code.as_str(),
            diagnostic.message
        ),
        None => format!(
            "{}: {}: {}",
            source.path(),
            diagnostic.code.as_str(),
            diagnostic.message
        ),
    }
}

fn refusal(detail: impl Into<String>) -> ModelRefusal {
    ModelRefusal {
        code: fsl_foundation::Code::InvalidModelBinding,
        cause: ModelRefusalCause::MalformedDeclaration,
        detail: detail.into(),
    }
}

impl CompiledModelUnit {
    /// The domain identity declared by the unit.
    pub fn identity(&self) -> &str {
        &self.identity
    }

    /// The RFC 8785 bytes of its Semantic IR 2.0.0 document.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }
}

#[derive(Clone, Debug)]
struct Token {
    text: String,
    span: Span,
}

struct ConnectionEnd {
    part: Token,
    port: Token,
}

struct ConnectionDeclaration {
    wire: Value,
    name: String,
    next: usize,
    ends: [ConnectionEnd; 2],
}

/// Compile an admitted model unit. Source labels and declaration spans are
/// retained in each document node's `origin`.
#[implements("FR-710-AC-4")]
pub fn compile_model_unit(
    parsed: &FormsSource,
    limits: ModelNormalizationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CompiledModelUnit, CompileFailure<Diagnostic>> {
    compile_model_unit_with_causes(parsed, limits, bounds, storage).map_err(|failure| match failure
    {
        CompileFailure::Diagnostics(diagnostics) => CompileFailure::Diagnostics(
            diagnostics
                .iter()
                .map(|diagnostic| project_diagnostic(parsed.source(), diagnostic))
                .collect(),
        ),
        CompileFailure::Stopped(stop) => CompileFailure::Stopped(stop),
    })
}

/// Compile a model unit while retaining the complete-V1 diagnostic causes
/// needed by command outcome projection.
#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-4", "FR-710-AC-13")]
#[implements("FR-710-AC-15")]
#[implements("FR-710-AC-22", "FR-710-AC-24")]
pub fn compile_model_unit_with_causes(
    parsed: &FormsSource,
    limits: ModelNormalizationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<CompiledModelUnit, CompileFailure> {
    if !parsed.is_admissible() {
        return Err(parsed.diagnostics().to_vec().into());
    }
    let tokens = parsed
        .cst()
        .tokens()
        .iter()
        .filter(|token| token.class() == cst::TokenClass::Token)
        .map(|token| Token {
            text: String::from_utf8_lossy(token.spelling()).into_owned(),
            span: token.span(),
        })
        .collect::<Vec<_>>();
    let source = parsed.source();
    let mut cursor = 0;
    let Some(identity) = read_identity(&tokens, &mut cursor) else {
        return Err(vec![diagnostic(
            parsed,
            CompleteCode::InvalidSyntax,
            CompleteCause::UnexpectedToken,
            tokens
                .get(cursor)
                .map_or(Span { start: 0, end: 0 }, |t| t.span),
            "expected a model unit's domain declaration",
        )]
        .into());
    };
    if identity == "filament/native"
        || identity == "filament/unit"
        || identity.starts_with("filament/native/")
        || identity.starts_with("filament/unit/")
    {
        let span = tokens
            .get(cursor.saturating_sub(2))
            .map_or(Span { start: 0, end: 0 }, |token| token.span);
        return Err(vec![diagnostic(
            parsed,
            CompleteCode::InvalidModelBinding,
            CompleteCause::MalformedDeclaration,
            span,
            "the domain identity is reserved by FR-154",
        )]
        .into());
    }
    if !is_package_identity(&identity) {
        let span = tokens
            .get(cursor.saturating_sub(2))
            .map_or(Span { start: 0, end: 0 }, |token| token.span);
        return Err(vec![diagnostic(
            parsed,
            CompleteCode::InvalidModelBinding,
            CompleteCause::MalformedDeclaration,
            span,
            "a domain has at least two `/`-separated segments, each starting with a lowercase \
             letter or digit and holding lowercase letters, digits, `.`, `_` and `-`",
        )]
        .into());
    }

    let source_identity = format!(
        "ix://{}/{}",
        source.identity().authority,
        source.identity().identity
    );
    let mut types = Vec::new();
    let mut populations = Vec::new();
    let mut dimensions = Vec::new();
    let mut units = Vec::new();
    let mut object_names = std::collections::BTreeSet::new();
    let mut declaration_names = std::collections::BTreeSet::new();
    let mut population_names = std::collections::BTreeSet::new();
    let mut references = Vec::new();
    let mut connection_ends = Vec::new();
    let mut supertype_references = Vec::new();
    let mut object_links = Vec::new();
    let mut inline_integers = Vec::new();
    let mut has_object_type = false;
    let mut has_record_type = false;
    let mut has_tuple_type = false;
    let mut has_value_type = false;
    let mut has_variant_type = false;
    let mut has_event_type = false;
    let mut has_namespace = false;
    let mut has_systems_interface = false;
    let mut has_systems_part = false;
    let mut has_systems_port = false;
    let mut has_systems_connection = false;
    let mut has_systems_allocation = false;
    let mut has_state_machine = false;
    let mut has_process = false;
    let mut has_persistence_interface = false;
    let mut index = cursor;
    while index < tokens.len() {
        bounds.poll().map_err(CompileFailure::Stopped)?;
        let declaration_start = index;
        let is_abstract = tokens[index].text == "abstract";
        if is_abstract {
            index += 1;
        }
        validate_declaration_inheritance_syntax(&tokens, index, parsed)?;
        match tokens.get(index).map(|token| token.text.as_str()) {
            Some("object") => {
                let mut refusal = None;
                let Some((mut object, next)) =
                    read_object(&tokens, index, &identity, parsed, &mut refusal)
                else {
                    if let Some(span) = refusal {
                        return Err(vec![collection_suffix_refusal(parsed, span)].into());
                    }
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid object declaration",
                    )]
                    .into());
                };
                if is_abstract {
                    object.wire["abstract"] = json!(true);
                }
                let unique_object = object_names.insert(object.name.clone());
                let unique_declaration = declaration_names.insert(object.name.clone());
                if !unique_object || !unique_declaration {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        object.name_span,
                        format!("object {} is declared more than once", object.name),
                    )]
                    .into());
                }
                if let Some((member_name, span)) = duplicate_member_name(&object.member_names) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        span,
                        format!(
                            "member {member_name:?} is declared more than once on object {:?}",
                            object.name
                        ),
                    )]
                    .into());
                }
                references.extend(object.relationship_targets.iter().cloned());
                push_model_type(
                    object,
                    &mut types,
                    &mut object_links,
                    &mut supertype_references,
                    &mut inline_integers,
                );
                has_object_type = true;
                index = next;
            }
            Some("population") | Some("open") | Some("symmetric") => {
                let Some((population, next)) = read_population(&tokens, index, &identity, parsed)
                else {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid population declaration",
                    )]
                    .into());
                };
                if !population_names.insert(
                    population["displayName"]
                        .as_str()
                        .unwrap_or_default()
                        .to_owned(),
                ) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start].span,
                        "population is declared more than once",
                    )]
                    .into());
                }
                populations.push(population);
                index = next;
            }
            Some("type") => {
                let Some((value_type, name, next)) =
                    read_scalar_alias(&tokens, index, &identity, parsed)
                else {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::UnsupportedConstruct,
                        CompleteCause::DeclarationForm,
                        tokens[declaration_start].span,
                        "only scalar native type aliases are supported by model-unit compilation",
                    )]
                    .into());
                };
                if !declaration_names.insert(name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {name} is declared more than once"),
                    )]
                    .into());
                }
                types.push(value_type);
                has_value_type = true;
                index = next;
            }
            Some("map") => {
                let Some((map_type, name, next)) = read_map_type(&tokens, index, &identity, parsed)
                else {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid map type declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {name} is declared more than once"),
                    )]
                    .into());
                }
                types.push(map_type);
                index = next;
            }
            Some("event") => {
                let mut refusal = None;
                let Some((event, next)) =
                    read_event_type(&tokens, index, &identity, parsed, &mut refusal)
                else {
                    if let Some(span) = refusal {
                        return Err(vec![collection_suffix_refusal(parsed, span)].into());
                    }
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid event type declaration",
                    )]
                    .into());
                };
                let event_name = event.name.clone();
                if !declaration_names.insert(event_name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {event_name} is declared more than once"),
                    )]
                    .into());
                }
                push_model_type(
                    event,
                    &mut types,
                    &mut object_links,
                    &mut supertype_references,
                    &mut inline_integers,
                );
                has_event_type = true;
                index = next;
            }
            Some("namespace") => {
                let Some((namespace, name, next)) =
                    read_namespace(&tokens, index, &identity, parsed)
                else {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid namespace declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {name} is declared more than once"),
                    )]
                    .into());
                }
                types.push(namespace);
                has_namespace = true;
                index = next;
            }
            Some("interface") => {
                let mut refusal = None;
                let Some((interface, next)) = systems::read_systems_interface(
                    &tokens,
                    index,
                    &identity,
                    parsed,
                    &mut refusal,
                ) else {
                    if let Some(span) = refusal {
                        return Err(vec![collection_suffix_refusal(parsed, span)].into());
                    }
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid systems interface declaration",
                    )]
                    .into());
                };
                let interface_name = interface.name.clone();
                if !declaration_names.insert(interface_name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {interface_name} is declared more than once"),
                    )]
                    .into());
                }
                push_model_type(
                    interface,
                    &mut types,
                    &mut object_links,
                    &mut supertype_references,
                    &mut inline_integers,
                );
                has_systems_interface = true;
                index = next;
            }
            Some("part") => {
                let Some((node, name, next)) =
                    systems::read_systems_part(&tokens, index, &identity, parsed)
                else {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid systems part declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {name} is declared more than once"),
                    )]
                    .into());
                }
                types.push(node);
                has_systems_part = true;
                index = next;
            }
            Some("port") => {
                let Some((node, name, next)) =
                    systems::read_systems_port(&tokens, index, &identity, parsed)
                else {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid systems port declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {name} is declared more than once"),
                    )]
                    .into());
                }
                types.push(node);
                has_systems_port = true;
                index = next;
            }
            Some("connection") => {
                let Some(connection) =
                    systems::read_systems_connection(&tokens, index, &identity, parsed)
                else {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid systems connection declaration",
                    )]
                    .into());
                };
                let ConnectionDeclaration {
                    wire: node,
                    name,
                    next,
                    ends,
                } = connection;
                if !declaration_names.insert(name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {name} is declared more than once"),
                    )]
                    .into());
                }
                types.push(node);
                connection_ends.extend(ends);
                has_systems_connection = true;
                index = next;
            }
            Some("allocate") => {
                let Some((node, name, next)) =
                    systems::read_systems_allocation(&tokens, index, &identity, parsed)
                else {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid systems allocation declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {name} is declared more than once"),
                    )]
                    .into());
                }
                types.push(node);
                has_systems_allocation = true;
                index = next;
            }
            Some("machine") => {
                let mut refusal = None;
                let Some((machine, next)) =
                    read_state_machine(&tokens, index, &identity, parsed, &mut refusal)
                else {
                    if let Some(span) = refusal {
                        return Err(vec![collection_suffix_refusal(parsed, span)].into());
                    }
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid state machine declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(machine.name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {} is declared more than once", machine.name),
                    )]
                    .into());
                }
                push_model_type(
                    machine,
                    &mut types,
                    &mut object_links,
                    &mut supertype_references,
                    &mut inline_integers,
                );
                has_state_machine = true;
                index = next;
            }
            Some("process") => {
                let mut refusal = None;
                let Some((process, next)) =
                    read_process(&tokens, index, &identity, parsed, &mut refusal)
                else {
                    if let Some(span) = refusal {
                        return Err(vec![collection_suffix_refusal(parsed, span)].into());
                    }
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid process declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(process.name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {} is declared more than once", process.name),
                    )]
                    .into());
                }
                if let Some((member_name, span)) = duplicate_member_name(&process.member_names) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        span,
                        format!(
                            "member {member_name:?} is declared more than once on process {:?}",
                            process.name
                        ),
                    )]
                    .into());
                }
                push_model_type(
                    process,
                    &mut types,
                    &mut object_links,
                    &mut supertype_references,
                    &mut inline_integers,
                );
                has_process = true;
                index = next;
            }
            Some("store") => {
                let mut refusal = None;
                let Some((store, next)) =
                    read_store(&tokens, index, &identity, parsed, &mut refusal)
                else {
                    if let Some(span) = refusal {
                        return Err(vec![collection_suffix_refusal(parsed, span)].into());
                    }
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid persistence interface declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(store.name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {} is declared more than once", store.name),
                    )]
                    .into());
                }
                push_model_type(
                    store,
                    &mut types,
                    &mut object_links,
                    &mut supertype_references,
                    &mut inline_integers,
                );
                has_persistence_interface = true;
                index = next;
            }
            Some("dimension") => {
                let Some((dimension, name, next)) =
                    read_dimension(&tokens, index, &identity, parsed)
                else {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid dimension declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {name} is declared more than once"),
                    )]
                    .into());
                }
                dimensions.push(dimension);
                index = next;
            }
            Some("unit") => {
                let Some((unit, name, next)) = read_unit(&tokens, index, &identity, parsed) else {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid unit declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens[declaration_start + 1].span,
                        format!("declaration {name} is declared more than once"),
                    )]
                    .into());
                }
                units.push(unit);
                index = next;
            }
            Some("tuple") => {
                let Some((tuple_type, name, next)) =
                    read_tuple_type(&tokens, index, &identity, parsed)
                else {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid tuple type declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens
                            .get(declaration_start + 1)
                            .map_or(tokens[declaration_start].span, |token| token.span),
                        format!("declaration {name} is declared more than once"),
                    )]
                    .into());
                }
                types.push(tuple_type);
                has_tuple_type = true;
                index = next;
            }
            Some("enum") | Some("ordered") | Some("union") => {
                let Some((variant_type, name, next)) =
                    read_variant_type(&tokens, index, &identity, parsed)
                else {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[declaration_start].span,
                        "invalid variant type declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens
                            .get(declaration_start + 1)
                            .map_or(tokens[declaration_start].span, |token| token.span),
                        format!("declaration {name} is declared more than once"),
                    )]
                    .into());
                }
                types.push(variant_type);
                has_variant_type = true;
                index = next;
            }
            Some("record") => {
                if let Some(span) = record_operation_span(&tokens, index) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::UnsupportedConstruct,
                        CompleteCause::DeclarationForm,
                        span,
                        "operations are not admitted on a record value type",
                    )]
                    .into());
                }
                let mut refusal = None;
                let Some((mut record, next)) =
                    read_object(&tokens, index, &identity, parsed, &mut refusal)
                else {
                    if let Some(span) = refusal {
                        return Err(vec![collection_suffix_refusal(parsed, span)].into());
                    }
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::InvalidSyntax,
                        CompleteCause::UnexpectedToken,
                        tokens[index].span,
                        "invalid record declaration",
                    )]
                    .into());
                };
                if !declaration_names.insert(record.name.clone()) {
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::AmbiguousDeclaration,
                        CompleteCause::AmbiguousName,
                        tokens
                            .get(index + 1)
                            .map_or(tokens[index].span, |token| token.span),
                        format!("declaration {} is declared more than once", record.name),
                    )]
                    .into());
                }
                record.wire["kind"]["name"] = json!("record_value_type");
                if let Some(object) = record.wire.as_object_mut() {
                    object.remove("operations");
                }
                push_model_type(
                    record,
                    &mut types,
                    &mut object_links,
                    &mut supertype_references,
                    &mut inline_integers,
                );
                has_record_type = true;
                index = next;
            }
            Some(_) => {
                let token = &tokens[index];
                return Err(vec![diagnostic(
                    parsed,
                    CompleteCode::UnsupportedConstruct,
                    CompleteCause::DeclarationForm,
                    token.span,
                    format!(
                        "model declaration `{}` is not supported by intake",
                        token.text
                    ),
                )]
                .into());
            }
            None => break,
        }
    }
    for end in connection_ends {
        bounds.poll().map_err(CompileFailure::Stopped)?;
        systems::validate_connection_end(
            parsed,
            &identity,
            &types,
            &[
                (&populations, "population"),
                (&dimensions, "dimension"),
                (&units, "unit"),
            ],
            &end,
        )?;
    }
    for (target, span) in references {
        bounds.poll().map_err(CompileFailure::Stopped)?;
        if !object_names.contains(&target) {
            return Err(vec![diagnostic(
                parsed,
                CompleteCode::MissingDeclaration,
                CompleteCause::MissingDeclaration,
                span,
                format!("relationship target {target:?} names no object declaration"),
            )]
            .into());
        }
    }
    for (supertype, span) in supertype_references {
        bounds.poll().map_err(CompileFailure::Stopped)?;
        if !declaration_names.contains(&supertype) {
            return Err(vec![diagnostic(
                parsed,
                CompleteCode::MissingDeclaration,
                CompleteCause::MissingDeclaration,
                span,
                format!("supertype {supertype:?} names no declaration"),
            )]
            .into());
        }
    }
    link_inheritance(&mut types, &object_links, &identity, parsed)?;
    for population in &populations {
        bounds.poll().map_err(CompileFailure::Stopped)?;
        if let Some(members) = population["members"].as_array() {
            for member in members {
                bounds.poll().map_err(CompileFailure::Stopped)?;
                let Some(member_identity) = member.as_str() else {
                    continue;
                };
                let Some(target) = member_identity.strip_prefix(&format!("ix://{identity}/"))
                else {
                    continue;
                };
                if !object_names.contains(target) {
                    let span = tokens
                        .get(cursor.saturating_sub(1))
                        .map_or(Span { start: 0, end: 0 }, |token| token.span);
                    return Err(vec![diagnostic(
                        parsed,
                        CompleteCode::MissingDeclaration,
                        CompleteCause::MissingDeclaration,
                        span,
                        format!("population member {target:?} names no object declaration"),
                    )]
                    .into());
                }
            }
        }
    }
    has_value_type |= !inline_integers.is_empty();
    for (name, span) in inline_integers {
        bounds.poll().map_err(CompileFailure::Stopped)?;
        let node = format!("ix://{identity}/{name}");
        if population_names.contains(&node) || !declaration_names.insert(name.clone()) {
            return Err(vec![diagnostic(
                parsed,
                CompleteCode::AmbiguousDeclaration,
                CompleteCause::AmbiguousName,
                span,
                format!("constrained inline type {name} collides with another declaration"),
            )]
            .into());
        }
        let mut definitions = types.iter().filter(|definition| {
            definition.get("identity").and_then(Value::as_str) == Some(node.as_str())
        });
        let Some(definition) = definitions.next() else {
            return Err(vec![diagnostic(
                parsed,
                CompleteCode::RuntimeInvariant,
                CompleteCause::EstablishedInvariantBroken,
                span,
                "a constrained inline type has no definition",
            )]
            .into());
        };
        if definitions.next().is_some() {
            return Err(vec![diagnostic(
                parsed,
                CompleteCode::AmbiguousDeclaration,
                CompleteCause::AmbiguousName,
                span,
                format!("constrained inline type {name} collides with another generated type"),
            )]
            .into());
        }
        fsl_semantics::model::intake::read_value_type(
            &identity, definition, &node, "$.types", bounds, storage,
        )
        .map_err(|failure| match failure {
            ReadFailure::Refused(refusal) => {
                CompileFailure::Diagnostics(vec![project_link_refusal(parsed, span, &refusal)])
            }
            ReadFailure::Stopped(stop) => CompileFailure::Stopped(stop),
        })?;
    }
    let mut meanings = Vec::new();
    if has_object_type {
        meanings.push(("object_type", "filament.meaning.model.object-type/v1"));
    }
    if has_value_type {
        meanings.push(("value_type", "filament.meaning.model.value-type/v1"));
    }
    if has_record_type {
        meanings.push((
            "record_value_type",
            "filament.meaning.model.record-value-type/v1",
        ));
    }
    if has_tuple_type {
        meanings.push(("tuple_type", "filament.meaning.model.tuple-value-type/v1"));
    }
    if has_variant_type {
        meanings.push(("variant_type", "filament.meaning.model.variant-type/v1"));
    }
    if has_event_type {
        meanings.push(("event_type", "filament.meaning.model.event-type/v1"));
    }
    if has_namespace {
        meanings.push(("namespace", "filament.meaning.model.namespace/v1"));
    }
    if has_systems_interface {
        meanings.push(("interface", "filament.meaning.systems.interface/v1"));
    }
    if has_systems_part {
        meanings.push(("part", "filament.meaning.systems.part/v1"));
    }
    if has_systems_port {
        meanings.push(("port", "filament.meaning.systems.port/v1"));
    }
    if has_systems_connection {
        meanings.push(("connection", "filament.meaning.systems.connection/v1"));
    }
    if has_systems_allocation {
        meanings.push(("allocation", "filament.meaning.systems.allocation/v1"));
    }
    if has_state_machine {
        meanings.push(("machine", "filament.meaning.model.state-machine/v1"));
    }
    if has_process {
        meanings.push(("process", "filament.meaning.model.process/v1"));
    }
    if has_persistence_interface {
        meanings.push(("store", "filament.meaning.model.persistence-interface/v1"));
    }
    if !populations.is_empty() {
        meanings.push(("population", "filament.meaning.model.population/v1"));
    }
    let constructs = meanings
        .into_iter()
        .map(|(name, meaning)| {
            let members = match name {
                "object_type" => json!({"identityFields": "optional"}),
                "record_value_type" => json!({"identityFields": "optional"}),
                "tuple_type" => json!({"positions": "required"}),
                "variant_type" => json!({"variants": "required"}),
                "event_type" => json!({
                    "identityFields": "optional",
                    "occurrenceField": "required",
                }),
                "namespace" => json!({"members": "required", "vocabulary": "required"}),
                "interface" => json!({
                    "featureOrder": "required",
                    "fields": "optional",
                    "operations": "optional",
                    "supertypes": "optional",
                }),
                "part" => json!({
                    "declaredType": "required",
                    "fields": "forbidden",
                    "multiplicity": "required",
                    "operations": "forbidden",
                    "owner": "required",
                }),
                "port" => json!({
                    "direction": "required",
                    "fields": "forbidden",
                    "interfaceType": "required",
                    "multiplicity": "required",
                    "operations": "forbidden",
                    "owner": "required",
                }),
                "connection" => json!({
                    "fields": "forbidden",
                    "flowDirection": "required",
                    "operations": "forbidden",
                    "sourceEnd": "required",
                    "targetEnd": "required",
                }),
                "allocation" => json!({
                    "fields": "forbidden",
                    "operations": "forbidden",
                    "sourceElement": "required",
                    "targetElement": "required",
                }),
                "machine" => json!({"states": "required", "transitions": "required"}),
                "process" => json!({"identityFields": "optional", "steps": "required"}),
                "store" => json!({"persists": "required"}),
                "population" => json!({}),
                _ => json!({}),
            };
            json!({
                "kind": {"module": identity, "name": name},
                "moduleVersion": "1.0.0",
                "construct": {
                    "identity": "none",
                    "shape": match name {
                        "interface" => "interface",
                        "tuple_type" => "tuple",
                        "variant_type" => "enumeration",
                        _ => "record",
                    },
                    "members": members,
                    "meaning": meaning
                },
            })
        })
        .collect::<Vec<_>>();
    for wire in &mut types {
        bounds.poll().map_err(CompileFailure::Stopped)?;
        let empty = wire["identityFields"]
            .as_array()
            .is_some_and(|fields| fields.is_empty());
        let inherited_process = wire["kind"]["name"] == "process"
            && wire["supertypes"]
                .as_array()
                .is_some_and(|types| !types.is_empty());
        if empty && !inherited_process {
            if let Some(object) = wire.as_object_mut() {
                object.remove("identityFields");
            }
        }
    }
    let document = json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": source_identity, "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": identity, "version": "1.0.0", "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [], "constructs": constructs,
        "types": types, "populations": populations,
        "dimensions": dimensions, "units": units,
    });
    let encoded = serde_json::to_vec(&document)
        .map_err(|error| {
            vec![diagnostic(
                parsed,
                CompleteCode::RuntimeInvariant,
                CompleteCause::EstablishedInvariantBroken,
                Span { start: 0, end: 0 },
                format!("model-unit document serialization failed: {error}"),
            )]
        })
        .map_err(CompileFailure::Diagnostics)?;
    compile::canonicalize(
        parsed,
        identity,
        &document,
        &encoded,
        &object_links,
        limits.intake.input_bytes,
        (bounds, storage),
    )
}

#[implements("FR-710-AC-4")]
fn duplicate_member_name(members: &[(String, Span)]) -> Option<(&str, Span)> {
    let mut seen = std::collections::BTreeSet::new();
    members
        .iter()
        .find_map(|(name, span)| (!seen.insert(name.as_str())).then_some((name.as_str(), *span)))
}

#[ix_trace_rs::string_edge]
fn record_operation_span(tokens: &[Token], mut index: usize) -> Option<Span> {
    while tokens.get(index)?.text != "{" {
        index += 1;
    }
    index += 1;
    let mut depth = 1usize;
    while let Some(token) = tokens.get(index) {
        match token.text.as_str() {
            "{" => depth += 1,
            "}" => {
                depth = depth.checked_sub(1)?;
                if depth == 0 {
                    return None;
                }
            }
            "operation"
                if depth == 1 && tokens.get(index + 1).is_some_and(|next| next.text != ":") =>
            {
                return Some(token.span);
            }
            _ => {}
        }
        index += 1;
    }
    None
}

#[ix_trace_rs::string_edge]
fn read_identity(tokens: &[Token], cursor: &mut usize) -> Option<String> {
    if tokens.get(*cursor)?.text != "language" {
        return None;
    }
    *cursor += 1;
    *cursor += 1;
    *cursor += 1;
    *cursor += 1;
    if tokens.get(*cursor)?.text != ";" {
        return None;
    }
    *cursor += 1;
    if tokens.get(*cursor)?.text != "domain" {
        return None;
    }
    *cursor += 1;
    let identity = serde_json::from_str::<String>(&tokens.get(*cursor)?.text).ok()?;
    *cursor += 1;
    if tokens.get(*cursor)?.text != ";" {
        return None;
    }
    *cursor += 1;
    Some(identity)
}

/// Whether `identity` has the semantic IR `packageIdentity` segment form,
/// which admission of the compiled document requires.
#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-17")]
#[implements("FR-710-AC-25")]
fn is_package_identity(identity: &str) -> bool {
    let valid_segment = |segment: &str| {
        let mut bytes = segment.bytes();
        bytes
            .next()
            .is_some_and(|byte| byte.is_ascii_lowercase() || byte.is_ascii_digit())
            && bytes.all(|byte| {
                byte.is_ascii_lowercase() || byte.is_ascii_digit() || b"._-".contains(&byte)
            })
    };
    let segments = identity.split('/').collect::<Vec<_>>();
    segments.len() >= 2 && segments.iter().all(|segment| valid_segment(segment))
}

/// Keep the generic member reader within FR-710's per-declaration grammar.
#[ix_trace_rs::string_edge]
fn validate_declaration_inheritance_syntax(
    tokens: &[Token],
    index: usize,
    parsed: &FormsSource,
) -> Result<(), Vec<CompleteDiagnostic>> {
    let Some(kind) = tokens.get(index).map(|token| token.text.as_str()) else {
        return Ok(());
    };
    if !["record", "event", "interface", "store"].contains(&kind) {
        return Ok(());
    }
    let unexpected = |token: &Token| {
        vec![diagnostic(
            parsed,
            CompleteCode::InvalidSyntax,
            CompleteCause::UnexpectedToken,
            token.span,
            format!("{} is not admitted in a {kind} declaration", token.text),
        )]
    };
    if let Some(token) = tokens[index..]
        .iter()
        .take_while(|token| token.text != "{")
        .find(|token| token.text == "extends")
    {
        return Err(unexpected(token));
    }
    if ["record", "event", "interface"].contains(&kind) {
        if let Some(token) = tokens.get(index + 2).filter(|token| token.text != "{") {
            return Err(unexpected(token));
        }
    }
    let Some(body) = tokens[index..]
        .iter()
        .position(|token| token.text == "{")
        .map(|offset| index + offset)
    else {
        return Ok(());
    };
    let mut depth = 1;
    let mut statement = body + 1;
    for at in body + 1..tokens.len() {
        let token = &tokens[at];
        if depth == 1 && token.text != "}" {
            let operation = tokens
                .get(statement)
                .is_some_and(|first| first.text == "operation")
                && tokens
                    .get(statement + 1)
                    .is_some_and(|next| next.text != ":");
            if (kind == "event" && operation)
                || (kind == "store" && !operation)
                || (kind == "record"
                    && !operation
                    && at > statement + 2
                    && ["subsets", "redefines"].contains(&token.text.as_str()))
            {
                return Err(unexpected(token));
            }
        }
        match token.text.as_str() {
            "{" => depth += 1,
            "}" => {
                depth -= 1;
                if depth == 0 {
                    break;
                }
                if depth == 1 {
                    statement = at + 1;
                }
            }
            ";" if depth == 1 => statement = at + 1,
            _ => {}
        }
    }
    Ok(())
}

#[implements("FR-710-AC-15")]
fn push_model_type(
    model: ObjectRead,
    types: &mut Vec<Value>,
    links: &mut Vec<ObjectLinks>,
    references: &mut Vec<(String, Span)>,
    inline_integers: &mut Vec<(String, Span)>,
) {
    inline_integers.extend(model.inline_integers);
    references.extend(model.links.supertypes.iter().cloned());
    types.extend(model.additional_types);
    let mut model_links = model.links;
    model_links.type_index = types.len();
    links.push(model_links);
    types.push(model.wire);
}

/// FR-710 projects shared FR-154 refusals of the newly linked non-object
/// clauses back to their authored declaration, before publishing a document.
#[implements("FR-710-AC-4")]
fn validate_nonobject_links(
    tree: &Value,
    encoded: &[u8],
    objects: &[ObjectLinks],
    parsed: &FormsSource,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(), CompileFailure> {
    let changed: Vec<_> = objects
        .iter()
        .filter_map(|object| {
            let wire = tree.get("types")?.as_array()?.get(object.type_index)?;
            let kind = wire.get("kind")?.get("name")?.as_str()?;
            let links = object
                .fields
                .iter()
                .any(|field| field.subsets.is_some() || field.redefines.is_some())
                || object
                    .operations
                    .iter()
                    .any(|operation| operation.redefines.is_some());
            (["record_value_type", "event_type", "interface", "store"].contains(&kind) && links)
                .then(|| (object, wire.get("identity").and_then(Value::as_str)))
        })
        .collect();
    if changed.is_empty() {
        return Ok(());
    }
    super::parse_and_validate(encoded, bounds, storage)
        .map(|_| ())
        .map_err(|failure| match failure {
            ReadFailure::Refused((refusal, _)) => {
                CompileFailure::Diagnostics(vec![project_link_refusal(
                    parsed,
                    changed[0].0.span,
                    &refusal,
                )])
            }
            ReadFailure::Stopped(stop) => CompileFailure::Stopped(stop),
        })
}

fn project_link_refusal(
    parsed: &FormsSource,
    span: Span,
    refusal: &ModelRefusal,
) -> CompleteDiagnostic {
    if let ModelRefusalCause::IntakeLimitExceeded { bound, .. } = refusal.cause {
        if let Ok(bound) = usize::try_from(bound) {
            let mut reported = *cst::diagnostic::resource_exhausted(
                parsed.source(),
                Phase::Parse,
                span,
                fsl_foundation::SyntaxLimit::SourceBytes { bound },
            );
            reported.code = refusal.code;
            reported.message = refusal.detail.clone();
            return reported;
        }
    }
    let cause = [
        CompleteCause::MalformedDeclaration,
        CompleteCause::MissingDeclaration,
        CompleteCause::DeclarationForm,
        CompleteCause::ConflictingBinding,
    ]
    .into_iter()
    .find(|cause| cause.as_str() == refusal.cause.as_str());
    match cause {
        Some(cause) => diagnostic(parsed, refusal.code, cause, span, refusal.detail.clone()),
        None => diagnostic(
            parsed,
            CompleteCode::RuntimeInvariant,
            CompleteCause::EstablishedInvariantBroken,
            span,
            format!(
                "the model-unit diagnostic API cannot retain shared refusal {}/{}: {}",
                refusal.code.as_str(),
                refusal.cause.as_str(),
                refusal.detail
            ),
        ),
    }
}

/// Writes each `subsets` and `redefines` of the unit's objects into its wire
/// as the identity of the member it names, found on the object that declares
/// it (FR-081): a field `subsets` name is looked up on its owner and supertypes, a
/// `redefines Owner::member` on `Owner` and its supertypes. A name that finds
/// no member is `missing_declaration` at the name; whether `Owner` is a
/// supertype of the redefining object is the model checker's decision (FR-082).
fn link_inheritance(
    types: &mut [Value],
    objects: &[ObjectLinks],
    package: &str,
    parsed: &FormsSource,
) -> Result<(), Vec<CompleteDiagnostic>> {
    let by_name: std::collections::BTreeMap<&str, &ObjectLinks> = objects
        .iter()
        .map(|object| (object.name.as_str(), object))
        .collect();
    let missing = |span: Span, what: &str, name: &str| {
        vec![diagnostic(
            parsed,
            CompleteCode::MissingDeclaration,
            CompleteCause::MissingDeclaration,
            span,
            format!("{what} {name:?} names no member"),
        )]
    };
    for object in objects {
        for (parent, _) in &object.supertypes {
            let same_meaning = by_name.get(parent.as_str()).is_some_and(|parent| {
                types[object.type_index]["kind"] == types[parent.type_index]["kind"]
            });
            if !same_meaning {
                return Err(vec![diagnostic(
                    parsed,
                    CompleteCode::InvalidModelBinding,
                    CompleteCause::MalformedDeclaration,
                    object.span,
                    "a supertype must have the meaning of the declaration that specializes it",
                )]);
            }
        }
        for (position, field) in object.fields.iter().enumerate() {
            let wire = &mut types[object.type_index]["fields"][position];
            if let Some((name, span)) = &field.subsets {
                let mut subsets = Vec::new();
                match declaring(&by_name, &object.name, name, MemberKind::Field) {
                    Some(owner) => subsets.push(format!("ix://{package}/{owner}/{name}")),
                    None => return Err(missing(*span, "subsetted field", name)),
                }
                wire["subsets"] = json!(subsets);
            }
            if let Some(target) = &field.redefines {
                wire["redefines"] = json!(redefined(
                    &by_name,
                    target,
                    MemberKind::Field,
                    package,
                    &missing
                )?);
            }
        }
        for (position, operation) in object.operations.iter().enumerate() {
            let mut receiver_fields = Vec::new();
            for (name, span) in &operation.receiver_fields {
                let Some(owner) = declaring(&by_name, &object.name, name, MemberKind::Field) else {
                    return Err(missing(*span, "modified field", name));
                };
                receiver_fields.push(format!("ix://{package}/{owner}/{name}"));
            }
            types[object.type_index]["operations"][position]["frame"]["modifies_receiver"] =
                json!(receiver_fields);
            if let Some(target) = &operation.redefines {
                types[object.type_index]["operations"][position]["redefines"] = json!(redefined(
                    &by_name,
                    target,
                    MemberKind::Operation,
                    package,
                    &missing
                )?);
            }
        }
    }
    Ok(())
}

#[derive(Clone, Copy)]
enum MemberKind {
    Field,
    Operation,
}

fn redefined(
    by_name: &std::collections::BTreeMap<&str, &ObjectLinks>,
    target: &MemberTarget,
    kind: MemberKind,
    package: &str,
    missing: &dyn Fn(Span, &str, &str) -> Vec<CompleteDiagnostic>,
) -> Result<String, Vec<CompleteDiagnostic>> {
    if !by_name.contains_key(target.owner.as_str()) {
        return Err(missing(target.owner_span, "redefined type", &target.owner));
    }
    match declaring(by_name, &target.owner, &target.member, kind) {
        Some(owner) => Ok(format!("ix://{package}/{owner}/{}", target.member)),
        None => Err(missing(
            target.member_span,
            "redefined member",
            &target.member,
        )),
    }
}

/// The nearest object, searching `start` and then its supertypes breadth
/// first, that declares `member`. Each object is visited once, so a
/// supertype cycle ends the search (the model checker refuses the cycle).
fn declaring<'a>(
    by_name: &std::collections::BTreeMap<&'a str, &'a ObjectLinks>,
    start: &str,
    member: &str,
    kind: MemberKind,
) -> Option<&'a str> {
    let mut queue = std::collections::VecDeque::from([start]);
    let mut seen = std::collections::BTreeSet::new();
    while let Some(name) = queue.pop_front() {
        let Some(object) = by_name.get(name) else {
            continue;
        };
        if !seen.insert(name) {
            continue;
        }
        let declares = match kind {
            MemberKind::Field => object.fields.iter().any(|field| field.name == member),
            MemberKind::Operation => object
                .operations
                .iter()
                .any(|operation| operation.name == member),
        };
        if declares {
            return Some(object.name.as_str());
        }
        queue.extend(object.supertypes.iter().map(|(name, _)| name.as_str()));
    }
    None
}

struct ObjectRead {
    name: String,
    name_span: Span,
    wire: Value,
    additional_types: Vec<Value>,
    /// Generated bounded integer aliases and their authored type spans.
    inline_integers: Vec<(String, Span)>,
    collection_fields: std::collections::BTreeSet<String>,
    member_names: Vec<(String, Span)>,
    relationship_targets: Vec<(String, Span)>,
    links: ObjectLinks,
}

/// The inheritance edges an object declaration writes, by name, resolved once
/// every object of the unit is read (FR-081, FR-082).
struct ObjectLinks {
    name: String,
    span: Span,
    /// Where the object's wire sits in the document's `types`.
    type_index: usize,
    supertypes: Vec<(String, Span)>,
    /// Every field in declaration order, as the wire lists them.
    fields: Vec<FieldLink>,
    /// Every operation in declaration order, as the wire lists them.
    operations: Vec<OperationLink>,
}

struct FieldLink {
    name: String,
    subsets: Option<(String, Span)>,
    redefines: Option<MemberTarget>,
}

struct OperationLink {
    name: String,
    redefines: Option<MemberTarget>,
    receiver_fields: Vec<(String, Span)>,
}

/// `Owner :: member` of a `redefines` clause.
struct MemberTarget {
    owner: String,
    owner_span: Span,
    member: String,
    member_span: Span,
}

#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-4")]
#[implements("FR-710-AC-15")]
#[implements("FR-710-AC-21", "FR-710-AC-22", "FR-710-AC-23", "FR-710-AC-24")]
fn read_object(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
    refusal: &mut Option<Span>,
) -> Option<(ObjectRead, usize)> {
    *refusal = collection_field_second_multiplicity(tokens, index);
    if refusal.is_some() {
        return None;
    }
    let start = tokens.get(index)?.span.start;
    index += 1;
    let name_span = tokens.get(index)?.span;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    let mut supertypes = Vec::new();
    if tokens
        .get(index)
        .is_some_and(|token| token.text == "extends")
    {
        index += 1;
        loop {
            let supertype = tokens.get(index)?;
            supertypes.push((supertype.text.clone(), supertype.span));
            index += 1;
            if tokens.get(index).is_some_and(|token| token.text == ",") {
                index += 1;
            } else {
                break;
            }
        }
    }
    let mut identity_fields = Vec::new();
    if tokens
        .get(index)
        .is_some_and(|token| token.text == "identity")
    {
        index += 1;
        if tokens.get(index)?.text != "(" {
            return None;
        }
        index += 1;
        while tokens.get(index)?.text != ")" {
            if tokens.get(index)?.text != "," {
                identity_fields.push(tokens[index].text.clone());
            }
            index += 1;
        }
        index += 1;
    }
    while tokens.get(index)?.text != "{" {
        index += 1;
    }
    index += 1;
    let mut fields = Vec::new();
    let mut operations = Vec::new();
    let mut relationships = Vec::new();
    let mut clauses = Vec::new();
    let mut additional_types = Vec::new();
    let mut inline_integers = Vec::new();
    let mut collection_fields = std::collections::BTreeSet::new();
    let mut relationship_targets = Vec::new();
    let mut field_links = Vec::new();
    let mut operation_links = Vec::new();
    let mut member_names = Vec::new();
    while tokens.get(index)?.text != "}" {
        let member_start = tokens.get(index)?.span.start;
        match tokens.get(index)?.text.as_str() {
            "relationship" if tokens.get(index + 1).is_some_and(|next| next.text != ":") => {
                let start = index;
                index += 1;
                let relationship_name_span = tokens.get(index)?.span;
                let relationship_name = tokens.get(index)?.text.clone();
                member_names.push((relationship_name.clone(), relationship_name_span));
                index += 1;
                if tokens.get(index)?.text != ":" {
                    return None;
                }
                index += 1;
                let target = tokens.get(index)?.text.clone();
                let target_span = tokens.get(index)?.span;
                index += 1;
                let (lower, upper, ordered, unique, next) = read_multiplicity(tokens, index)?;
                index = next;
                let mut target_role = None;
                // Without an `inverse` the reverse end is unnamed and
                // claims no multiplicity.
                let mut source_multiplicity = end_multiplicity(0, None, false, true);
                if tokens
                    .get(index)
                    .is_some_and(|token| token.text == "inverse")
                {
                    target_role = Some(tokens.get(index + 1)?.text.clone());
                    index += 2;
                    let (lower, upper, ordered, unique, next) = read_multiplicity(tokens, index)?;
                    source_multiplicity = end_multiplicity(lower, upper, ordered, unique);
                    index = next;
                }
                if tokens.get(index)?.text != ";" {
                    return None;
                }
                let end = tokens.get(index)?.span.end;
                index += 1;
                relationship_targets.push((target.clone(), target_span));
                let mut target_end = json!({
                    "type": format!("ix://{package}/{target}"),
                    "multiplicity": end_multiplicity(lower, upper, ordered, unique),
                });
                if let Some(role) = target_role {
                    target_end["role"] = json!(role);
                }
                relationships.push(json!({
                    "identity": format!("ix://{package}/relationship/{name}-{relationship_name}-{target}"),
                    "sourceEnd": {
                        "type": format!("ix://{package}/{name}"), "role": relationship_name,
                        "multiplicity": source_multiplicity,
                    },
                    "targetEnd": target_end,
                    "category": "structural", "composite": false,
                    "direction": "source-to-target",
                    "origin": source_origin(parsed, Span { start: tokens[start].span.start, end }),
                }));
            }
            "operation" if tokens.get(index + 1).is_some_and(|next| next.text != ":") => {
                let operation_name = tokens.get(index + 1)?;
                member_names.push((operation_name.text.clone(), operation_name.span));
                let operation = read_operation(tokens, index, &name, package, parsed)?;
                additional_types.extend(operation.additional_types);
                inline_integers.extend(operation.inline_integers);
                operation_links.push(operation.links);
                operations.push(operation.operation);
                clauses.extend(operation.clauses);
                member_names.extend(operation.member_names);
                index = operation.next;
            }
            "occurs" if tokens.get(index + 1).is_some_and(|next| next.text != ":") => {
                index = skip_statement(tokens, index)?;
            }
            "states" | "transition" | "step"
                if tokens.get(index + 1).is_some_and(|next| next.text != ":") =>
            {
                index = skip_statement(tokens, index)?;
            }
            "invariant" if tokens.get(index + 1).is_some_and(|next| next.text != ":") => {
                let clause_name = tokens.get(index + 1)?;
                member_names.push((clause_name.text.clone(), clause_name.span));
                let (clause, next) =
                    read_clause_declaration(tokens, index, &name, package, parsed, true)?;
                clauses.push(clause);
                index = next;
            }
            _ => {
                let field_name_span = tokens.get(index)?.span;
                let field_name = tokens.get(index)?.text.clone();
                member_names.push((field_name.clone(), field_name_span));
                index += 1;
                if tokens.get(index)?.text != ":" {
                    return None;
                }
                index += 1;
                let type_start = tokens.get(index)?.span.start;
                let mut type_name = tokens.get(index)?.text.clone();
                index += 1;
                let mut type_reference = None;
                let mut collection_multiplicity = None;
                if let Some((ordered, unique)) = collection_flags(&type_name) {
                    collection_fields.insert(field_name.clone());
                    let collection = read_collection_field_type(
                        tokens,
                        index - 1,
                        &name,
                        &field_name,
                        package,
                        parsed,
                        &mut additional_types,
                        &mut inline_integers,
                        ordered,
                        unique,
                    )?;
                    type_reference = Some(collection.type_reference);
                    collection_multiplicity = Some((
                        collection.lower,
                        collection.upper,
                        collection.ordered,
                        collection.unique,
                    ));
                    index = collection.next;
                }
                if type_name == "Reference" && tokens.get(index).is_some_and(|t| t.text == "<") {
                    let target = tokens.get(index + 1)?.text.clone();
                    if target == "Clock" && tokens.get(index + 2)?.text == ">" {
                        index += 3;
                        let identity = format!("ix://{package}/Reference_{name}_{field_name}");
                        additional_types.push(json!({
                            "identity": identity,
                            "displayName": "Reference<Clock>",
                            "kind": "reference", "roles": [],
                            "target": "ix://filament/native/Clock",
                            "constraints": [], "extensions": [], "unknownPolicy": "reject",
                            "origin": source_origin(parsed, Span { start: member_start, end: tokens[index - 1].span.end }),
                        }));
                        type_reference = Some(identity);
                    }
                }
                if type_name == "Option" && tokens.get(index).is_some_and(|t| t.text == "<") {
                    index += 1;
                    let inner = tokens.get(index)?.text.clone();
                    index += 1;
                    if tokens.get(index)?.text != ">" {
                        return None;
                    }
                    index += 1;
                    let option_identity = format!("{package}/Option_{name}_{field_name}");
                    let option_identity = format!("ix://{option_identity}");
                    additional_types.push(json!({
                        "identity": option_identity,
                        "displayName": format!("Option<{inner}>"),
                        "kind": "option",
                        "roles": [],
                        "inner": type_ref(&inner, package),
                        "constraints": [],
                        "extensions": [],
                        "unknownPolicy": "reject",
                        "origin": source_origin(parsed, Span { start: member_start, end: tokens[index - 1].span.end }),
                    }));
                    type_reference = Some(option_identity);
                }
                if type_name == "Int" && tokens.get(index).is_some_and(|token| token.text == "[") {
                    let (org, package_name) = package.split_once('/')?;
                    let identities = PackageIdentity::new(org, package_name);
                    let identity = identities.alias_identity(&name, &field_name).ok()?;
                    let (definition, inline, next) =
                        read_inline_integer(tokens, index, type_start, package, &identity, parsed)?;
                    index = next;
                    additional_types.push(definition);
                    inline_integers.push(inline);
                    type_reference = Some(identity);
                }
                let mut optional = false;
                let inline_type_bounds =
                    matches!(type_name.as_str(), "Rational" | "Decimal" | "Text")
                        || (matches!(type_name.as_str(), "Float32" | "Float64")
                            && tokens.get(index + 1).is_some_and(|token| {
                                matches!(
                                    token.text.as_str(),
                                    "exact"
                                        | "toward-zero"
                                        | "toward-positive"
                                        | "toward-negative"
                                        | "nearest-even"
                                        | "nearest-away"
                                )
                            }));
                if inline_type_bounds && tokens.get(index).is_some_and(|token| token.text == "[") {
                    let mut depth = 0usize;
                    while let Some(token) = tokens.get(index) {
                        match token.text.as_str() {
                            "[" => depth += 1,
                            "]" => {
                                depth -= 1;
                                index += 1;
                                if depth == 0 {
                                    break;
                                }
                                continue;
                            }
                            _ => {}
                        }
                        index += 1;
                    }
                }
                if type_name == "Int" {
                    type_name = "Integer".to_owned();
                }
                if tokens.get(index).is_some_and(|token| token.text == "?") {
                    optional = true;
                    index += 1;
                }
                let (mut lower, mut upper, mut ordered, mut unique) =
                    collection_multiplicity.unwrap_or((1, Some(1), false, type_name != "Clock"));
                if tokens.get(index).is_some_and(|token| token.text == "[") {
                    let (field_lower, field_upper, field_ordered, field_unique, next) =
                        read_multiplicity(tokens, index)?;
                    lower = field_lower;
                    upper = field_upper;
                    ordered = field_ordered;
                    unique = field_unique;
                    index = next;
                }
                let mut subsets = None;
                if tokens
                    .get(index)
                    .is_some_and(|token| token.text == "subsets")
                {
                    let target = tokens.get(index + 1)?;
                    subsets = Some((target.text.clone(), target.span));
                    index += 2;
                }
                let redefines = read_member_target(tokens, &mut index)?;
                if tokens.get(index)?.text != ";" {
                    return None;
                }
                index += 1;
                field_links.push(FieldLink {
                    name: field_name.clone(),
                    subsets,
                    redefines,
                });
                let field_identity = format!("ix://{package}/{name}/{field_name}");
                fields.push(json!({
                    "identity": field_identity,
                    "name": field_name,
                    "typeRef": type_reference.unwrap_or_else(|| type_ref(&type_name, package)),
                    "presence": if optional {"optional"} else {"required"},
                    "nullable": false,
                    "defaultKind": "none",
                    "multiplicity": end_multiplicity(lower, upper, ordered, unique),
                    "origin": source_origin(parsed, Span { start: member_start, end: tokens[index - 1].span.end }),
                }));
            }
        }
    }
    let end = tokens.get(index)?.span.end;
    index += 1;
    let object_identity = format!("ix://{package}/{name}");
    let wire = json!({
        "identity": object_identity,
        "displayName": object_identity,
        "kind": {"module": package, "name": "object_type"},
        "roles": [],
        "origin": source_origin(parsed, Span { start, end }),
        "constraints": [], "extensions": [], "unknownPolicy": "reject",
        "supertypes": supertypes.iter().map(|(supertype, _)| format!("ix://{package}/{supertype}")).collect::<Vec<_>>(),
        "fields": fields, "operations": operations, "relationships": relationships,
        "identityFields": identity_fields.iter().map(|field| format!("ix://{package}/{name}/{field}")).collect::<Vec<_>>(),
        "clauses": clauses,
    });
    Some((
        ObjectRead {
            links: ObjectLinks {
                name: name.clone(),
                span: Span { start, end },
                type_index: 0,
                supertypes,
                fields: field_links,
                operations: operation_links,
            },
            name,
            name_span,
            wire,
            additional_types,
            inline_integers,
            collection_fields,
            member_names,
            relationship_targets,
        },
        index,
    ))
}

#[ix_trace_rs::string_edge]
fn read_scalar_alias(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
) -> Option<(Value, String, usize)> {
    let start = tokens.get(index)?.span.start;
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != "=" {
        return None;
    }
    index += 1;
    let native = tokens.get(index)?.text.as_str();
    let scalar = match native {
        "Int" | "Integer" => "integer",
        "Boolean" => "boolean",
        "Text" => "text",
        _ => return None,
    };
    index += 1;
    let (bounds, next) = read_scalar_bounds(tokens, index)?;
    index = next;
    if tokens.get(index)?.text != ";" {
        return None;
    }
    let end = tokens.get(index)?.span.end;
    index += 1;
    let identity = format!("ix://{package}/{name}");
    let applies_to = match native {
        "Int" | "Integer" => "ix://filament/native/Integer",
        "Boolean" => "ix://filament/native/Boolean",
        "Text" => "ix://filament/native/Text",
        _ => return None,
    };
    let constraints = bounds
        .into_iter()
        .map(|(keyword, value)| {
            let constraint_identity = format!("{identity}/constraints/{keyword}");
            json!({
                "identity": constraint_identity,
                "keyword": keyword,
                "operands": {"value": value},
                "appliesTo": applies_to,
                "diagnosticCode": format!("bound.{keyword}"),
                "origin": source_origin(parsed, Span { start, end }),
            })
        })
        .collect::<Vec<_>>();
    Some((
        scalar_type_definition(
            package,
            &identity,
            scalar,
            constraints,
            source_origin(parsed, Span { start, end }),
        ),
        name,
        index,
    ))
}

/// The shared bounded integer definition, constraints and exact inline span.
#[implements("FR-710-AC-1", "FR-710-AC-15")]
fn read_inline_integer(
    tokens: &[Token],
    index: usize,
    type_start: usize,
    package: &str,
    identity: &str,
    parsed: &FormsSource,
) -> Option<(Value, (String, Span), usize)> {
    let (bounds, next) = read_scalar_bounds(tokens, index)?;
    let span = Span {
        start: type_start,
        end: tokens.get(next.checked_sub(1)?)?.span.end,
    };
    let (org, package_name) = package.split_once('/')?;
    let identities = PackageIdentity::new(org, package_name);
    let alias = fsl_semantics::model::intake::type_identity_segment(package, identity)?.to_owned();
    let origin = json!({"source": source_span(parsed, span)});
    let constraints = bounds
        .into_iter()
        .map(|(keyword, value)| {
            Some(json!({
                "identity": identities.type_constraint_identity(&alias, keyword).ok()?,
                "keyword": keyword, "operands": {"value":value},
                "appliesTo": "ix://filament/native/Integer",
                "diagnosticCode": format!("bound.{keyword}"),
                "origin": origin,
            }))
        })
        .collect::<Option<Vec<_>>>()?;
    Some((
        scalar_type_definition(package, identity, "integer", constraints, origin),
        (alias, span),
        next,
    ))
}

#[implements("FR-710-AC-15")]
fn scalar_type_definition(
    package: &str,
    identity: &str,
    scalar: &str,
    constraints: Vec<Value>,
    origin: Value,
) -> Value {
    json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": package, "name": "value_type"}, "roles": [],
        "origin": origin, "extensions": [], "unknownPolicy": "reject",
        "scalar": scalar, "constraints": constraints,
    })
}

#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-15")]
fn read_scalar_bounds(
    tokens: &[Token],
    mut index: usize,
) -> Option<(Vec<(&'static str, String)>, usize)> {
    let mut bounds = Vec::new();
    if tokens.get(index).is_some_and(|token| token.text == "[") {
        index += 1;
        let lower = signed_integer(tokens, &mut index)?;
        if tokens.get(index)?.text != "," {
            return None;
        }
        index += 1;
        let upper = signed_integer(tokens, &mut index)?;
        if tokens.get(index)?.text != "]" {
            return None;
        }
        index += 1;
        bounds.extend([("min", lower), ("max", upper)]);
    }
    Some((bounds, index))
}

#[ix_trace_rs::string_edge]
fn signed_integer(tokens: &[Token], index: &mut usize) -> Option<String> {
    let negative = tokens.get(*index)?.text == "-";
    if negative {
        *index += 1;
    }
    let digits = tokens.get(*index)?.text.as_str();
    if !digits.bytes().all(|byte| byte.is_ascii_digit()) {
        return None;
    }
    *index += 1;
    Some(if negative {
        format!("-{digits}")
    } else {
        digits.to_owned()
    })
}

#[ix_trace_rs::string_edge]
fn read_variant_type(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
) -> Option<(Value, String, usize)> {
    let start = tokens.get(index)?.span.start;
    if tokens.get(index)?.text == "ordered" {
        index += 1;
    }
    let kind = tokens.get(index)?.text.as_str();
    if kind != "enum" && kind != "union" {
        return None;
    }
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != "{" {
        return None;
    }
    index += 1;
    let mut variants = Vec::new();
    while tokens.get(index)?.text != "}" {
        if tokens.get(index)?.text == "," {
            index += 1;
            continue;
        }
        let case_start = tokens.get(index)?.span.start;
        let case_name = tokens.get(index)?.text.clone();
        index += 1;
        let mut payload_type = None;
        if kind == "union" && tokens.get(index).is_some_and(|token| token.text == "(") {
            index += 1;
            let payload = tokens.get(index)?.text.clone();
            index += 1;
            while tokens.get(index)?.text != ")" {
                index += 1;
            }
            let mut reference = type_ref(&payload, package);
            if matches!(payload.as_str(), "Int" | "Integer") {
                reference = "ix://filament/native/Integer".to_owned();
            }
            payload_type = Some(reference);
            index += 1;
        }
        if kind == "enum" && tokens.get(index).is_some_and(|token| token.text == "=") {
            index += 2;
        }
        let case_end = tokens
            .get(index.saturating_sub(1))
            .map_or(case_start, |token| token.span.end);
        let case_identity = format!("ix://{package}/variant/{name}-{case_name}");
        let mut case = json!({
            "identity": case_identity,
            "name": case_name,
            "origin": source_origin(parsed, Span { start: case_start, end: case_end }),
        });
        if let Some(payload_type) = payload_type {
            case["payloadType"] = json!(payload_type);
        }
        variants.push(case);
        if tokens.get(index).is_some_and(|token| token.text == ",") {
            index += 1;
        }
    }
    let end = tokens.get(index)?.span.end;
    index += 1;
    let identity = format!("ix://{package}/{name}");
    Some((
        json!({
            "identity": identity,
            "displayName": name,
            "kind": {"module": package, "name": "variant_type"},
            "roles": [], "origin": source_origin(parsed, Span { start, end }),
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "variants": variants,
        }),
        name,
        index,
    ))
}

#[ix_trace_rs::string_edge]
fn read_map_type(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
) -> Option<(Value, String, usize)> {
    let start = tokens.get(index)?.span.start;
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != "=" || tokens.get(index + 1)?.text != "Map" {
        return None;
    }
    index += 2;
    if tokens.get(index)?.text != "<" {
        return None;
    }
    index += 1;
    let keys = tokens.get(index)?.text.clone();
    index += 1;
    let mut nesting = 0usize;
    while let Some(token) = tokens.get(index) {
        match token.text.as_str() {
            "<" | "[" => nesting += 1,
            ">" | "]" if nesting > 0 => nesting -= 1,
            "," if nesting == 0 => break,
            _ => {}
        }
        index += 1;
    }
    index += 1;
    let values = tokens.get(index)?.text.clone();
    index += 1;
    nesting = 0;
    while let Some(token) = tokens.get(index) {
        match token.text.as_str() {
            "<" | "[" => nesting += 1,
            ">" if nesting == 0 => break,
            ">" | "]" if nesting > 0 => nesting -= 1,
            _ => {}
        }
        index += 1;
    }
    index += 1;
    if tokens.get(index)?.text != "[" {
        return None;
    }
    index += 1;
    let lower = signed_integer(tokens, &mut index)?.parse::<u64>().ok()?;
    if tokens.get(index)?.text != "," {
        return None;
    }
    index += 1;
    let upper = if tokens.get(index)?.text == "*" {
        index += 1;
        None
    } else {
        let value = tokens.get(index)?.text.parse::<u64>().ok()?;
        index += 1;
        Some(value)
    };
    if tokens.get(index)?.text != "]" {
        return None;
    }
    index += 1;
    if tokens.get(index)?.text != ";" {
        return None;
    }
    index += 1;
    Some((
        json!({
            "identity": format!("ix://{package}/{name}"),
            "displayName": name,
            "kind": "map",
            "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "keys": type_ref(&keys, package),
            "values": type_ref(&values, package),
            "bound": {"lower": lower, "upper": upper},
            "origin": source_origin(parsed, Span { start, end: tokens[index - 1].span.end }),
        }),
        name,
        index,
    ))
}

#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-24")]
fn read_event_type(
    tokens: &[Token],
    index: usize,
    package: &str,
    parsed: &FormsSource,
    refusal: &mut Option<Span>,
) -> Option<(ObjectRead, usize)> {
    let occurs_index = (index..tokens.len()).find(|candidate| {
        tokens[*candidate].text == "occurs"
            && tokens[index..=*candidate]
                .iter()
                .any(|token| token.text == "{")
    })?;
    let occurrence = tokens.get(occurs_index + 1)?.text.clone();
    let (mut event, next) = read_object(tokens, index, package, parsed, refusal)?;
    let event_name = event.name.clone();
    event.wire["kind"]["name"] = json!("event_type");
    event.wire["supertypes"] = json!([]);
    event.wire["occurrenceField"] = json!(format!("ix://{package}/{event_name}/{occurrence}"));
    if let Some(object) = event.wire.as_object_mut() {
        object.remove("relationships");
    }
    Some((event, next))
}

#[ix_trace_rs::string_edge]
fn read_namespace(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
) -> Option<(Value, String, usize)> {
    let start = tokens.get(index)?.span.start;
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != "{" {
        return None;
    }
    index += 1;
    let mut members = Vec::new();
    let mut vocabulary = Vec::new();
    while tokens.get(index)?.text != "}" {
        match tokens.get(index)?.text.as_str() {
            "members" => {
                index += 1;
                while tokens.get(index)?.text != ";" {
                    if tokens.get(index)?.text != "," {
                        members.push(format!("ix://{package}/{}", tokens[index].text));
                    }
                    index += 1;
                }
                index += 1;
            }
            "term" => {
                let term_start = tokens.get(index)?.span.start;
                index += 1;
                let term = tokens.get(index)?.text.clone();
                index += 1;
                if tokens.get(index)?.text != "=" {
                    return None;
                }
                index += 1;
                let doc = serde_json::from_str::<String>(&tokens.get(index)?.text).ok()?;
                index += 1;
                if tokens.get(index)?.text != ";" {
                    return None;
                }
                let term_end = tokens.get(index)?.span.end;
                index += 1;
                vocabulary.push(json!({
                    "term": term,
                    "doc": doc,
                    "origin": source_origin(parsed, Span { start: term_start, end: term_end }),
                }));
            }
            _ => return None,
        }
    }
    let end = tokens.get(index)?.span.end;
    index += 1;
    let identity = format!("ix://{package}/{name}");
    Some((
        json!({
            "identity": identity,
            "displayName": name,
            "kind": {"module": package, "name": "namespace"},
            "roles": [],
            "origin": source_origin(parsed, Span { start, end }),
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "supertypes": [], "fields": [], "operations": [], "relationships": [],
            "identityFields": [], "members": members, "vocabulary": vocabulary,
        }),
        name,
        index,
    ))
}
#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-24")]
fn read_state_machine(
    tokens: &[Token],
    index: usize,
    package: &str,
    parsed: &FormsSource,
    refusal: &mut Option<Span>,
) -> Option<(ObjectRead, usize)> {
    let (mut machine, next) = read_object(tokens, index, package, parsed, refusal)?;
    let name = machine.name.clone();
    let states_index = (index..next).find(|candidate| tokens[*candidate].text == "states")?;
    let mut cursor = states_index + 2;
    let mut states = Vec::new();
    while tokens.get(cursor)?.text != ")" {
        if tokens.get(cursor)?.text != "," {
            let state = tokens[cursor].text.clone();
            states.push(json!({
                "identity": format!("ix://{package}/{name}/{state}"),
                "name": state,
                "origin": source_origin(parsed, tokens[cursor].span),
            }));
        }
        cursor += 1;
    }
    let mut transitions = Vec::new();
    let mut serial = 0;
    cursor = states_index + 2;
    while cursor < next {
        if tokens[cursor].text != "transition" {
            cursor += 1;
            continue;
        }
        let start = tokens[cursor].span.start;
        cursor += 1;
        let from = tokens.get(cursor)?.text.clone();
        cursor += 1;
        if tokens.get(cursor)?.text != "->" {
            return None;
        }
        cursor += 1;
        let to = tokens.get(cursor)?.text.clone();
        cursor += 1;
        if tokens.get(cursor)?.text != "on" {
            return None;
        }
        cursor += 1;
        let trigger = tokens.get(cursor)?.text.clone();
        cursor += 1;
        let mut emits = Vec::new();
        if tokens
            .get(cursor)
            .is_some_and(|token| token.text == "emits")
        {
            cursor += 1;
            while tokens.get(cursor)?.text != ";" {
                if tokens.get(cursor)?.text != "," {
                    emits.push(format!("ix://{package}/{}", tokens[cursor].text));
                }
                cursor += 1;
            }
        }
        if tokens.get(cursor)?.text != ";" {
            return None;
        }
        let end = tokens[cursor].span.end;
        transitions.push(json!({
            "identity": format!("ix://{package}/{name}/transition{serial}"),
            "from": format!("ix://{package}/{name}/{from}"),
            "to": format!("ix://{package}/{name}/{to}"),
            "trigger": format!("ix://{package}/{name}/{trigger}"),
            "emits": emits,
            "origin": source_origin(parsed, Span { start, end }),
        }));
        serial += 1;
        cursor += 1;
    }
    machine.wire["kind"]["name"] = json!("machine");
    machine.wire["identityFields"] = json!([]);
    machine.wire["states"] = json!(states);
    machine.wire["transitions"] = json!(transitions);
    Some((machine, next))
}

#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-4")]
#[implements("FR-710-AC-24")]
fn read_process(
    tokens: &[Token],
    index: usize,
    package: &str,
    parsed: &FormsSource,
    refusal: &mut Option<Span>,
) -> Option<(ObjectRead, usize)> {
    let (mut process, next) = read_object(tokens, index, package, parsed, refusal)?;
    let name = process.name.clone();
    let mut steps = Vec::new();
    let mut cursor = index;
    while cursor < next {
        if tokens[cursor].text != "step" {
            cursor += 1;
            continue;
        }
        let start = tokens[cursor].span.start;
        cursor += 1;
        let step_name_span = tokens.get(cursor)?.span;
        let step_name = tokens.get(cursor)?.text.clone();
        process
            .member_names
            .push((step_name.clone(), step_name_span));
        cursor += 1;
        if tokens.get(cursor)?.text != ":" {
            return None;
        }
        cursor += 1;
        let step_kind = match tokens.get(cursor)?.text.as_str() {
            "begin" => "command".to_owned(),
            step_kind => step_kind.to_owned(),
        };
        cursor += 1;
        let mut consumes = Vec::new();
        let mut emits = Vec::new();
        while tokens.get(cursor)?.text != ";" {
            let member = match tokens[cursor].text.as_str() {
                "consumes" => Some(&mut consumes),
                "emits" => Some(&mut emits),
                _ => None,
            };
            if let Some(values) = member {
                cursor += 1;
                while tokens.get(cursor)?.text != ";"
                    && tokens.get(cursor)?.text != "consumes"
                    && tokens.get(cursor)?.text != "emits"
                {
                    if tokens.get(cursor)?.text != "," {
                        values.push(format!("ix://{package}/{}", tokens[cursor].text));
                    }
                    cursor += 1;
                }
            } else {
                cursor += 1;
            }
        }
        let end = tokens[cursor].span.end;
        steps.push(json!({
            "identity": format!("ix://{package}/{name}/{step_name}"),
            "name": step_name,
            "stepKind": step_kind,
            "consumes": consumes,
            "emits": emits,
            "origin": source_origin(parsed, Span { start, end }),
        }));
        cursor += 1;
    }
    process.member_names.sort_by_key(|(_, span)| span.start);
    process.wire["kind"]["name"] = json!("process");
    process.wire["identityFields"] = if process.links.supertypes.is_empty() {
        json!(process.wire["fields"]
            .as_array()?
            .iter()
            .filter_map(|field| field.get("identity").and_then(Value::as_str))
            .map(str::to_owned)
            .collect::<Vec<_>>())
    } else {
        json!([])
    };
    process.wire["steps"] = json!(steps);
    Some((process, next))
}

#[ix_trace_rs::string_edge]
fn read_store(
    tokens: &[Token],
    index: usize,
    package: &str,
    parsed: &FormsSource,
    refusal: &mut Option<Span>,
) -> Option<(ObjectRead, usize)> {
    let (mut store, next) = read_object(tokens, index, package, parsed, refusal)?;
    let mut cursor = index + 2;
    if tokens.get(cursor)?.text != "persists" {
        return None;
    }
    cursor += 1;
    let mut persists = Vec::new();
    while tokens.get(cursor)?.text != "{" {
        if tokens.get(cursor)?.text != "," {
            persists.push(format!("ix://{package}/{}", tokens[cursor].text));
        }
        cursor += 1;
    }
    store.wire["kind"]["name"] = json!("store");
    store.wire["identityFields"] = json!([]);
    store.wire["supertypes"] = json!([]);
    store.wire["fields"] = json!([]);
    store.wire["relationships"] = json!([]);
    store.wire["persists"] = json!(persists);
    Some((store, next))
}

#[ix_trace_rs::string_edge]
fn read_dimension(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
) -> Option<(Value, String, usize)> {
    let start = tokens.get(index)?.span.start;
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != ";" {
        return None;
    }
    let end = tokens.get(index)?.span.end;
    index += 1;
    Some((
        json!({
            "identity": format!("ix://{package}/dimension/{name}"),
            "name": name,
            "base": true,
            "terms": [],
            "origin": source_origin(parsed, Span { start, end }),
        }),
        name,
        index,
    ))
}

#[ix_trace_rs::string_edge]
fn read_unit(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
) -> Option<(Value, String, usize)> {
    let start = tokens.get(index)?.span.start;
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != ":" {
        return None;
    }
    index += 1;
    let dimension = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != "=" {
        return None;
    }
    index += 1;
    if tokens.get(index)?.text != "rational" || tokens.get(index + 1)?.text != "(" {
        return None;
    }
    index += 2;
    let numerator = signed_integer(tokens, &mut index)?;
    if tokens.get(index)?.text != "," {
        return None;
    }
    index += 1;
    let denominator = signed_integer(tokens, &mut index)?;
    if tokens.get(index)?.text != ")" {
        return None;
    }
    index += 1;
    let scale = if denominator == "1" {
        numerator
    } else {
        format!("{numerator}/{denominator}")
    };
    if tokens.get(index)?.text != ";" {
        return None;
    }
    let end = tokens.get(index)?.span.end;
    index += 1;
    Some((
        json!({
            "identity": format!("ix://{package}/unit/{name}"),
            "name": name,
            "dimension": format!("ix://{package}/dimension/{dimension}"),
            "scale": scale,
            "offset": "0",
            "origin": source_origin(parsed, Span { start, end }),
        }),
        name,
        index,
    ))
}

#[ix_trace_rs::string_edge]
fn read_tuple_type(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
) -> Option<(Value, String, usize)> {
    let start = tokens.get(index)?.span.start;
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != "(" {
        return None;
    }
    index += 1;
    let mut positions = Vec::new();
    while tokens.get(index)?.text != ")" {
        if tokens.get(index)?.text == "," {
            index += 1;
            continue;
        }
        let position_start = tokens.get(index)?.span.start;
        let type_name = tokens.get(index)?.text.clone();
        index += 1;
        let mut nesting = 0usize;
        while let Some(token) = tokens.get(index) {
            match token.text.as_str() {
                "<" | "[" => nesting += 1,
                ">" | "]" if nesting > 0 => nesting -= 1,
                "," | ")" if nesting == 0 => break,
                _ => {}
            }
            index += 1;
        }
        let position_end = tokens
            .get(index.saturating_sub(1))
            .map_or(position_start, |token| token.span.end);
        let ordinal = positions.len();
        positions.push(json!({
            "identity": format!("ix://{package}/{name}/p{ordinal}"),
            "typeRef": type_ref(&type_name, package),
            "origin": source_origin(parsed, Span { start: position_start, end: position_end }),
        }));
    }
    index += 1;
    if tokens.get(index)?.text != ";" {
        return None;
    }
    let end = tokens.get(index)?.span.end;
    index += 1;
    let identity = format!("ix://{package}/{name}");
    Some((
        json!({
            "identity": identity,
            "displayName": name,
            "kind": {"module": package, "name": "tuple_type"},
            "roles": [], "origin": source_origin(parsed, Span { start, end }),
            "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "positions": positions,
        }),
        name,
        index,
    ))
}

/// A relationship end's multiplicity; an unbounded `upper` is left out, as
/// the Semantic IR schema admits no `null` bound.
#[implements("FR-710-AC-21", "FR-710-AC-23", "FR-710-AC-24")]
fn end_multiplicity(lower: u64, upper: Option<u64>, ordered: bool, unique: bool) -> Value {
    let mut multiplicity = json!({"lower": lower, "ordered": ordered, "unique": unique});
    if let Some(upper) = upper {
        multiplicity["upper"] = json!(upper);
    }
    multiplicity
}

struct CollectionFieldType {
    type_reference: String,
    lower: u64,
    upper: Option<u64>,
    ordered: bool,
    unique: bool,
    next: usize,
}

/// The admitted field multiplicity flags for one outer collection wrapper.
#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-23", "FR-710-AC-24")]
fn collection_flags(kind: &str) -> Option<(bool, bool)> {
    match kind {
        "Sequence" => Some((true, false)),
        "Set" => Some((false, true)),
        "Bag" => Some((false, false)),
        "OrderedSet" => Some((true, true)),
        _ => None,
    }
}

/// Find a collection field whose type-reference bounds are followed by the
/// separate field-multiplicity suffix allowed by `DomainField` grammar.
#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-22", "FR-710-AC-24")]
fn collection_field_second_multiplicity(tokens: &[Token], object_start: usize) -> Option<Span> {
    let mut index = object_start;
    while tokens.get(index)?.text != "{" {
        index += 1;
    }
    index += 1;
    while tokens.get(index)?.text != "}" {
        if tokens.get(index + 1).is_some_and(|token| token.text == ":") {
            let type_start = index + 2;
            let kind = tokens.get(type_start)?.text.as_str();
            if collection_flags(kind).is_some() && tokens.get(type_start + 1)?.text == "<" {
                let mut depth = 0usize;
                let mut end = type_start + 1;
                while let Some(token) = tokens.get(end) {
                    match token.text.as_str() {
                        "<" => depth += 1,
                        ">" => {
                            depth = depth.checked_sub(1)?;
                            if depth == 0 {
                                break;
                            }
                        }
                        _ => {}
                    }
                    end += 1;
                }
                if tokens.get(end)?.text != ">" {
                    return None;
                }
                end += 1;
                if tokens.get(end).is_some_and(|token| token.text == "[") {
                    end = read_collection_bounds(tokens, end)?.2;
                }
                if tokens.get(end).is_some_and(|token| token.text == "?") {
                    end += 1;
                }
                if tokens.get(end).is_some_and(|token| token.text == "[") {
                    return tokens.get(end).map(|token| token.span);
                }
            }
            index = skip_statement(tokens, index)?;
        } else {
            // Operations, invariants, relationships and other braced members
            // are not field declarations; skip their whole member body so a
            // parameter or body expression cannot be mistaken for a field.
            index = skip_object_member(tokens, index)?;
        }
    }
    None
}

#[ix_trace_rs::string_edge]
fn skip_object_member(tokens: &[Token], mut index: usize) -> Option<usize> {
    let mut brace_depth = 0usize;
    while let Some(token) = tokens.get(index) {
        match token.text.as_str() {
            "{" => brace_depth += 1,
            "}" if brace_depth > 0 => {
                brace_depth -= 1;
                if brace_depth == 0 {
                    return Some(index + 1);
                }
            }
            ";" if brace_depth == 0 => return Some(index + 1),
            "}" => return Some(index),
            _ => {}
        }
        index += 1;
    }
    None
}

/// Lower a top-level collection wrapper to the field's element type and
/// multiplicity. The collection itself is not emitted as a value-type node.
#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-21", "FR-710-AC-23", "FR-710-AC-24")]
fn read_collection_field_type(
    tokens: &[Token],
    start: usize,
    owner: &str,
    field: &str,
    package: &str,
    parsed: &FormsSource,
    additional_types: &mut Vec<Value>,
    inline_integers: &mut Vec<(String, Span)>,
    ordered: bool,
    unique: bool,
) -> Option<CollectionFieldType> {
    if tokens.get(start + 1)?.text != "<" {
        return None;
    }
    let element_start = start + 2;
    let (type_reference, element_end) = read_collection_element_type(
        tokens,
        element_start,
        owner,
        field,
        package,
        parsed,
        additional_types,
        inline_integers,
        format!("Option_{owner}_{field}"),
    )?;
    if tokens.get(element_end)?.text != ">" {
        return None;
    }
    let mut next = element_end + 1;
    let (lower, upper) = if tokens.get(next).is_some_and(|token| token.text == "[") {
        let (lower, upper, after) = read_collection_bounds(tokens, next)?;
        next = after;
        (lower, upper)
    } else {
        (0, None)
    };
    Some(CollectionFieldType {
        type_reference,
        lower,
        upper,
        ordered,
        unique,
        next,
    })
}

/// Lower an element type recursively through Option while retaining native
/// or package types as the terminal value type. Nested collection wrappers
/// are outside this field lowering contract.
#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-24")]
fn read_collection_element_type(
    tokens: &[Token],
    start: usize,
    owner: &str,
    field: &str,
    package: &str,
    parsed: &FormsSource,
    additional_types: &mut Vec<Value>,
    inline_integers: &mut Vec<(String, Span)>,
    option_identity: String,
) -> Option<(String, usize)> {
    let type_name = tokens.get(start)?.text.as_str();
    if type_name == "Option" {
        if tokens.get(start + 1)?.text != "<" {
            return None;
        }
        let inner_start = start + 2;
        let (inner, inner_end) = read_collection_element_type(
            tokens,
            inner_start,
            owner,
            field,
            package,
            parsed,
            additional_types,
            inline_integers,
            format!("{option_identity}_inner"),
        )?;
        if tokens.get(inner_end)?.text != ">" {
            return None;
        }
        let identity = format!("ix://{package}/{option_identity}");
        additional_types.push(json!({
            "identity": identity,
            "displayName": format!("Option<{}>", type_name_for_display(tokens, inner_start, inner_end)),
            "kind": "option",
            "roles": [],
            "inner": inner,
            "constraints": [],
            "extensions": [],
            "unknownPolicy": "reject",
            "origin": source_origin(parsed, Span {
                start: tokens[start].span.start,
                end: tokens[inner_end].span.end,
            }),
        }));
        return Some((identity, inner_end + 1));
    }
    if collection_flags(type_name).is_some() {
        return None;
    }
    if type_name == "Int" && tokens.get(start + 1)?.text == "[" {
        let (org, package_name) = package.split_once('/')?;
        let identities = PackageIdentity::new(org, package_name);
        let identity = identities.alias_identity(owner, field).ok()?;
        let (definition, inline, next) = read_inline_integer(
            tokens,
            start + 1,
            tokens.get(start)?.span.start,
            package,
            &identity,
            parsed,
        )?;
        additional_types.push(definition);
        inline_integers.push(inline);
        return Some((identity, next));
    }
    Some((type_ref(type_name, package), start + 1))
}

#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-24")]
fn type_name_for_display(tokens: &[Token], start: usize, end: usize) -> String {
    tokens[start..end]
        .iter()
        .map(|token| token.text.as_str())
        .collect::<Vec<_>>()
        .join("")
}

#[ix_trace_rs::string_edge]
fn read_collection_bounds(tokens: &[Token], mut index: usize) -> Option<(u64, Option<u64>, usize)> {
    index += 1;
    let lower = tokens.get(index)?.text.parse().ok()?;
    index += 1;
    if tokens.get(index)?.text != "," {
        return None;
    }
    index += 1;
    let upper = if tokens.get(index)?.text == "*" {
        None
    } else {
        Some(tokens.get(index)?.text.parse().ok()?)
    };
    index += 1;
    if tokens.get(index)?.text != "]" {
        return None;
    }
    Some((lower, upper, index + 1))
}

#[ix_trace_rs::string_edge]
fn read_multiplicity(
    tokens: &[Token],
    mut index: usize,
) -> Option<(u64, Option<u64>, bool, bool, usize)> {
    if tokens.get(index)?.text != "[" {
        return None;
    }
    index += 1;
    let lower = tokens.get(index)?.text.parse().ok()?;
    index += 1;
    if tokens.get(index)?.text != "," {
        return None;
    }
    index += 1;
    let upper = if tokens.get(index)?.text == "*" {
        None
    } else {
        Some(tokens.get(index)?.text.parse().ok()?)
    };
    index += 1;
    if tokens.get(index)?.text != "]" {
        return None;
    }
    index += 1;
    let ordered = tokens
        .get(index)
        .is_some_and(|token| token.text == "ordered");
    if ordered {
        index += 1;
    }
    let explicit_unique = tokens
        .get(index)
        .is_some_and(|token| token.text == "unique");
    if explicit_unique {
        index += 1;
    }
    let unique = true;
    Some((lower, upper, ordered, unique, index))
}

#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-4")]
#[implements("FR-710-AC-15")]
#[implements("FR-710-AC-24")]
fn read_operation(
    tokens: &[Token],
    mut index: usize,
    owner: &str,
    package: &str,
    parsed: &FormsSource,
) -> Option<OperationRead> {
    let start = tokens.get(index)?.span.start;
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != "(" {
        return None;
    }
    index += 1;
    let mut params = Vec::new();
    let mut additional_types = Vec::new();
    let mut inline_integers = Vec::new();
    let mut read_type = |index: usize, parameter: Option<&str>| {
        let type_name = tokens.get(index)?.text.as_str();
        if type_name != "Int" || tokens.get(index + 1)?.text != "[" {
            return read_member_type_ref(tokens, index, type_name, package);
        }
        let (org, package_name) = package.split_once('/')?;
        let identities = PackageIdentity::new(org, package_name);
        let operation = identities.alias_identity(owner, &name).ok()?;
        let operation = fsl_semantics::model::intake::type_identity_segment(package, &operation)?;
        let identity = match parameter {
            Some(parameter) => {
                identities.alias_identity(&format!("{operation}Parameter"), parameter)
            }
            None => identities.alias_identity(operation, "result"),
        }
        .ok()?;
        let (definition, inline, next) = read_inline_integer(
            tokens,
            index + 1,
            tokens.get(index)?.span.start,
            package,
            &identity,
            parsed,
        )?;
        additional_types.push(definition);
        inline_integers.push(inline);
        Some((identity, next))
    };
    while tokens.get(index)?.text != ")" {
        if tokens.get(index)?.text == "," {
            index += 1;
            continue;
        }
        let parameter_start = tokens.get(index)?.span.start;
        let parameter_name = tokens.get(index)?.text.clone();
        index += 1;
        if tokens.get(index)?.text != ":" {
            return None;
        }
        index += 1;
        let (reference, next) = read_type(index, Some(&parameter_name))?;
        index = next;
        let parameter_end = tokens.get(index.saturating_sub(1))?.span.end;
        params.push(json!({
            "identity": format!("ix://{package}/{owner}/{name}/{parameter_name}"),
            "name": parameter_name,
            "typeRef": reference,
            "presence": "required", "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "origin": source_origin(parsed, Span { start: parameter_start, end: parameter_end }),
        }));
        if tokens.get(index)?.text != ")" && tokens.get(index)?.text != "," {
            return None;
        }
    }
    index += 1;
    let returns = if tokens.get(index).is_some_and(|token| token.text == ":") {
        index += 1;
        let type_name = tokens.get(index)?.text.clone();
        let (reference, next) = if type_name == "Option" {
            read_collection_element_type(
                tokens,
                index,
                owner,
                &format!("{name}_result"),
                package,
                parsed,
                &mut additional_types,
                &mut inline_integers,
                format!(
                    "operation-option-result-{}-{}-{}-{}",
                    owner.len(),
                    owner,
                    name.len(),
                    name
                ),
            )?
        } else if type_name == "Int" {
            let (reference, next) = read_type(index, None)?;
            (reference, next)
        } else {
            (type_ref(&type_name, package), index + 1)
        };
        index = next;
        Some(json!({
            "typeRef": reference,
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
            "nullable": false,
        }))
    } else {
        None
    };
    let redefines = read_member_target(tokens, &mut index)?;
    let mut modifies_receiver = Vec::new();
    let mut receiver_fields = Vec::new();
    let mut creates = Vec::new();
    let mut deletes = Vec::new();
    while tokens.get(index)?.text != ";" && tokens.get(index)?.text != "{" {
        match tokens.get(index)?.text.as_str() {
            "modifies" => {
                index += 1;
                while tokens.get(index)?.text != ";"
                    && tokens.get(index)?.text != "{"
                    && tokens.get(index)?.text != "creates"
                    && tokens.get(index)?.text != "deletes"
                {
                    if tokens[index].text == "self"
                        && tokens.get(index + 1).is_some_and(|token| token.text == ".")
                    {
                        if let Some(field) = tokens.get(index + 2) {
                            receiver_fields.push((field.text.clone(), field.span));
                            modifies_receiver
                                .push(format!("ix://{package}/{owner}/{}", field.text));
                        }
                        index += 3;
                    } else {
                        index += 1;
                    }
                }
            }
            "creates" => {
                index += 1;
                if let Some(target) = tokens.get(index) {
                    creates.push(format!("ix://{package}/{}", target.text));
                    index += 1;
                }
            }
            "deletes" => {
                index += 1;
                if let Some(target) = tokens.get(index) {
                    deletes.push(format!("ix://{package}/{}", target.text));
                    index += 1;
                }
            }
            _ => index += 1,
        }
    }
    let mut preconditions = Vec::new();
    let mut postconditions = Vec::new();
    let mut clauses = Vec::new();
    let mut clause_member_names = Vec::new();
    if tokens.get(index)?.text == ";" {
        index += 1;
    } else {
        if tokens.get(index)?.text != "{" {
            return None;
        }
        index += 1;
        while tokens.get(index)?.text != "}" {
            let member = tokens.get(index)?.text.as_str();
            if member != "pre" && member != "post" {
                return None;
            }
            let clause_name = tokens.get(index + 1)?;
            clause_member_names.push((clause_name.text.clone(), clause_name.span));
            let (clause, next) =
                read_clause_declaration(tokens, index, owner, package, parsed, true)?;
            let clause_id = clause["clauseId"].as_str()?.to_owned();
            clauses.push(clause);
            if member == "pre" {
                preconditions.push(json!(clause_id));
            } else {
                postconditions.push(json!(clause_id));
            }
            index = next;
        }
        index += 1;
    }
    let end = tokens.get(index.saturating_sub(1))?.span.end;
    let mut operation = json!({
        "identity": format!("ix://{package}/{owner}/{name}"),
        "name": name, "params": params, "pre": preconditions, "post": postconditions,
        "origin": source_origin(parsed, Span { start, end }),
        "frame": {"modifies": [], "modifies_receiver": modifies_receiver, "creates": creates, "deletes": deletes},
    });
    if let Some(returns) = returns {
        operation["returns"] = returns;
    }
    Some(OperationRead {
        operation,
        additional_types,
        inline_integers,
        links: OperationLink {
            name,
            redefines,
            receiver_fields,
        },
        clauses,
        member_names: clause_member_names,
        next: index,
    })
}

/// Parsed operation output, generated types and the spans of its clause members.
struct OperationRead {
    operation: Value,
    additional_types: Vec<Value>,
    inline_integers: Vec<(String, Span)>,
    links: OperationLink,
    clauses: Vec<Value>,
    member_names: Vec<(String, Span)>,
    next: usize,
}

/// An optional `redefines Owner :: member` at `index`, which it advances past.
/// `None` is a malformed target, `Some(None)` an absent one.
#[ix_trace_rs::string_edge]
fn read_member_target(tokens: &[Token], index: &mut usize) -> Option<Option<MemberTarget>> {
    if tokens
        .get(*index)
        .is_none_or(|token| token.text != "redefines")
    {
        return Some(None);
    }
    let owner = tokens.get(*index + 1)?;
    if tokens.get(*index + 2)?.text != "::" {
        return None;
    }
    let member = tokens.get(*index + 3)?;
    *index += 4;
    Some(Some(MemberTarget {
        owner: owner.text.clone(),
        owner_span: owner.span,
        member: member.text.clone(),
        member_span: member.span,
    }))
}

#[ix_trace_rs::string_edge]
#[implements("FR-710-AC-3")]
fn read_clause_declaration(
    tokens: &[Token],
    mut index: usize,
    owner: &str,
    package: &str,
    parsed: &FormsSource,
    include_identity: bool,
) -> Option<(Value, usize)> {
    let clause_kind = tokens.get(index)?.text.as_str();
    if !matches!(clause_kind, "invariant" | "pre" | "post") {
        return None;
    }
    let start = tokens.get(index)?.span.start;
    index += 1;
    let clause_id = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != "{" {
        return None;
    }
    index += 1;
    let text_start = tokens.get(index)?.span.start;
    let mut depth = 1usize;
    while depth > 0 {
        match tokens.get(index)?.text.as_str() {
            "{" => depth += 1,
            "}" => depth -= 1,
            _ => {}
        }
        if depth > 0 {
            index += 1;
        }
    }
    let text_end = tokens.get(index)?.span.start;
    let end = tokens.get(index)?.span.end;
    let text = parsed
        .source()
        .text()
        .get(text_start..text_end)?
        .trim()
        .to_owned();
    index += 1;
    if tokens.get(index).is_some_and(|token| token.text == ";") {
        index += 1;
    }
    let mut clause = json!({
        "language": "filament",
        "text": text,
        "origin": source_origin(parsed, Span { start, end }),
        "sourceSpan": source_span(parsed, Span { start, end }),
    });
    if include_identity {
        clause["identity"] = json!(format!("ix://{package}/{owner}/{clause_id}"));
        clause["clauseId"] = json!(clause_id);
    }
    Some((clause, index))
}

#[ix_trace_rs::string_edge]
fn read_population(
    tokens: &[Token],
    mut index: usize,
    package: &str,
    parsed: &FormsSource,
) -> Option<(Value, usize)> {
    let start = tokens.get(index)?.span.start;
    let open = tokens.get(index)?.text == "open";
    let symmetric = tokens[index..]
        .iter()
        .take_while(|token| token.text != "population")
        .any(|token| token.text == "symmetric");
    while tokens.get(index)?.text != "population" {
        index += 1;
    }
    index += 1;
    let name = tokens.get(index)?.text.clone();
    index += 1;
    if tokens.get(index)?.text != ":" {
        return None;
    }
    index += 1;
    let first_type = tokens.get(index)?.text.clone();
    let mut members = vec![first_type];
    index += 1;
    while tokens.get(index).is_some_and(|token| token.text == ",") {
        index += 1;
        members.push(tokens.get(index)?.text.clone());
        index += 1;
    }
    if tokens.get(index)?.text != ";" {
        return None;
    }
    let end = tokens.get(index)?.span.end;
    index += 1;
    let identity = format!("ix://{package}/{name}");
    Some((
        json!({
            "identity": identity, "displayName": identity,
            "kind": {"module": package, "name": "population"},
            "members": members.iter().map(|member| format!("ix://{package}/{member}")).collect::<Vec<_>>(),
        "extent": if open { "open" } else { "closed" },
        "symmetric": symmetric,
        "origin": source_origin(parsed, Span { start, end }),
        }),
        index,
    ))
}

#[ix_trace_rs::string_edge]
fn skip_statement(tokens: &[Token], mut index: usize) -> Option<usize> {
    while tokens.get(index)?.text != ";" {
        index += 1;
    }
    Some(index + 1)
}

#[ix_trace_rs::string_edge]
fn type_ref(type_name: &str, package: &str) -> String {
    let native = match type_name {
        "Boolean" => "Boolean",
        "Int" => "Integer",
        "Text" => "Text",
        "Integer" => "Integer",
        "Rational" => "Rational",
        "Float32" => "Float32",
        "Float64" => "Float64",
        "Timestamp" => "Timestamp",
        "UUID" => "UUID",
        "String" => "String",
        "Decimal" => "Decimal",
        "Bytes" => "Bytes",
        "Duration" => "Duration",
        "JsonObject" => "JsonObject",
        "Clock" => "Clock",
        _ => return format!("ix://{package}/{type_name}"),
    };
    format!("ix://filament/native/{native}")
}

#[ix_trace_rs::string_edge]
fn read_member_type_ref(
    tokens: &[Token],
    index: usize,
    type_name: &str,
    package: &str,
) -> Option<(String, usize)> {
    if type_name == "Reference" && tokens.get(index + 1)?.text == "<" {
        let target = tokens.get(index + 2)?.text.as_str();
        if tokens.get(index + 3)?.text != ">" {
            return None;
        }
        return Some((type_ref(target, package), index + 4));
    }
    Some((type_ref(type_name, package), index + 1))
}

/// Project a local locator lexically without changing the authored source.
#[implements("FR-710-AC-14")]
fn source_path(source: &Source) -> String {
    use agent_ix_semantic_ir::diag::is_relative_wire_path;
    use std::path::{Component, Path, PathBuf};

    let locator = source.path().replace('\\', "/");
    let mut normalized = PathBuf::new();
    for component in Path::new(&locator).components() {
        match component {
            Component::CurDir => {}
            Component::ParentDir if normalized.file_name().is_some() => {
                normalized.pop();
            }
            _ => normalized.push(component.as_os_str()),
        }
    }
    let normalized = normalized.to_string_lossy().replace('\\', "/");
    if is_relative_wire_path(&normalized) {
        return normalized;
    }
    Path::new(source.path())
        .file_name()
        .and_then(std::ffi::OsStr::to_str)
        .filter(|name| is_relative_wire_path(name))
        .unwrap_or("model-unit.fsl")
        .to_owned()
}

#[implements("FR-710-AC-14")]
fn source_origin(parsed: &FormsSource, span: Span) -> Value {
    let source = parsed.source();
    let position = source.locate(Span {
        end: span.end,
        ..span
    });
    let (line, column) = position.map_or((1, 1), |position| {
        (position.start.line, position.start.column)
    });
    json!({"source": {
        "sourceIdentity": format!("ix://{}/{}", source.identity().authority, source.identity().identity),
        "path": source_path(source), "startLine": line, "startColumn": column,
    }})
}

#[implements("FR-710-AC-14")]
fn source_span(parsed: &FormsSource, span: Span) -> Value {
    let source = parsed.source();
    let position = source.locate(Span {
        end: span.end,
        ..span
    });
    let (line, column) = position.map_or((1, 1), |position| {
        (position.start.line, position.start.column)
    });
    let (end_line, end_column) =
        position.map_or((1, 1), |position| (position.end.line, position.end.column));
    json!({
        "sourceIdentity": format!("ix://{}/{}", source.identity().authority, source.identity().identity),
        "path": source_path(source), "startLine": line, "startColumn": column,
        "endLine": end_line, "endColumn": end_column,
    })
}

#[implements("FR-710-AC-22", "FR-710-AC-24")]
fn collection_suffix_refusal(parsed: &FormsSource, span: Span) -> CompleteDiagnostic {
    diagnostic(
        parsed,
        CompleteCode::InvalidModelBinding,
        CompleteCause::UnpreservedModelMeaning,
        span,
        "a collection type bound and a separate field multiplicity cannot both be preserved by one admitted field multiplicity",
    )
}

fn diagnostic(
    parsed: &FormsSource,
    code: CompleteCode,
    cause: CompleteCause,
    span: Span,
    message: impl Into<String>,
) -> CompleteDiagnostic {
    *cst::diagnostic::error(
        parsed.source(),
        code,
        cause,
        Phase::Parse,
        span.start,
        span.end,
        message,
    )
}

fn project_diagnostic(source: &Source, diagnostic: &CompleteDiagnostic) -> Diagnostic {
    let code = Code::from_code(diagnostic.code.as_str()).unwrap_or(Code::InvalidModelBinding);
    let span = diagnostic.byte_span().unwrap_or(Span { start: 0, end: 0 });
    *fsl_foundation::diagnostic::error(
        source,
        code,
        diagnostic.phase,
        span.start,
        span.end,
        diagnostic.message.clone(),
    )
}

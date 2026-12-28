// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-096: a check [`Location`] resolves to a [`SourceRegion`] of the unit
//! its declaration was read from.
//!
//! `Origin::Body{index}` starts at the body of function `index`, and
//! `Origin::Measure{index}` at its `decreases` measure. Each path step `i`
//! moves to child `i`, numbered as `Expression::children` numbers them, and
//! the region is the span the node reached carries (FR-091-AC-10) under the
//! unit's `RawSourceRef`. `Origin::TypeDeclaration{name}` names the span of
//! the declared type's name, when the FR-091 assembler read it from the
//! unit. A declaration with no form spans (one built by hand, or
//! synthesized for FR-151 dispatch), a type declared by hand, and
//! `Origin::Expression` have no region: no region of the unit names a
//! position in a tree not read from it. A `generated` occurrence (a node no source position names) is
//! recorded at the root of the least function body, measure, state clause
//! or protocol attempt that reaches its node, or, for a node none of those
//! reaches, at the least declared type name that does
//! (`lowering::enclosing_declarations`), so it resolves here like any other
//! body, clause, attempt or declared-name location.

use std::collections::BTreeMap;
use std::ops::Deref;
use std::sync::Arc;

use fsl_semantics_model::model::domain_package::ParsedOperationClause;
use fsl_forms::{DeclarationSpans, ExpressionSpans};
use fsl_foundation::source::provenance::{RawSourceRef, SourceRegion, SourceRegionRef};
use fsl_foundation::source_map::SourceMap;
use fsl_foundation::Span;
use ix_trace_rs::implements;
use filament_checked::model::refinement::CheckedRefinement;

use super::lookup::step;
use super::source_facts::{OperationClauseFacts, OperationClauseKey};
use super::{CheckCause, PackageDeclarations, SemanticCheckRefusal, SourceCheckedGraph};
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin, OperationClauseKind,
};

/// The source a region is read from, the document it is embedded in, and
/// the sources that own the unit's declarations when it was assembled from
/// several.
#[derive(Clone, Copy)]
struct Document<'a> {
    source: &'a RawSourceRef,
    embedding: Option<&'a SourceMap>,
    source_owners: &'a BTreeMap<String, RawSourceRef>,
    function_sources: &'a BTreeMap<usize, Option<RawSourceRef>>,
}

/// The spans of declarations that are not function or state clause forms: a
/// declared type's name by the name, each declaration site with an
/// expression tree of its own (a temporal clause's `holds` condition,
/// FR-337) by its site name, and the declaration a function synthesized for
/// dispatch was derived from by the function's index.
#[derive(Clone, Copy)]
struct DeclaredSpans<'a> {
    types: &'a BTreeMap<String, Span>,
    sites: &'a BTreeMap<String, ExpressionSpans>,
    synthesized: &'a BTreeMap<usize, Span>,
}

/// The `probabilistic N` declaration an `N`th probabilistic declaration's site
/// name begins with.
#[ix_trace_rs::string_edge]
fn probabilistic_declaration_name(origin: &str) -> Option<&str> {
    let rest = origin.strip_prefix("probabilistic ")?;
    let digits = rest.bytes().take_while(u8::is_ascii_digit).count();
    (digits > 0).then(|| &origin[.."probabilistic ".len() + digits])
}

/// The declaration name of a `dimension <name>`, `unit <name>` or
/// `probabilistic <N>` site origin, `None` for any other origin name.
#[ix_trace_rs::string_edge]
fn nominal_declaration_name(origin: &str) -> Option<&str> {
    origin
        .strip_prefix("dimension ")
        .or_else(|| origin.strip_prefix("unit "))
        .or_else(|| probabilistic_declaration_name(origin))
}

/// A recorded absent origin stays unavailable; older manually built packages
/// without a source entry retain their original single-source behavior.
#[implements("FR-096-AC-1")]
fn function_source<'a>(
    sources: &'a BTreeMap<usize, Option<RawSourceRef>>,
    primary: &'a RawSourceRef,
    index: usize,
) -> Option<&'a RawSourceRef> {
    match sources.get(&index) {
        Some(source) => source.as_ref(),
        None => Some(primary),
    }
}

/// The span of the node `location` reaches in `spans`, or the `binder`th binder
/// name token that node declares.
#[implements("FR-096-AC-1")]
fn at(binder: Option<usize>, spans: &ExpressionSpans, location: &Location) -> Option<Span> {
    match binder {
        Some(ordinal) => spans.binder_span_at(location, ordinal),
        None => spans.span_at(location),
    }
}

/// The region `location` names, given each function's and each state
/// clause's form spans by declaration index.
#[implements("FR-096-AC-1", "FR-495-AC-6", "FR-495-AC-9")]
fn resolve<'s, 'd>(
    mut span_at: impl FnMut(&ExpressionSpans, &Location) -> Option<Span>,
    document: Document<'d>,
    spans: impl Fn(usize) -> Option<&'s DeclarationSpans>,
    clause_spans: impl Fn(usize) -> Option<&'s DeclarationSpans>,
    declared: DeclaredSpans<'_>,
    attempt_span: impl Fn(usize, usize) -> Option<Span>,
    location: &Location,
) -> Option<SourceRegionRef<'d>> {
    let DeclaredSpans {
        types,
        sites,
        synthesized,
    } = declared;
    let span = match &location.origin {
        // A function synthesized for dispatch has no form spans: every
        // occurrence in it is located at the declaration it came from.
        Origin::Body { index, .. } => match spans(*index) {
            Some(form) => span_at(&form.body, location)?,
            None => *synthesized.get(index)?,
        },
        Origin::StateClause { index, .. } => span_at(&clause_spans(*index)?.body, location)?,
        Origin::Measure { index, .. } => span_at(spans(*index)?.measure.as_ref()?, location)?,
        // A site with an expression tree walks it; any other declared name
        // names one span, at its root only.
        Origin::TypeDeclaration { name } => match sites.get(name) {
            Some(spans) => span_at(spans, location)?,
            None if location.depth() == 0
                || super::lowering::is_type_invariant_expression_site(name) =>
            {
                *types.get(name)?
            }
            None => return None,
        },
        Origin::ProtocolAttempt { protocol, attempt } if location.depth() == 0 => {
            attempt_span(*protocol, *attempt)?
        }
        // A kept operation clause is read from a domain package, not from
        // this unit, so it names no region of the unit (FR-103).
        Origin::ProtocolAttempt { .. }
        | Origin::ModelOperationClause { .. }
        | Origin::Expression => return None,
    };
    let source = origin_source(&document, &location.origin)?;
    let embedding = (source == document.source)
        .then_some(document.embedding)
        .flatten();
    region_ref(source, embedding, span)
}

/// The unit `origin` was read from: a function's recorded source, the unit
/// that owns a state clause, declared name or source-owner key, or that
/// declares the `verify` plan, `synthesis` or `refinement` a site key names,
/// else the primary unit. `None` for
/// a function recorded with no source.
#[implements("FR-096-AC-1")]
fn origin_source<'d>(document: &Document<'d>, origin: &Origin) -> Option<&'d RawSourceRef> {
    let owners = document.source_owners;
    Some(match origin {
        Origin::Body { index, .. } | Origin::Measure { index, .. } => {
            function_source(document.function_sources, document.source, *index)?
        }
        Origin::StateClause { index, .. } => {
            state_clause_source(owners, *index).unwrap_or(document.source)
        }
        Origin::TypeDeclaration { name } => owners
            .get(name)
            .or_else(|| {
                nominal_declaration_name(name)
                    .or_else(|| super::verification_plan_site_declaration(name))
                    .or_else(|| super::lowering::synthesis_owner_declaration(name))
                    .or_else(|| super::refinement_origin_declaration(name))
                    .and_then(|declaration| owners.get(declaration))
            })
            .unwrap_or(document.source),
        _ => document.source,
    })
}

#[implements("FR-107-AC-23")]
fn state_clause_source(
    owners: &BTreeMap<String, RawSourceRef>,
    index: usize,
) -> Option<&RawSourceRef> {
    use std::io::Write;
    // A decimal digit never needs more space than one binary digit.
    let mut key = [0; b"state_clause:".len() + usize::BITS as usize];
    let mut output = std::io::Cursor::new(key.as_mut_slice());
    write!(output, "state_clause:{index}").ok()?;
    let length = usize::try_from(output.position()).ok()?;
    owners.get(std::str::from_utf8(&key[..length]).ok()?)
}

/// `span` as a region of `source`. For a body embedded in a document
/// (ADR-013 C-21), `embedding` maps it to the document's region, under the
/// document's own `RawSourceRef`, shifted by the body's offset in the
/// document -- but only when `embedding`'s own body is `source` itself; a
/// map for a different body is ignored, and `span` resolves under `source`
/// as if there were no embedding. A span the map splits into more than one
/// document region (a layout deletion) is FR-096's fourth no-region case:
/// no single document region names it.
pub(super) fn region(
    source: &RawSourceRef,
    embedding: Option<&SourceMap>,
    span: Span,
) -> Option<SourceRegion> {
    region_ref(source, embedding, span).map(SourceRegionRef::to_owned_region)
}

#[implements("FR-107-AC-23", "FR-096-AC-1")]
fn region_ref<'a>(
    source: &'a RawSourceRef,
    embedding: Option<&'a SourceMap>,
    span: Span,
) -> Option<SourceRegionRef<'a>> {
    if let Some(map) = embedding.filter(|map| map.body().reference() == source) {
        return map.map_region_ref(map.body(), span);
    }
    let start = u64::try_from(span.start).ok()?;
    let end = u64::try_from(span.end).ok()?;
    SourceRegionRef::new(source, start, end)
}

/// Each model operation's kept clauses, by kind and position within it.
type ByOperation<T> = BTreeMap<String, BTreeMap<(OperationClauseKind, usize), T>>;

/// Keep `value` as the clause of `operation` at `(kind, position)`, unless an
/// earlier clause is held there.
fn index_clause<T>(
    index: &mut ByOperation<T>,
    operation: &str,
    at: (OperationClauseKind, usize),
    value: T,
) {
    step();
    match index.get_mut(operation) {
        Some(clauses) => {
            clauses.entry(at).or_insert(value);
        }
        None => {
            index.insert(operation.to_owned(), BTreeMap::from([(at, value)]));
        }
    }
}

/// The clause of `operation` at `(kind, position)`.
fn indexed_clause<'i, T>(
    index: &'i ByOperation<T>,
    operation: &str,
    at: (OperationClauseKind, usize),
) -> Option<&'i T> {
    step();
    index.get(operation)?.get(&at)
}

/// The facts of each kept operation clause, with each operation's clauses
/// found without reading every other operation's.
#[derive(Debug)]
pub(crate) struct OperationClauseTable {
    facts: BTreeMap<OperationClauseKey, OperationClauseFacts>,
    by_operation: ByOperation<OperationClauseKey>,
}

impl From<BTreeMap<OperationClauseKey, OperationClauseFacts>> for OperationClauseTable {
    #[implements("NFR-011-AC-1")]
    fn from(facts: BTreeMap<OperationClauseKey, OperationClauseFacts>) -> Self {
        let mut by_operation = BTreeMap::new();
        // Ascending keys, so the first of an operation's clauses at a place
        // is the one kept.
        for key in facts.keys() {
            let (operation, requires, position) = key;
            let kind = if *requires {
                OperationClauseKind::Requires
            } else {
                OperationClauseKind::Ensures
            };
            index_clause(
                &mut by_operation,
                &operation.node,
                (kind, *position),
                key.clone(),
            );
        }
        Self {
            facts,
            by_operation,
        }
    }
}

impl OperationClauseTable {
    #[implements("NFR-011-AC-1")]
    fn clause(
        &self,
        operation: &str,
        kind: OperationClauseKind,
        position: usize,
    ) -> Option<&OperationClauseFacts> {
        let key = indexed_clause(&self.by_operation, operation, (kind, position))?;
        self.facts.get(key)
    }
}

impl Deref for OperationClauseTable {
    type Target = BTreeMap<OperationClauseKey, OperationClauseFacts>;

    fn deref(&self) -> &Self::Target {
        &self.facts
    }
}

#[implements("FR-105-AC-21")]
fn clause_text_span(text: &str, span: Span) -> Option<Span> {
    let start = span.start.checked_sub(fsl_forms::CLAUSE_TEXT_OFFSET)?;
    let end = span.end.checked_sub(fsl_forms::CLAUSE_TEXT_OFFSET)?;
    (start <= end && end <= text.len()).then_some(Span { start, end })
}

#[implements("FR-105-AC-21")]
fn imported_region<'a>(
    clauses: impl Iterator<Item = &'a ParsedOperationClause>,
    location: &Location,
    span_at: impl Fn(&ExpressionSpans, &Location) -> Option<Span>,
) -> Option<SourceRegion> {
    let Origin::ModelOperationClause {
        operation,
        kind,
        position,
    } = &location.origin
    else {
        return None;
    };
    let clause = clauses.into_iter().find(|clause| {
        clause.operation.node == *operation && clause.kind == *kind && clause.position == *position
    })?;
    let span = clause_text_span(
        ParsedOperationClause::source_text(clause),
        span_at(ParsedOperationClause::source_spans(clause)?, location)?,
    )?;
    let source_declaration = ParsedOperationClause::source_declaration(clause);
    let Ok(source) = RawSourceRef::new(&source_declaration.package, &source_declaration.node) else {
        return None;
    };
    region(&source, None, span)
}

impl PackageDeclarations {
    /// The authored region `location` names, in this unit or the selected
    /// model's original clause text, or `None` without genuine parser spans.
    #[implements("FR-096-AC-1", "FR-105-AC-21")]
    pub fn region(&self, location: &Location) -> Option<SourceRegion> {
        if matches!(location.origin, Origin::ModelOperationClause { .. }) {
            return imported_region(
                self.operation_clauses
                    .iter()
                    .map(|declaration| &declaration.clause),
                location,
                |spans, location| at(None, spans, location),
            );
        }
        resolve(
            |spans, location| at(None, spans, location),
            Document {
                source: &self.source,
                embedding: self.embedding.as_deref(),
                source_owners: &self.source_owners,
                function_sources: &self.function_sources,
            },
            |index| self.functions.get(index)?.spans(),
            |index| Some(&self.state_clauses.get(index)?.spans),
            DeclaredSpans {
                types: &self.declared_type_spans,
                sites: &self.declared_site_spans,
                synthesized: &self.synthesized_spans,
            },
            |protocol, attempt| self.attempt_span(protocol, attempt),
            location,
        )
        .map(SourceRegionRef::to_owned_region)
    }

    /// The declared name span of protocol `protocol`'s attempt `attempt`:
    /// the position the attempt's root origin names.
    fn attempt_span(&self, protocol: usize, attempt: usize) -> Option<Span> {
        let declaration = self
            .protocol_attempts
            .get(protocol)?
            .get(attempt)?
            .declaration;
        Some(
            self.protocols
                .get(protocol)?
                .declarations
                .get(declaration)?
                .name
                .span,
        )
    }

    /// FR-096: the region of function `index`'s whole declaration form, or
    /// `None` when it was not read from this unit.
    pub fn declaration_region(&self, index: usize) -> Option<SourceRegion> {
        let span = match self.functions.get(index)?.spans() {
            Some(spans) => spans.declaration,
            None => *self.synthesized_spans.get(&index)?,
        };
        region(&self.source, self.embedding.as_deref(), span)
    }
}

/// FR-096: the spans [`PackageDeclarations::region`] resolves a location
/// over, taken from the declarations before `check` consumes them, so a
/// check refusal's region resolves without keeping the declarations.
#[derive(Clone, Debug)]
pub struct DeclarationRegions {
    source: RawSourceRef,
    source_owners: BTreeMap<String, RawSourceRef>,
    function_sources: BTreeMap<usize, Option<RawSourceRef>>,
    embedding: Option<Arc<SourceMap>>,
    spans: Vec<Option<DeclarationSpans>>,
    /// Each state clause's form spans, by its index in source order.
    clause_spans: Vec<DeclarationSpans>,
    operation_clauses: Vec<ParsedOperationClause>,
    /// Each operation clause's index in `operation_clauses`.
    operation_clause_positions: ByOperation<usize>,
    /// Each `terminal` declaration's predicate spans, by its index in source
    /// order; `None` for `terminal any`.
    terminal_spans: Vec<Option<ExpressionSpans>>,
    type_spans: BTreeMap<String, Span>,
    /// Each declaration site with an expression tree of its own, by its
    /// site name.
    pub(super) site_spans: BTreeMap<String, ExpressionSpans>,
    /// The declaration each function synthesized for dispatch came from.
    synthesized_spans: BTreeMap<usize, Span>,
    /// Each protocol's own attempts' declared name spans,
    /// index-aligned with the package's own `protocols`/`protocol_attempts`.
    /// `pub(super)`: `check::mod`'s own pipeline copies it onto the final
    /// `SourceCheckedGraph`, which needs the same table `Self::region` reads.
    pub(super) attempt_spans: Vec<Vec<Option<Span>>>,
}

impl DeclarationRegions {
    /// `span` as a region of the unit `location` was read from: a kept
    /// operation clause's original text, else the unit that owns `location`'s
    /// origin (QSL-4609), not the primary unit.
    #[implements("FR-105-AC-21", "FR-096-AC-1")]
    fn location_span(&self, location: &Location, span: Span) -> Option<SourceRegion> {
        if matches!(location.origin, Origin::ModelOperationClause { .. }) {
            imported_region(self.operation_clause(location), location, |_, _| Some(span))
        } else {
            let source = origin_source(&self.document(), &location.origin)?;
            self.span_region_in(source, span)
        }
    }

    /// The kept operation clause `location` is in.
    #[implements("NFR-011-AC-1")]
    fn operation_clause(
        &self,
        location: &Location,
    ) -> impl Iterator<Item = &ParsedOperationClause> {
        let at = match &location.origin {
            Origin::ModelOperationClause {
                operation,
                kind,
                position,
            } => indexed_clause(
                &self.operation_clause_positions,
                operation,
                (*kind, *position),
            ),
            _ => None,
        };
        at.and_then(|at| self.operation_clauses.get(*at))
            .into_iter()
    }

    /// The primary unit, its embedding and the units that own declarations.
    fn document(&self) -> Document<'_> {
        Document {
            source: &self.source,
            embedding: self.embedding.as_deref(),
            source_owners: &self.source_owners,
            function_sources: &self.function_sources,
        }
    }

    /// FR-096: the region `location` names, by the same rule as
    /// [`PackageDeclarations::region`] over the declarations taken.
    #[implements("FR-096-AC-1")]
    pub fn region(&self, location: &Location) -> Option<SourceRegion> {
        self.region_in(None, location)
    }

    /// The region of the `ordinal`th binder name token of the expression
    /// node `location` names.
    fn binder_region(&self, location: &Location, ordinal: usize) -> Option<SourceRegion> {
        self.region_in(Some(ordinal), location)
    }

    #[implements("FR-096-AC-1")]
    fn region_in(&self, binder: Option<usize>, location: &Location) -> Option<SourceRegion> {
        self.region_with(location, |spans, location| at(binder, spans, location))
    }

    #[implements("FR-096-AC-1", "FR-495-AC-6", "FR-495-AC-9", "FR-105-AC-21")]
    fn region_with(
        &self,
        location: &Location,
        span_at: impl Fn(&ExpressionSpans, &Location) -> Option<Span>,
    ) -> Option<SourceRegion> {
        if matches!(location.origin, Origin::ModelOperationClause { .. }) {
            return imported_region(self.operation_clause(location), location, span_at);
        }
        resolve(
            span_at,
            self.document(),
            |index| self.spans.get(index)?.as_ref(),
            |index| self.clause_spans.get(index),
            DeclaredSpans {
                types: &self.type_spans,
                sites: &self.site_spans,
                synthesized: &self.synthesized_spans,
            },
            |protocol, attempt| *self.attempt_spans.get(protocol)?.get(attempt)?,
            location,
        )
        .map(SourceRegionRef::to_owned_region)
    }

    /// FR-096: the region of function `index`'s whole declaration form, or
    /// `None` when it was not read from the unit.
    pub fn declaration_region(&self, index: usize) -> Option<SourceRegion> {
        let span = match self.spans.get(index)?.as_ref() {
            Some(spans) => spans.declaration,
            None => *self.synthesized_spans.get(&index)?,
        };
        region(&self.source, self.embedding.as_deref(), span)
    }

    /// The regions of the declarations a check refusal relates, in source
    /// order (FSpec FR-272's `related`): both workloads of a repeated
    /// workload name (FR-185); none for every other refusal.
    #[implements("FR-105-AC-21")]
    pub fn related_regions(&self, refusal: &SemanticCheckRefusal) -> Vec<SourceRegion> {
        let related = match refusal.cause.as_ref() {
            CheckCause::Probabilistic(cause) => cause.related().to_vec(),
            CheckCause::StateGraph(cause) => cause.related(),
            _ => return Vec::new(),
        };
        related
            .iter()
            .filter_map(|span| self.location_span(&refusal.location, *span))
            .collect()
    }

    /// FR-096: the region a check refusal names. A stage limit a family
    /// `check` located carries its own region (a declaration's span, or the
    /// node `Typer`'s depth stop failed at); a `ProtocolAnchor`, `Temporal` or `ProtocolObligation` cause
    /// (FR-113, FR-326, FR-381) carries its own span directly, since a protocol has no
    /// expression tree for a `Location` path to walk. A `/` operand type
    /// mismatch uses its retained operator token, except for carried quantities
    /// whose refusal names the whole expression (FR-497). A verification-plan
    /// refusal is located at the token its cause names (FR-753-AC-2). A span a
    /// cause carries resolves under the unit that owns its `location`'s
    /// origin, not the primary unit (QSL-4609); other refusals use the
    /// expression their `location` names.
    #[implements("FR-495-AC-6", "FR-495-AC-9", "FR-497-AC-2", "FR-753-AC-2")]
    #[implements("FSpec-FR-353-AC-7")]
    #[implements("FR-105-AC-21")]
    pub fn refusal_region(&self, refusal: &SemanticCheckRefusal) -> Option<SourceRegion> {
        let at_span = |span| self.location_span(&refusal.location, span);
        match refusal.cause.as_ref() {
            CheckCause::OperandTypeMismatch {
                operator: fsl_forms::BinaryOperator::Divide,
                left_type,
                right_type,
            } if !matches!(
                left_type.as_ref(),
                filament_exact::ValueType::CarriedQuantity(_)
            ) && !matches!(
                right_type.as_ref(),
                filament_exact::ValueType::CarriedQuantity(_)
            ) =>
            {
                self.region_with(&refusal.location, ExpressionSpans::operator_span_at)
                    .or_else(|| self.region(&refusal.location))
            }
            CheckCause::LayerEquality {
                span: Some(span), ..
            } => at_span(*span),
            CheckCause::ReferenceLiteralTypeMismatch { name, .. } => at_span(name.span),
            CheckCause::ReservedSlotName(cause) if cause.span.is_some() => at_span(cause.span?),
            CheckCause::ReservedSlotName(cause) if cause.binder.is_some() => {
                let (node, ordinal) = cause.binder.as_ref()?;
                self.binder_region(node, *ordinal)
                    .or_else(|| self.region(&refusal.location))
            }
            CheckCause::EmptyReferenceLiteralKey { span } => at_span(*span),
            CheckCause::ResourceExhausted(_)
                if matches!(refusal.location.origin, Origin::ModelOperationClause { .. }) =>
            {
                self.region(&refusal.location)
            }
            CheckCause::ResourceExhausted(limit) if limit.region.is_some() => limit.region.clone(),
            CheckCause::ProtocolAnchor(cause) => at_span(cause.span()),
            CheckCause::Temporal(cause) => at_span(cause.span()),
            CheckCause::Hyper(cause) if cause.span().is_some() => at_span(cause.span()?),
            CheckCause::StateGraph(cause) => at_span(cause.span()?),
            CheckCause::Hybrid(cause) => at_span(cause.span()),
            CheckCause::ProtocolObligation(cause) => at_span(cause.span()),
            CheckCause::Probabilistic(cause) => match cause.span() {
                Some(span) => at_span(span),
                None => self.region(&refusal.location),
            },
            CheckCause::TerminalWithoutObjectType { span, .. }
            | CheckCause::TimedNotChecked { span, .. }
            | CheckCause::SynthesisUnboundedDomain { span, .. }
            | CheckCause::PlanUnsupported { span, .. } => at_span(*span),
            CheckCause::PlanUnknownField { span, .. } => span
                .and_then(at_span)
                .or_else(|| self.region(&refusal.location)),
            CheckCause::PlanUnboundedParameter { .. } => None,
            // A name no declaration answers is located where its location
            // resolves; a `verify` plan's or a `synthesis` site's location
            // names no region, so there it falls back to the name token
            // itself. Any other unresolved location stays unlocated.
            CheckCause::MissingQualifiedName(name) => self
                .region(&refusal.location)
                .or_else(|| self.site_span_region(&refusal.location, name.span)),
            // FR-753: a verification-plan refusal is located at the token
            // its cause names (a repeated step at the repeat).
            CheckCause::DuplicateVerificationStep { second: span, .. }
            | CheckCause::VerificationPlanBoundZero { span }
            | CheckCause::VerificationPlanInapplicableMethod { span, .. } => {
                self.site_span_region(&refusal.location, *span)
            }
            CheckCause::RefinementNotEmitted { span, .. } => at_span(*span),
            CheckCause::Extension(cause) => at_span(cause.span()),
            CheckCause::Abstraction(cause) => match &**cause {
                super::abstraction::AbstractionRefusal::UnresolvedName { span, .. } => {
                    at_span(*span)
                }
                super::abstraction::AbstractionRefusal::InvalidRustSpelling {
                    span: Some(span),
                    ..
                }
                | super::abstraction::AbstractionRefusal::InvalidAdapter {
                    span: Some(span), ..
                } => at_span(*span),
                super::abstraction::AbstractionRefusal::MissingRequiredValueView {
                    span, ..
                } => at_span(*span),
                super::abstraction::AbstractionRefusal::ConflictingValueMember {
                    second_span, ..
                } => at_span(*second_span),
                super::abstraction::AbstractionRefusal::Guarantee(guarantee) => {
                    match guarantee.span() {
                        Some(span) => at_span(span),
                        None => self.region(&refusal.location),
                    }
                }
                super::abstraction::AbstractionRefusal::Induction(induction) => {
                    if matches!(refusal.location.origin, Origin::ModelOperationClause { .. }) {
                        return at_span(induction.span());
                    }
                    let source = match &refusal.location.origin {
                        Origin::TypeDeclaration { name } => {
                            self.source_owners.get(name).unwrap_or(&self.source)
                        }
                        _ => &self.source,
                    };
                    self.span_region_in(source, induction.span())
                }
                super::abstraction::AbstractionRefusal::Composition(composition) => {
                    match composition.span() {
                        Some(span) => at_span(span),
                        None => self.region(&refusal.location),
                    }
                }
                _ => self.region(&refusal.location),
            },
            // A defect of the `refinement_internals` value is located inside
            // that value (FR-147), not in the source.
            CheckCause::Refinement(cause)
                if matches!(
                    cause.cause,
                    super::refinement::RefinementCause::InternalList(_)
                ) =>
            {
                None
            }
            CheckCause::Refinement(cause) => at_span(cause.span),
            CheckCause::Terminal(cause) => {
                let spans = self.terminal_spans.get(cause.declaration)?.as_ref()?;
                let span = spans.span_at(&refusal.location)?;
                at_span(span)
            }
            CheckCause::MissingSegment {
                offset,
                span: Some(span),
                ..
            } => at_span(Span {
                start: span.start.checked_add(*offset)?,
                end: span.end,
            }),
            CheckCause::MissingSegment {
                offset, span: None, ..
            } => {
                let whole = self.region(&refusal.location)?;
                let start = whole.start().checked_add(u64::try_from(*offset).ok()?)?;
                SourceRegion::new(whole.source().clone(), start, whole.end()).ok()
            }
            _ => self.region(&refusal.location),
        }
    }

    /// `span` under `source`, through the native embedding only when
    /// `source` is the primary unit the embedding authenticates.
    fn span_region_in(&self, source: &RawSourceRef, span: Span) -> Option<SourceRegion> {
        let embedding = (source == &self.source)
            .then_some(self.embedding.as_deref())
            .flatten();
        region(source, embedding, span)
    }

    /// A cause's own `span` when `location` is a `verify` plan site or a
    /// `synthesis` site, under the unit that declares that plan or
    /// synthesis (the primary unit when none is recorded). Every other
    /// origin gives `None`: a kept domain-package clause, a body with no
    /// recorded source or a standalone expression was not read from this
    /// package's units, so a span in it names no region of them.
    fn site_span_region(&self, location: &Location, span: Span) -> Option<SourceRegion> {
        let Origin::TypeDeclaration { name } = &location.origin else {
            return None;
        };
        let declared = super::verification_plan_site_declaration(name)
            .or_else(|| super::lowering::synthesis_site_declaration(name))?;
        let source = self.source_owners.get(declared).unwrap_or(&self.source);
        self.span_region_in(source, span)
    }
}

impl PackageDeclarations {
    /// The spans [`Self::region`] reads, and nothing else of the
    /// declarations.
    #[implements("FR-105-AC-21")]
    pub fn regions(&self) -> DeclarationRegions {
        let mut operation_clause_positions = BTreeMap::new();
        for (at, declaration) in self.operation_clauses.iter().enumerate() {
            let clause = &declaration.clause;
            index_clause(
                &mut operation_clause_positions,
                &clause.operation.node,
                (clause.kind, clause.position),
                at,
            );
        }
        DeclarationRegions {
            operation_clause_positions,
            source: self.source.clone(),
            source_owners: self.source_owners.clone(),
            function_sources: self.function_sources.clone(),
            embedding: self.embedding.clone(),
            spans: self
                .functions
                .iter()
                .map(|function| function.spans().cloned())
                .collect(),
            clause_spans: self
                .state_clauses
                .iter()
                .map(|clause| clause.spans.clone())
                .collect(),
            operation_clauses: self
                .operation_clauses
                .iter()
                .map(|declaration| declaration.clause.clone())
                .collect(),
            terminal_spans: self
                .terminals
                .iter()
                .map(|terminal| match &terminal.kind {
                    super::TerminalClauseKind::When { predicate, .. } => {
                        Some(predicate.spans.clone())
                    }
                    super::TerminalClauseKind::Any => None,
                })
                .collect(),
            type_spans: self.declared_type_spans.clone(),
            site_spans: self.declared_site_spans.clone(),
            synthesized_spans: self.synthesized_spans.clone(),
            // SR-770 FND-007: `None` for an attempt whose declaration index
            // names no declaration of its protocol (a hand-built form, never
            // one S2 built), so its region is simply unresolved instead of
            // a panic in library code.
            attempt_spans: (0..self.protocols.len())
                .map(|protocol| {
                    (0..self.protocol_attempts.get(protocol).map_or(0, Vec::len))
                        .map(|attempt| self.attempt_span(protocol, attempt))
                        .collect()
                })
                .collect(),
        }
    }
}

impl SourceCheckedGraph {
    /// Original source authenticated by this primary body's native embedding.
    /// This does not add another declared source unit or infer ownership from
    /// any caller-supplied emitted region.
    #[implements("FR-107-AC-23", "FSpec-FR-322-AC-665")]
    pub fn mapped_original_source(&self) -> Option<&RawSourceRef> {
        self.embedding
            .as_deref()
            .filter(|mapping| mapping.body().reference() == &self.source)
            .map(|mapping| mapping.original().reference())
    }
    /// The original-document region of a span of this primary body, through
    /// the native embedding that authenticates the original source (FR-096-AC-1:
    /// embedded locations resolve under the document, shifted by the offset).
    /// `None` without such an embedding or when the map splits the span.
    #[implements("FR-096-AC-1", "FSpec-FR-322-AC-665")]
    pub fn mapped_body_region(&self, span: Span) -> Option<SourceRegion> {
        self.mapped_original_source()?;
        region(&self.source, self.embedding.as_deref(), span)
    }
    /// Resolve a checked span in its declaring source, applying the native
    /// embedding only when that source is the graph's primary source.
    pub fn owned_region(&self, owner: &RawSourceRef, span: Span) -> Option<SourceRegion> {
        let embedding = (owner == &self.source)
            .then_some(self.embedding.as_deref())
            .flatten();
        region(owner, embedding, span)
    }
    /// FR-375: the full declaration occurrence of a checked refinement.
    /// Its source span is retained by the checker rather than reconstructed
    /// from the refinement's normalized body.
    pub fn refinement_declaration_region(
        &self,
        declaration: &CheckedRefinement,
        facts: &super::source_facts::RefinementFacts,
    ) -> Option<SourceRegion> {
        let owner = self.source_owner(declaration.name()).unwrap_or(&self.source);
        self.owned_region(owner, facts.declaration_span())
    }

    /// The authored induction declaration, preserving native embedding offsets.
    #[implements("FR-1064-AC-10", "FSpec-FR-322-AC-667")]
    pub fn induction_declaration_region(
        &self,
        induction: &super::CheckedInduction,
    ) -> Option<SourceRegion> {
        let key = format!("induction {}", induction.name());
        let owner = self.source_owner(&key).unwrap_or(&self.source);
        self.owned_region(owner, induction.span())
    }

    /// The region of `refinement`'s authored step row `source` (its
    /// position among the authored rows, FSpec FR-375-AC-22).
    pub fn refinement_step_region(
        &self,
        declaration: &CheckedRefinement,
        refinement: &super::source_facts::RefinementFacts,
        source: usize,
    ) -> Option<SourceRegion> {
        let span = refinement.step_sources().get(source)?.span();
        let owner = self.source_owner(declaration.name()).unwrap_or(&self.source);
        self.owned_region(owner, span)
    }

    /// The own declaration span of a function parameter occurrence. Reads
    /// of the same keyed parameter in a body have their expression locations.
    #[implements("FR-107-AC-23", "FR-093-AC-9")]
    pub fn parameter_span(
        &self,
        node: filament_exact::NodeKey,
        origin: &filament_exact::Origin,
    ) -> Option<Span> {
        self.parameter_spans.get(&(node, origin.clone())).copied()
    }

    /// FR-569: the region of `node`'s `declaration` occurrence when `node` is
    /// a source operation's body or effective-precondition function: its
    /// `body` declaration, or the candidate's `operation` member. `None` for
    /// every other occurrence. Positions inside the function keep the region
    /// [`Self::region`] gives them (FR-096).
    #[implements("FR-569-AC-6")]
    #[ix_trace_rs::string_edge]
    pub fn clause_declaration_region(
        &self,
        node: &filament_exact::NodeKey,
        origin: &filament_exact::Origin,
    ) -> Option<SourceRegion> {
        self.clause_declaration_region_ref(node, origin)
            .map(SourceRegionRef::to_owned_region)
    }

    #[ix_trace_rs::string_edge]
    #[implements("FR-107-AC-23", "FR-569-AC-6")]
    fn clause_declaration_region_ref<'a>(
        &'a self,
        node: &filament_exact::NodeKey,
        origin: &filament_exact::Origin,
    ) -> Option<SourceRegionRef<'a>> {
        if origin.role().as_str() != "declaration" {
            return None;
        }
        let Origin::Body { index, .. } = self.checked.occurrences().resolve(node, origin)?.origin
        else {
            return None;
        };
        if self.function_identity_at(index).as_ref() != Some(node) {
            return None;
        }
        let (span, source) = self.clause_declaration_spans.get(&index)?;
        let source = source.as_ref()?;
        let embedding = (source == &self.source)
            .then_some(self.embedding.as_deref())
            .flatten();
        region_ref(source, embedding, *span)
    }

    /// `span` as a region of the source function `index` was read from.
    fn function_region(&self, index: usize, span: Span) -> Option<SourceRegion> {
        self.function_region_ref(index, span)
            .map(SourceRegionRef::to_owned_region)
    }

    #[implements("FR-107-AC-23", "FR-096-AC-1")]
    fn function_region_ref(&self, index: usize, span: Span) -> Option<SourceRegionRef<'_>> {
        let source = function_source(&self.function_sources, &self.source, index)?;
        let embedding = (source == &self.source)
            .then_some(self.embedding.as_deref())
            .flatten();
        region_ref(source, embedding, span)
    }

    /// The original source region of one recorded occurrence, including a
    /// function parameter's own declaration rather than its enclosing body.
    #[implements("FR-093-AC-9", "FR-096-AC-1")]
    pub fn occurrence_region(
        &self,
        node: filament_exact::NodeKey,
        origin: &filament_exact::Origin,
    ) -> Option<SourceRegion> {
        self.occurrence_region_ref(&node, origin)
            .map(SourceRegionRef::to_owned_region)
    }

    /// Resolve one exact occurrence while borrowing source labels. Span lookup
    /// uses the ordinary reach cache; bounded callers use
    /// [`Self::occurrence_region_ref_with`] instead.
    #[implements("FR-093-AC-9", "FR-096-AC-1")]
    pub fn occurrence_region_ref(
        &self,
        node: &filament_exact::NodeKey,
        origin: &filament_exact::Origin,
    ) -> Option<SourceRegionRef<'_>> {
        self.occurrence_region_ref_with(node, origin, &mut |spans, location| {
            at(None, spans, location)
        })
    }

    /// Resolve the same occurrence with the caller's span lookup, allowing an
    /// admitted path without reach-cache entries. Document ownership and
    /// embedding still use this resolver.
    #[implements("FR-107-AC-23", "FR-109-AC-17")]
    pub fn occurrence_region_ref_with(
        &self,
        node: &filament_exact::NodeKey,
        origin: &filament_exact::Origin,
        span_at: &mut impl FnMut(&ExpressionSpans, &Location) -> Option<Span>,
    ) -> Option<SourceRegionRef<'_>> {
        if let Some(span) = self.parameter_span(node.clone(), origin) {
            // The occurrence is recorded at its function's body, and that
            // function's source unit is the one that declares the parameter.
            // The node cannot say which: functions share parameter nodes.
            let source = match &self.checked.occurrences().resolve(node, origin)?.origin {
                Origin::Body { index, .. } => {
                    function_source(&self.function_sources, &self.source, *index)?
                }
                _ => &self.source,
            };
            let embedding = (source == &self.source)
                .then_some(self.embedding.as_deref())
                .flatten();
            return region_ref(source, embedding, span);
        }
        if let Some(region) = self.clause_declaration_region_ref(node, origin) {
            return Some(region);
        }
        self.region_ref_with(self.checked.occurrences().resolve(node, origin)?, span_at)
    }

    /// The authored region that `location` names, by the same rule as
    /// [`PackageDeclarations::region`], so a consumer holding
    /// only the checked package resolves an `Evaluation.location`.
    #[implements("FR-096-AC-1", "FR-105-AC-21")]
    pub fn region(&self, location: &Location) -> Option<SourceRegion> {
        self.region_ref(location)
            .map(SourceRegionRef::to_owned_region)
    }

    #[implements("FR-096-AC-1", "FR-105-AC-21")]
    pub(super) fn region_ref(&self, location: &Location) -> Option<SourceRegionRef<'_>> {
        self.region_ref_with(location, |spans, location| at(None, spans, location))
    }

    #[implements("FR-107-AC-23", "FR-096-AC-1", "FR-105-AC-21")]
    fn region_ref_with(
        &self,
        location: &Location,
        mut span_at: impl FnMut(&ExpressionSpans, &Location) -> Option<Span>,
    ) -> Option<SourceRegionRef<'_>> {
        if let Origin::ModelOperationClause {
            operation,
            kind,
            position,
        } = &location.origin
        {
            let facts = self
                .operation_clause_facts
                .clause(operation, *kind, *position)?;
            let span = span_at(facts.spans.as_ref()?, location)?;
            let span = clause_text_span(&facts.text, span)?;
            let (Ok(start), Ok(end)) = (u64::try_from(span.start), u64::try_from(span.end)) else {
                return None;
            };
            return SourceRegionRef::new(facts.source.as_ref()?, start, end);
        }
        resolve(
            span_at,
            Document {
                source: &self.source,
                embedding: self.embedding.as_deref(),
                source_owners: &self.source_owners,
                function_sources: &self.function_sources,
            },
            |index| self.form_spans.get(index)?.as_ref(),
            |index| {
                let clause = self.checked.state_clauses().get(index)?;
                self.state_clause_facts_of(clause).map(|facts| &facts.spans)
            },
            DeclaredSpans {
                types: &self.type_spans,
                sites: &self.site_spans,
                synthesized: &self.synthesized_spans,
            },
            |protocol, attempt| *self.attempt_spans.get(protocol)?.get(attempt)?,
            location,
        )
    }

    /// Authored composition member regions in canonical body-array order,
    /// under the declaration's actual source and embedding (FSpec FR-491).
    /// Returns `None` for an unknown composition or an unmappable member.
    pub fn composition_member_regions(
        &self,
        node: &filament_exact::NodeKey,
    ) -> Option<Vec<SourceRegion>> {
        let composition = self
            .compositions()
            .iter()
            .find(|composition| composition.node() == node)?;
        let owner = super::composition::declaration_origin(composition.name());
        let source = self.source_owners.get(&owner).unwrap_or(&self.source);
        composition
            .canonical_member_spans()
            .into_iter()
            .map(|span| region(source, self.embedding.as_deref(), span))
            .collect()
    }

    /// FR-096: the region of function `index`'s whole declaration form, or
    /// `None` when it was not read from this unit.
    pub fn declaration_region(&self, index: usize) -> Option<SourceRegion> {
        let span = match self.form_spans.get(index)?.as_ref() {
            Some(spans) => spans.declaration,
            None => *self.synthesized_spans.get(&index)?,
        };
        self.function_region(index, span)
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use filament_semantic_value::checking::CheckMode;
    use fsl_forms::{
        BinaryOperator, BuiltinType, DeclarationSpans, DeclaredClauseKind, ExprNode, ExprRef,
        Expression, ExpressionSpans, FunctionDeclaration, TypeForm,
    };
    use fsl_foundation::diagnostic::Code;
    use fsl_foundation::source::provenance::SourceRegion;
    use fsl_foundation::source_map::{Layout, Segment, SourceMap};
    use fsl_foundation::{Source, SourceIdentity, Span};
    use ix_trace_rs::trace;

    use super::super::family::fixtures::{admitted_source, empty_scope, measure_resolved};
    use super::super::refusal::CheckingLimitKind;
    use super::super::{CheckCause, PackageDeclarations};
    use super::{index_clause, indexed_clause, Arc, BTreeMap};
    use filament_semantic_value::checking::CheckingLimits;
    use filament_semantic_value::location::{
        ExpressionLocation as Location, ExpressionOwner as Origin, OperationClauseKind,
    };

    /// A clause is found by its operation and place in one read, however
    /// many other operations have clauses, and the first one kept stays.
    #[trace("NFR-011-AC-1")]
    #[test]
    fn a_clause_is_found_without_reading_other_operations() {
        let at = (OperationClauseKind::Requires, 0);
        for operations in [8, 16] {
            let mut index = BTreeMap::new();
            for operation in 0..operations {
                index_clause(&mut index, &format!("op{operation}"), at, operation);
            }
            index_clause(&mut index, "op3", at, operations);
            let steps = crate::check::lookup::steps::taken_by(|| {
                assert_eq!(indexed_clause(&index, "op3", at), Some(&3));
            });
            assert_eq!(steps, 1);
        }
    }

    /// A parameter of a function written in another source unit resolves to
    /// that unit and its own bytes there, not to the first unit.
    #[trace("FR-096-AC-1", "FR-093-AC-9")]
    #[test]
    fn a_parameter_resolves_to_the_unit_that_declares_its_function() {
        let header = "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n";
        let texts = [
            (
                "a-unit",
                format!("{header}function f using v(a: Integer): Integer pure {{ a }}\n"),
            ),
            (
                "b-unit",
                format!("{header}function g using v(b: Boolean): Boolean pure {{ b }}\n"),
            ),
        ];
        let units: Vec<_> = texts
            .iter()
            .map(|(identity, text)| {
                let parsed = fsl_cst::parse(
                    &fsl_cst::ParserContext::new(),
                    SourceIdentity::new("a", *identity),
                    "unit.native",
                    text.as_bytes(),
                    fsl_cst::SyntaxLimits::default(),
                )
                .expect("the source parses");
                assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
                (
                    parsed.source().reference().clone(),
                    fsl_forms::build_unit(&parsed).expect("the source forms build"),
                )
            })
            .collect();
        let sources: Vec<_> = units.iter().map(|(source, _)| source.clone()).collect();
        let checked = PackageDeclarations::assemble_units(
            "units".to_owned(),
            units,
            crate::model::intake::SelectedModels::default(),
            Vec::new(),
            crate::check::AssemblyLimits::default(),
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
        .expect("the units assemble")
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &crate::check::test_support::ZeroRewardEvaluator,
        )
        .expect("the units check");

        let mut declared: Vec<(usize, &str)> = checked
            .parameter_spans
            .keys()
            .map(|(node, origin)| {
                let region = checked
                    .occurrence_region(node.clone(), origin)
                    .expect("a parameter occurrence has a region");
                let unit = sources
                    .iter()
                    .position(|source| source == region.source())
                    .expect("the region names one of the units");
                let start = usize::try_from(region.start()).expect("in the text");
                let end = usize::try_from(region.end()).expect("in the text");
                (unit, &texts[unit].1[start..end])
            })
            .collect();
        declared.sort_unstable();
        assert_eq!(declared, [(0, "a: Integer"), (1, "b: Boolean")]);
    }

    const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile \"ix:value\" as v;\n\
        function f using v(a: Boolean, b: Int[0, 10], c: Int[0, 10], d: Int[0, 10], \
        n: Int[0, 10]): Int[0, 20] pure decreases(n) { if a then b else c + d }\n";

    /// The span of the only occurrence of `text` in [`UNIT`] at or after
    /// `from`.
    fn find(text: &str, from: usize) -> Span {
        let start = from
            + UNIT[from..]
                .find(text)
                .expect("fixture text is in the unit");
        Span {
            start,
            end: start + text.len(),
        }
    }

    fn int_form() -> TypeForm {
        TypeForm::builtin(BuiltinType::Int, Span { start: 0, end: 0 })
            .with_bounds(vec!["0".into(), "10".into()])
    }

    fn name(text: &str) -> Expression {
        Expression::name(text)
    }

    /// `f`, with the spans of its form read from [`UNIT`]: the body
    /// `if a then b else c + d` and the measure `n`.
    fn function_f() -> FunctionDeclaration {
        let body = Expression::if_then_else(
            name("a"),
            name("b"),
            Expression::binary(BinaryOperator::Add, name("c"), name("d")),
        );
        let parameters = ["b", "c", "d", "n"]
            .into_iter()
            .map(|parameter| (parameter.to_owned(), int_form()))
            .chain([(
                "a".to_owned(),
                TypeForm::builtin(BuiltinType::Boolean, Span { start: 0, end: 0 }),
            )])
            .collect();
        let result = TypeForm::builtin(BuiltinType::Int, Span { start: 0, end: 0 })
            .with_bounds(vec!["0".into(), "20".into()]);

        let whole = find("if a then b else c + d", 0);
        let mut body_spans = ExpressionSpans::new(whole).unwrap();
        let root = body_spans.root();
        body_spans.push_child(root, find("a", whole.start)).unwrap();
        body_spans.push_child(root, find("b", whole.start)).unwrap();
        let add = body_spans
            .push_child(root, find("c + d", whole.start))
            .unwrap();
        body_spans.push_child(add, find("c", whole.start)).unwrap();
        body_spans.push_child(add, find("d", whole.start)).unwrap();
        let measure = find("(n)", 0);
        let spans = DeclarationSpans {
            declaration: Span {
                start: find("function", 0).start,
                end: whole.end + " }".len(),
            },
            body: body_spans,
            measure: Some(
                ExpressionSpans::new(Span {
                    start: measure.start + 1,
                    end: measure.end - 1,
                })
                .unwrap(),
            ),
        };
        FunctionDeclaration::new("f", parameters, result, Some(Expression::name("n")), body)
            .with_spans(spans)
            .expect("the spans have the body's and the measure's shape")
    }

    fn unit() -> PackageDeclarations {
        let source = admitted_source(SourceIdentity::new("a", "u"), UNIT.as_bytes());
        PackageDeclarations {
            functions: vec![function_f()],
            ..PackageDeclarations::new(
                source,
                "fixture",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        }
    }

    fn body(path: &[usize]) -> Location {
        Location::at(
            Origin::Body {
                function: "f".into(),
                index: 0,
            },
            path,
        )
    }

    fn measure(path: &[usize]) -> Location {
        Location::at(
            Origin::Measure {
                function: "f".into(),
                index: 0,
            },
            path,
        )
    }

    /// The node `path` reaches from `root`, one `Expression::children`
    /// step at a time: the node the resolver is meant to have located.
    fn node<'e>(root: &'e Expression, path: &[usize]) -> ExprRef<'e> {
        path.iter().fold(root.root(), |node, &index| {
            node.children()
                .get(index)
                .copied()
                .unwrap_or_else(|| panic!("{path:?} names a node"))
        })
    }

    /// The unit bytes a region names.
    fn text(region: &SourceRegion) -> &'static str {
        let start = usize::try_from(region.start()).unwrap();
        let end = usize::try_from(region.end()).unwrap();
        &UNIT[start..end]
    }

    /// TC-426 step 2: each location follows its path to its own node, so
    /// the region's bytes are that expression's source text, under the
    /// unit's reference, from the declarations, from the regions taken from
    /// them and from the checked package alike.
    #[trace("TC-426", "FR-096-AC-1", "FR-091-AC-10")]
    #[test]
    fn a_check_location_resolves_to_the_source_text_of_its_node() {
        let declarations = unit();
        let reference = declarations.source.clone();
        let regions = declarations.regions();
        let cases = [
            (body(&[]), "if a then b else c + d"),
            (body(&[2]), "c + d"),
            (body(&[2, 1]), "d"),
            (body(&[0]), "a"),
            (measure(&[]), "n"),
        ];
        for (location, expected) in &cases {
            let region = declarations
                .region(location)
                .unwrap_or_else(|| panic!("{location:?} resolves"));
            assert_eq!(text(&region), *expected, "{location:?}");
            assert_eq!(region.source(), &reference);
            assert_eq!(regions.region(location), Some(region), "{location:?}");
        }
        // Every leaf the paths reach through `Expression::children` is a
        // name whose spelling is its region's text, so a span tree whose
        // children are out of the form's order fails here.
        let function = &declarations.functions[0];
        for path in [&[0][..], &[1], &[2, 0], &[2, 1]] {
            let ExprNode::Name(spelling) = node(&function.body, path).node() else {
                panic!("{path:?} reaches a name");
            };
            let region = declarations.region(&body(path)).unwrap();
            assert_eq!(text(&region), spelling.name, "{path:?}");
        }
        let Some(ExprNode::Name(measured)) = function.measure.as_ref().map(Expression::root_node)
        else {
            panic!("the measure is a name");
        };
        assert_eq!(
            text(&declarations.region(&measure(&[])).unwrap()),
            measured.name
        );

        let declaration = declarations.declaration_region(0).unwrap();
        assert!(text(&declaration).starts_with("function f using v("));
        assert!(text(&declaration).ends_with("c + d }"));

        let checked = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::check::test_support::ZeroRewardEvaluator,
            )
            .expect("the unit checks");
        for (location, expected) in &cases {
            let region = checked
                .region(location)
                .unwrap_or_else(|| panic!("{location:?} resolves in the checked package"));
            assert_eq!(text(&region), *expected, "{location:?}");
            assert_eq!(region.source(), &reference);
        }
        assert_eq!(checked.declaration_region(0), Some(declaration));
    }

    /// Slash refusals select the retained operator token while ordinary
    /// expression locations retain the whole expression and its source owner.
    #[trace("FR-495-AC-6", "FR-495-AC-9", "FR-096-AC-1")]
    #[test]
    fn slash_refusal_operator_regions_keep_source_ownership_and_embedding() {
        for declaration in [
            "profile v = \"filament.value.complete/v1\";\n\
             function f using v(): Boolean pure { 7 / 3 = 7 / 3 }",
            "profile v = \"filament.state.core/v1\";\n\
             object O { operation f(): Boolean; }\n\
             invariant I using v on O at current { 7 / 3 = 7 / 3 }",
        ] {
            for separate_owner in [false, true] {
                let source =
                    format!("language \"ix:native\" edition \"1-draft\";\n{declaration}\n");
                let parsed = fsl_cst::parse(
                    &fsl_cst::ParserContext::new(),
                    SourceIdentity::new("a", "slash"),
                    "slash.fsl",
                    source.as_bytes(),
                    fsl_cst::SyntaxLimits::default(),
                )
                .expect("the slash source parses");
                assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
                let mut declarations = PackageDeclarations::assemble(
                    parsed.source().reference().clone(),
                    "slash-regions".to_owned(),
                    fsl_forms::build_unit(&parsed).expect("the source forms build"),
                    Vec::new(),
                    Vec::new(),
                    crate::check::test_exact::bounds(),
                    crate::check::test_exact::storage(),
                )
                .expect("the declarations assemble");
                let prefix = "# Notes\n\n```fsl\n";
                let document_text = format!("{prefix}{source}```\n");
                let document = Source::read(
                    SourceIdentity::new("a", "slash-document"),
                    "slash.md",
                    document_text.as_bytes(),
                    document_text.len(),
                )
                .unwrap();
                let document_reference = document.reference().clone();
                declarations.embedding = Some(Arc::new(
                    SourceMap::verify(
                        document,
                        parsed.source().clone(),
                        Span {
                            start: prefix.len(),
                            end: prefix.len() + source.len(),
                        },
                        vec![Segment {
                            body: Span {
                                start: 0,
                                end: source.len(),
                            },
                            original: Span {
                                start: prefix.len(),
                                end: prefix.len() + source.len(),
                            },
                        }],
                        Layout::default(),
                        1,
                    )
                    .expect("the exact embedding verifies"),
                ));
                let expected_source = if separate_owner {
                    let owner = Source::read(
                        SourceIdentity::new("a", "other-slash"),
                        "other-slash.fsl",
                        source.as_bytes(),
                        source.len(),
                    )
                    .unwrap();
                    declarations.function_sources = (0..declarations.functions.len())
                        .map(|index| (index, Some(owner.reference().clone())))
                        .collect();
                    declarations
                        .source_owners
                        .insert("state_clause:0".to_owned(), owner.reference().clone());
                    owner.reference().clone()
                } else {
                    document_reference
                };
                let regions = declarations.regions();
                let refusals = declarations
                    .check(
                        CheckMode::Kernel,
                        CheckingLimits::default(),
                        &crate::check::test_support::ZeroRewardEvaluator,
                    )
                    .expect_err("integer slash without a rational context refuses");
                let [refusal] = refusals.as_slice() else {
                    panic!("one slash refusal: {refusals:?}");
                };
                assert!(matches!(
                    refusal.cause.as_ref(),
                    CheckCause::OperandTypeMismatch {
                        operator: BinaryOperator::Divide,
                        ..
                    }
                ));
                let shift = if separate_owner { 0 } else { prefix.len() };
                let expression_start = shift + source.find("7 / 3").unwrap();
                let operator_start = expression_start + 2;
                let operator = regions.refusal_region(refusal).expect("the slash region");
                assert_eq!(operator.source(), &expected_source);
                assert_eq!(operator.start(), u64::try_from(operator_start).unwrap());
                assert_eq!(operator.end(), u64::try_from(operator_start + 1).unwrap());
                let expression = regions
                    .region(&refusal.location)
                    .expect("the expression region");
                assert_eq!(expression.source(), &expected_source);
                assert_eq!(expression.start(), u64::try_from(expression_start).unwrap());
                assert_eq!(
                    expression.end(),
                    u64::try_from(expression_start + 5).unwrap()
                );
            }
        }
    }

    /// TC-426 step 4 and FR-096's two no-region cases: a standalone
    /// expression, and a function not read from the unit (an FR-151
    /// synthesized one carries no form spans). A path naming no node, and
    /// an index naming no function, have none either.
    #[trace("TC-426", "FR-096-AC-1")]
    #[test]
    fn a_position_not_read_from_the_unit_has_no_region() {
        let mut declarations = unit();
        declarations.functions.push(FunctionDeclaration::clause(
            "synthesized",
            Vec::new(),
            TypeForm::builtin(BuiltinType::Boolean, Span { start: 0, end: 0 }),
            None,
            Expression::boolean(true),
            DeclaredClauseKind::Precondition,
        ));
        let synthesized = Location::root(Origin::Body {
            function: "synthesized".into(),
            index: 1,
        });
        let standalone = Location::root(Origin::Expression);
        let unresolved = [
            synthesized,
            standalone,
            body(&[3]),
            body(&[2, 1, 0]),
            measure(&[0]),
            Location::root(Origin::Body {
                function: "f".into(),
                index: 9,
            }),
        ];
        let regions = declarations.regions();
        for location in &unresolved {
            assert_eq!(declarations.region(location), None, "{location:?}");
            assert_eq!(regions.region(location), None, "{location:?}");
        }
        assert_eq!(declarations.declaration_region(1), None);

        let checked = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::check::test_support::ZeroRewardEvaluator,
            )
            .expect("the unit checks");
        for location in &unresolved {
            assert_eq!(checked.region(location), None, "{location:?}");
        }
        assert_eq!(checked.declaration_region(1), None);
    }

    /// An explicit unavailable origin cannot take the legacy missing-index
    /// fallback, before or after checking or retaining declaration regions.
    #[trace("FR-096-AC-1")]
    #[test]
    fn recorded_absent_function_source_does_not_take_the_legacy_fallback() {
        let mut declarations = unit();
        assert!(
            declarations.region(&body(&[])).is_some(),
            "the original legacy source is real"
        );
        declarations.function_sources.insert(0, None);
        assert_eq!(declarations.region(&body(&[])), None);
        assert_eq!(declarations.regions().region(&body(&[])), None);
        let checked = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::check::test_support::ZeroRewardEvaluator,
            )
            .unwrap();
        assert_eq!(checked.region(&body(&[])), None);
        assert_eq!(checked.declaration_region(0), None);
    }

    /// The `u.fsl` `Source` [`function_f`]'s unit reads as, used as a C-21
    /// embedding body: identity `"a"`/`"u"`/`"git"`/`"1"`, matching
    /// [`unit`]'s own `RawSourceRef` exactly.
    fn embedding_body() -> Source {
        Source::read(
            SourceIdentity::new("a", "u"),
            "u.fsl",
            UNIT.as_bytes(),
            UNIT.len() + 1,
        )
        .unwrap()
    }

    /// A one-segment C-21 map of the whole of [`UNIT`] at byte offset `k`
    /// of `document_text`, over `body`.
    fn embedding_map(document_text: &str, k: usize, body: Source) -> SourceMap {
        let original = Source::read(
            SourceIdentity::new("a", "doc"),
            "doc.md",
            document_text.as_bytes(),
            document_text.len() + 1,
        )
        .unwrap();
        SourceMap::verify(
            original,
            body,
            Span {
                start: k,
                end: k + UNIT.len(),
            },
            vec![Segment {
                body: Span {
                    start: 0,
                    end: UNIT.len(),
                },
                original: Span {
                    start: k,
                    end: k + UNIT.len(),
                },
            }],
            Layout::default(),
            1,
        )
        .expect("the body is the document's bytes at k")
    }

    /// TC-426 step 3 (ADR-013 C-21): a body embedded at byte offset `k` of
    /// a document with reference `d`, with no layout deletions, resolves
    /// the four locations under `d` to the same spans shifted by `k`, from
    /// the declarations, from the regions taken from them and from the
    /// checked package alike. Dropping the shift (or the document's
    /// reference) makes the byte-for-byte text comparison fail.
    #[trace("TC-426", "FR-096-AC-1")]
    #[test]
    fn an_embedded_body_resolves_its_locations_under_the_document_shifted() {
        let prefix = "# Notes\n\n```fsl\n";
        let document_text = format!("{prefix}{UNIT}```\n");
        let k = prefix.len();
        let map = embedding_map(&document_text, k, embedding_body());
        let document = map.original().reference().clone();
        let embedding = Arc::new(map);
        let mut declarations = unit();
        declarations.embedding = Some(Arc::clone(&embedding));
        let mut for_check = unit();
        for_check.embedding = Some(embedding);
        let standalone = unit();
        let regions = declarations.regions();
        let checked = for_check
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &crate::check::test_support::ZeroRewardEvaluator,
            )
            .expect("the unit checks");
        let cases = [
            (body(&[]), "if a then b else c + d"),
            (body(&[2]), "c + d"),
            (body(&[2, 1]), "d"),
            (measure(&[]), "n"),
        ];
        let k64 = u64::try_from(k).expect("the fixture prefix fits u64");
        for (location, expected) in &cases {
            let plain = standalone.region(location).unwrap();
            let embedded = declarations.region(location).unwrap();
            assert_eq!(embedded.source(), &document, "{location:?}");
            assert_eq!(embedded.start(), plain.start() + k64, "{location:?}");
            assert_eq!(embedded.end(), plain.end() + k64, "{location:?}");
            let bytes = &document_text[usize::try_from(embedded.start()).unwrap()
                ..usize::try_from(embedded.end()).unwrap()];
            assert_eq!(bytes, *expected, "{location:?}");
            assert_eq!(regions.region(location), Some(embedded.clone()));
            assert_eq!(checked.region(location), Some(embedded));
        }
        let form = declarations.declaration_region(0).unwrap();
        assert_eq!(form.source(), &document);
        assert_eq!(
            usize::try_from(form.start()).unwrap(),
            k + UNIT.find("function").unwrap()
        );
        // The declaration span resolves the same way from the pre-check
        // regions and the checked package, not just from the declarations:
        // a resolver that only threads the embedding through one of the
        // three `declaration_region`s would still pass the four-location
        // cases above.
        assert_eq!(regions.declaration_region(0), Some(form.clone()));
        assert_eq!(checked.declaration_region(0), Some(form));
        // A location the unit does not read still resolves to none.
        assert_eq!(declarations.region(&body(&[3])), None);
    }

    /// SR-742 FND-001: a `SourceMap` embedding whose own body is a
    /// *different* source than the declarations' unit is ignored, not
    /// consulted. `region`'s identity check must compare the declarations'
    /// `source` against the map's own `map.body().reference()`, not hand
    /// the map its own body back (which always passes `map_regions`'s
    /// internal check and proves nothing about which source it belongs to).
    #[trace("FR-096-AC-1")]
    #[test]
    fn an_embedding_for_a_different_body_is_ignored() {
        let prefix = "# Notes\n\n```fsl\n";
        let document_text = format!("{prefix}{UNIT}```\n");
        let other_body = Source::read(
            SourceIdentity::new("a", "other-unit"),
            "other.fsl",
            UNIT.as_bytes(),
            UNIT.len() + 1,
        )
        .unwrap();
        let map = embedding_map(&document_text, prefix.len(), other_body);
        let mut declarations = unit();
        declarations.embedding = Some(Arc::new(map));
        let standalone = unit();
        let regions = declarations.regions();
        for (location, _) in [
            (body(&[]), ()),
            (body(&[2]), ()),
            (body(&[2, 1]), ()),
            (measure(&[]), ()),
        ] {
            let expected = standalone.region(&location);
            assert_eq!(declarations.region(&location), expected, "{location:?}");
            assert_eq!(regions.region(&location), expected, "{location:?}");
        }
        assert_eq!(
            declarations.declaration_region(0),
            standalone.declaration_region(0)
        );
    }

    /// SR-744 FND-001: FR-096's fourth no-region case. A span the C-21 map
    /// splits into more than one document region (discontiguous segments
    /// either side of an indentation strip and a CRLF normalization, as
    /// `fsl-foundation`'s own C-21 fixture uses) names no single region, so
    /// it resolves to `None` rather than the first of the split regions --
    /// unreachable from any production caller today (`fsl-source` builds
    /// only single-segment maps), but reachable directly through the
    /// embedding once one is attached.
    #[trace("FR-096-AC-1")]
    #[test]
    fn a_span_the_embedding_splits_has_no_region() {
        let original_text = "head\r\n  p <= 2\r\n\tq\r\nend";
        let body_text = "p <= 2\nq";
        let start = original_text.find("  p").unwrap();
        let a = original_text.find('p').unwrap();
        let b = original_text.find('q').unwrap();
        let line = body_text.find('\n').unwrap();
        let original = Source::read(
            SourceIdentity::new("a", "doc"),
            "doc.md",
            original_text.as_bytes(),
            original_text.len() + 1,
        )
        .unwrap();
        let body = Source::read(
            SourceIdentity::new("a", "u"),
            "u.fsl",
            body_text.as_bytes(),
            body_text.len() + 1,
        )
        .unwrap();
        let segment = |body_start: usize, original_start: usize, length: usize| Segment {
            body: Span {
                start: body_start,
                end: body_start + length,
            },
            original: Span {
                start: original_start,
                end: original_start + length,
            },
        };
        let map = SourceMap::verify(
            original,
            body,
            Span {
                start,
                end: original_text.find("end").unwrap(),
            },
            vec![
                segment(0, a, line),
                segment(line, a + line + 1, 1),
                segment(line + 1, b, 1),
            ],
            Layout {
                strip_indentation: true,
                normalize_crlf: true,
                drop_final_newline: true,
            },
            3,
        )
        .expect("the C-21 discontiguous fixture verifies");
        let whole = Span {
            start: 0,
            end: body_text.len(),
        };
        assert_eq!(
            map.map_regions(map.body(), whole)
                .map(|regions| regions.len()),
            Some(3),
            "the query span must actually split into more than one region"
        );
        let source = map.body().reference().clone();
        assert_eq!(super::region(&source, Some(&map), whole), None);
        // The single-segment sub-span still resolves to its own document
        // region: only the multi-region span is refused.
        assert!(super::region(
            &source,
            Some(&map),
            Span {
                start: 0,
                end: line
            }
        )
        .is_some());
    }

    /// FR-096 (SR-745 FND-003): each of node count and input bytes is a `SemanticCheckRefusal` with code `stage_limit_exceeded`, carrying
    /// its kind, bound and counter, located at a specific source text. Input
    /// bytes is the family's per-declaration stage-entry check
    /// (`check_input_bytes`), fired before `Typer` starts, and located at the
    /// whole declaration's span. The node count is `Typer`'s package-wide
    /// charge and is located at the node whose entry failed it. The work
    /// count is deleted with its limit, so its two cases (the family's charge
    /// and lowering's, `a_lowering_stop_is_located_by_its_location`) are gone.
    #[trace("TC-427", "FR-096-AC-4", "FR-096-AC-5", "FR-096-AC-11")]
    #[test]
    fn a_checking_limit_stop_is_located_at_its_node() {
        let metrics = measure_resolved(&empty_scope(), &unit().functions[0]);
        let declaration_text = &UNIT[UNIT.find("function").unwrap()..UNIT.rfind(" }").unwrap() + 2];
        for (limits, kind, code, bound, actual, expected_text) in [
            (
                CheckingLimits::default().with_input_bytes(metrics.input_bytes - 1),
                CheckingLimitKind::InputBytes,
                "input-bytes-exceeded",
                metrics.input_bytes - 1,
                u128::from(metrics.input_bytes),
                declaration_text,
            ),
            (
                CheckingLimits::new(2),
                CheckingLimitKind::Nodes,
                "node-count-exceeded",
                2,
                3,
                "b",
            ),
        ] {
            let unit = unit();
            let regions = unit.regions();
            let refusals = unit
                .check(
                    CheckMode::Linked,
                    limits,
                    &crate::check::test_support::ZeroRewardEvaluator,
                )
                .expect_err("the limit stops checking");
            let [refusal] = refusals.as_slice() else {
                panic!("one refusal, got {refusals:?}");
            };
            let CheckCause::ResourceExhausted(limit) = refusal.cause.as_ref() else {
                panic!("a stage limit, got {refusal:?}");
            };
            assert_eq!(limit.kind, kind);
            assert_eq!(limit.limit, bound);
            assert_eq!(limit.actual, actual);
            assert_eq!(refusal.cause.code(), Code::StageLimitExceeded, "{kind:?}");
            assert_eq!(refusal.cause.cause(), Some(code), "{kind:?}");
            let region = regions
                .refusal_region(refusal)
                .expect("the position was read from the unit");
            assert_eq!(text(&region), expected_text, "{kind:?}");
        }
    }

    /// FR-096 (SR-746 FND-001): `Typer`'s package-wide node count
    /// (`check.rs`'s `enter`). `g1` and `g2` each hold 3 nodes, individually
    /// under the bound; with the bound one past `g1`'s count, `Typer`'s
    /// package-wide counter, seeded from `g1`'s final total, crosses the
    /// bound two nodes into `g2`'s own body walk, at `not a` (`g2`'s inner
    /// `not`), not at `g1`'s or `g2`'s declaration span.
    #[trace("TC-427", "FR-096-AC-17")]
    #[test]
    fn a_typer_stop_reaches_the_package_wide_node_count() {
        const TWO_FUNCTIONS: &str = "language \"ix:native\" edition \"1-draft\";\n\
            profile \"ix:value\" as v;\n\
            function g1 using v(a: Boolean): Boolean pure { not not a }\n\
            function g2 using v(a: Boolean): Boolean pure { not not a }\n";

        fn find_in(text: &str, from: usize) -> Span {
            let start = from
                + TWO_FUNCTIONS[from..]
                    .find(text)
                    .expect("fixture text is in the unit");
            Span {
                start,
                end: start + text.len(),
            }
        }

        /// `not not a`: `Not(Not(Name("a")))`, 3 nodes, at `name`'s own
        /// occurrence of the shared body text starting at or after `from`.
        fn not_not_a(name: &str, from: usize) -> FunctionDeclaration {
            let whole = find_in("not not a", from);
            let mut body_spans = ExpressionSpans::new(whole).unwrap();
            let root = body_spans.root();
            let inner = body_spans
                .push_child(root, find_in("not a", whole.start))
                .unwrap();
            body_spans
                .push_child(inner, find_in("a", whole.start + "not ".len()))
                .unwrap();
            let declaration_start = find_in(&format!("function {name}"), 0).start;
            let spans = DeclarationSpans {
                declaration: Span {
                    start: declaration_start,
                    end: whole.end + " }".len(),
                },
                body: body_spans,
                measure: None,
            };
            let boolean = || TypeForm::builtin(BuiltinType::Boolean, Span { start: 0, end: 0 });
            FunctionDeclaration::new(
                name,
                vec![("a".to_owned(), boolean())],
                boolean(),
                None,
                Expression::logical_not(Expression::logical_not(Expression::name("a".to_owned()))),
            )
            .with_spans(spans)
            .expect("the spans match not not a's shape")
        }

        let g2_from = TWO_FUNCTIONS.find("function g2").unwrap();
        // `not not a` is three nodes in each function.
        let g1_count = 3;

        let source = admitted_source(SourceIdentity::new("a", "u"), TWO_FUNCTIONS.as_bytes());
        let declarations = PackageDeclarations {
            functions: vec![not_not_a("g1", 0), not_not_a("g2", g2_from)],
            ..PackageDeclarations::new(
                source,
                "fixture",
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
        };
        let regions = declarations.regions();
        // One past g1's own count: g1 fully types (3 <= 4); g2 is under 4 in
        // isolation too, but Typer's package-wide counter, seeded at g1's
        // final 3, crosses 4 on g2's second node.
        let refusals = declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::new(g1_count + 1),
                &crate::check::test_support::ZeroRewardEvaluator,
            )
            .expect_err("g2's Typer walk crosses the package-wide node bound");
        let [refusal] = refusals.as_slice() else {
            panic!("one refusal, got {refusals:?}");
        };
        let CheckCause::ResourceExhausted(limit) = refusal.cause.as_ref() else {
            panic!("a stage limit, got {refusal:?}");
        };
        assert_eq!(limit.kind, CheckingLimitKind::Nodes);
        assert_eq!(limit.limit, g1_count + 1);
        assert_eq!(limit.actual, u128::from(g1_count + 2));
        assert_eq!(
            refusal.location,
            Location::root(Origin::Body {
                function: "g2".into(),
                index: 1,
            }),
            "the stage limit is g2's: its locus names the node"
        );
        let region = limit
            .region
            .clone()
            .expect("the stop names its node's region");
        assert_eq!(regions.refusal_region(refusal), Some(region.clone()));
        let start = usize::try_from(region.start()).unwrap();
        let end = usize::try_from(region.end()).unwrap();
        assert_eq!(
            &TWO_FUNCTIONS[start..end],
            "not a",
            "g2's inner not, not either declaration"
        );
    }
}

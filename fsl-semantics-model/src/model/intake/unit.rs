// SPDX-License-Identifier: AGPL-3.0-or-later
//! I1 for one source unit (ADR-011 §2.1 I1, FR-056): the unit's `model`
//! declarations, each admitted under FR-154 against the package input, read
//! into domain package records and normalized into the effective view E3
//! resolves the unit's model type names against.
//!
//! A declaration selects a domain package by its identity alone.

use fsl_foundation::selection::ModelSelection;
use std::collections::{BTreeMap, HashMap};

use filament_contract_model::{
    CheckedNodeId, CheckedNodePathSegment, ExactTypeProjectionBoundedError,
    SelectedExactDeclarationForm, SelectedExactDeclarationRow, SelectedExactFieldRow,
    SelectedExactIdentities, SelectedExactIdentity,
};
use filament_exact::{Bounds, MemberId, MemberOwner, Stop, StorageBudget, UnitId};
use filament_semantic_value::catalog::CatalogCode;
use fsl_foundation::{Code, Span};

use super::{admit_located, read_domain_package, ModelPackageInput};
use crate::model::accounting::{
    ModelNormalizationLimits, NormalizationStage, NormalizationSteps, NormalizationVisitFailure,
    StepVisit,
};
use crate::model::domain_package::{
    DomainPackage, DomainPackageRecord, ParsedOperationClause, ParsedTypeInvariant,
};
use crate::model::normalize::{normalize_on, EffectiveView, NormalizeOutcome, Refusals};
use crate::model::refusal::{MemberPath, MemberRoot};
use crate::model::type_invariant::ClauseRole;
use filament_checked::key::DeclarationKey;
use filament_semantic_value::location::OperationClauseKind;
use fsl_forms::Expression;
use ix_trace_rs::implements;

/// One `model` declaration of a unit, admitted at I1: its alias, the span
/// of its declaration and its domain package's effective view.
#[derive(Clone, Debug)]
pub struct SelectedModel {
    /// The declaration's alias, the `M` of `M::T`.
    pub alias: String,
    /// The span of the `model` declaration.
    pub span: Span,
    /// The admitted domain package's effective view.
    pub view: EffectiveView,
    /// Each kept `requires`/`ensures` clause of the package's operations,
    /// parsed by the compile driver (FR-103). I1 parses none, so admission
    /// leaves this empty.
    pub operation_clauses: Vec<ParsedOperationClause>,
    /// Each `Invariant` or `Guard` clause of the package's types, parsed by the
    /// compile driver (FR-366). I1 parses none, so admission leaves this
    /// empty.
    pub type_invariants: Vec<ParsedTypeInvariant>,
}

/// One model-admission operation: the selected models of a unit and the one
/// meter every selection was normalized on. Only admission constructs it,
/// assembly consumes it and carries the meter into checking, so the
/// conformance stage continues the work normalization counted.
#[derive(Clone, Debug)]
pub struct SelectedModels {
    entries: Vec<SelectedModel>,
    versions: BTreeMap<String, String>,
    meter: NormalizationOwner,
    rows: SelectedExactRows,
    record_clauses: BTreeMap<String, DeclarationKey>,
}

/// Components extracted from the selected-model admission owner.
pub struct SelectedModelsParts {
    /// Selected model entries in their retained order.
    pub entries: Vec<SelectedModel>,
    /// Package identities and their retained version strings.
    pub versions: BTreeMap<String, String>,
    /// The original normalization meter carried out of admission.
    pub meter: NormalizationSteps,
    /// Exact identity rows retained with the selected models.
    pub rows: SelectedExactRows,
    /// The unit clauses a record's fence authored, by name, with that record.
    pub record_clauses: BTreeMap<String, DeclarationKey>,
}

impl Default for SelectedModels {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            versions: BTreeMap::new(),
            meter: NormalizationOwner::new(NormalizationSteps::new(
                ModelNormalizationLimits::default(),
            )),
            rows: SelectedExactRows::default(),
            record_clauses: BTreeMap::new(),
        }
    }
}

/// Catalogs borrow the entire immutable admission owner while charging its
/// retained meter. A mutable owner borrow cannot coexist with that catalog.
/// The lock guards only fixed owner operations, never a caller callback.
#[derive(Debug)]
struct NormalizationOwner(std::sync::Mutex<NormalizationSteps>);

impl NormalizationOwner {
    fn new(meter: NormalizationSteps) -> Self {
        Self(std::sync::Mutex::new(meter))
    }

    fn consumed(&self, kind: crate::model::accounting::NormalizationLimitKind) -> u64 {
        self.0
            .lock()
            .expect("normalization owner operations do not unwind")
            .consumed(kind)
    }

    fn into_meter(self) -> NormalizationSteps {
        self.0
            .into_inner()
            .expect("normalization owner operations do not unwind")
    }
}

impl Clone for NormalizationOwner {
    fn clone(&self) -> Self {
        // Preserve SelectedModels' existing deep-copy counter semantics.
        Self::new(
            self.0
                .lock()
                .expect("normalization owner operations do not unwind")
                .clone(),
        )
    }
}

/// One domain package's normalized view and genuine declaration identities,
/// retained with the meter that produced them, without a source-unit alias.
#[derive(Debug)]
pub struct NormalizedModel {
    /// Retained admitted view and its source/type identity index, exposed only
    /// to the test-support feature for cross-crate retention assertions.
    #[cfg(feature = "test-support")]
    pub data: crate::model::observation::ModelViewData,
    /// Retained admitted view and its source/type identity index.
    #[cfg(not(feature = "test-support"))]
    pub(crate) data: crate::model::observation::ModelViewData,
    provenance: NormalizedModelProvenance,
    pub(crate) clock_places: std::sync::Arc<crate::model::clock_reference::DeclaredClockPlaces>,
    /// Whether views of this model are marked as source-package views.
    pub source: bool,
}

#[derive(Debug)]
pub(crate) struct NormalizedModelProvenance {
    rows: SelectedExactRows,
    meter: NormalizationOwner,
}

impl NormalizedModel {
    pub(crate) fn from_parts(
        data: crate::model::observation::ModelViewData,
        provenance: NormalizedModelProvenance,
        clock_places: std::sync::Arc<crate::model::clock_reference::DeclaredClockPlaces>,
        source: bool,
    ) -> Self {
        Self {
            data,
            provenance,
            clock_places,
            source,
        }
    }

    /// The actual effective view used by snapshot admission.
    pub fn view(&self) -> &EffectiveView {
        &self.data.view
    }

    /// Return the limits retained by this model's normalization meter.
    pub fn normalization_limits(&self) -> ModelNormalizationLimits {
        *self
            .provenance
            .meter
            .0
            .lock()
            .expect("normalization owner operations do not unwind")
            .limits()
    }

    /// Declaration identities produced from this model's normalized records.
    pub fn exact_declaration_rows(&self) -> &[SelectedExactDeclarationRow] {
        &self.provenance.rows.declarations
    }

    /// Field identities produced from this model's normalized records.
    pub fn exact_field_rows(&self) -> &[SelectedExactFieldRow] {
        &self.provenance.rows.fields
    }

    /// Tuple identities produced from this model's normalized records.
    pub fn tuple_declaration_rows(
        &self,
    ) -> &[filament_contract_model::SelectedTupleDeclarationRow] {
        &self.provenance.rows.tuples
    }

    /// Work consumed by the original normalization and identity producer.
    pub fn consumed(&self, kind: crate::model::accounting::NormalizationLimitKind) -> u64 {
        self.provenance.meter.consumed(kind)
    }

    /// Record discrete visits performed by a later model-normalization pass.
    pub fn visit_normalization(
        &self,
        stage: NormalizationStage,
        visits: u64,
    ) -> Result<(), NormalizationVisitFailure> {
        self.provenance
            .meter
            .0
            .lock()
            .expect("normalization owner operations do not unwind")
            .visit(StepVisit::new(stage).steps(visits))
    }
}

impl std::ops::Deref for SelectedModels {
    type Target = [SelectedModel];

    fn deref(&self) -> &Self::Target {
        &self.entries
    }
}

/// Hand-built models whose admission is not under test carry no counted work.
#[cfg(any(test, feature = "test-support"))]
impl From<Vec<SelectedModel>> for SelectedModels {
    fn from(entries: Vec<SelectedModel>) -> Self {
        Self::fixture_entries(entries)
    }
}

impl SelectedModels {
    /// Consume this owner into its entries, versions, meter and identity rows.
    pub fn into_parts(self) -> SelectedModelsParts {
        SelectedModelsParts {
            entries: self.entries,
            versions: self.versions,
            meter: self.meter.into_meter(),
            rows: self.rows,
            record_clauses: self.record_clauses,
        }
    }

    /// The selected model stage's rows, validated against the package IR
    /// admission that retained the same selected declarations.
    pub fn exact_identities(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SelectedExactIdentities, ExactTypeProjectionBoundedError> {
        self.rows.exact_identities(package, bounds, storage)
    }

    /// The declaration identity rows minted while the selected domain
    /// documents were admitted and normalized.
    pub fn exact_declaration_rows(&self) -> &[SelectedExactDeclarationRow] {
        self.rows.declarations()
    }

    /// The field identity rows minted while the selected domain documents
    /// were admitted and normalized.
    pub fn exact_field_rows(&self) -> &[SelectedExactFieldRow] {
        self.rows.fields()
    }

    /// The selected tuple declaration identities minted during model intake.
    pub fn tuple_declaration_rows(
        &self,
    ) -> &[filament_contract_model::SelectedTupleDeclarationRow] {
        self.rows.tuples()
    }

    /// Each selected model parsed by `parse` (see
    /// [`SelectedModel::with_parsed_operation_clauses`]); the meter is kept.
    #[implements("FR-103-AC-7", "FR-103-AC-8", "FR-105-AC-21")]
    pub fn with_parsed_operation_clauses<E>(
        self,
        mut parse: impl FnMut(&str) -> Result<fsl_forms::StateClauseForm, E>,
    ) -> Result<Self, OperationClauseFailure<E>> {
        let Self {
            entries,
            versions,
            meter,
            rows,
            record_clauses,
        } = self;
        let entries = entries
            .into_iter()
            .map(|entry| entry.with_parsed_operation_clauses(&mut parse))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            entries,
            versions,
            meter,
            rows,
            record_clauses,
        })
    }

    /// Each selected model parsed by `parse` (see
    /// [`SelectedModel::with_parsed_type_invariants`]); the meter is kept.
    pub fn with_parsed_type_invariants<E>(
        self,
        mut parse: impl FnMut(&str) -> Result<Expression, E>,
    ) -> Result<Self, TypeInvariantFailure<E>> {
        let Self {
            entries,
            versions,
            meter,
            rows,
            record_clauses,
        } = self;
        let entries = entries
            .into_iter()
            .map(|entry| entry.with_parsed_type_invariants(&mut parse))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            entries,
            versions,
            meter,
            rows,
            record_clauses,
        })
    }

    /// Attach just the authored clause identified by a verified inventory fence.
    /// The other clauses remain unparsed so a refusal is local to this fence.
    #[implements("FR-355-AC-6", "FR-355-AC-11")]
    pub fn with_inventory_clause(
        mut self,
        owner: &DeclarationKey,
        clause_id: &str,
        expression: Expression,
    ) -> Option<Self> {
        let entry = self
            .entries
            .iter_mut()
            .find(|entry| entry.view.domain_package().model_selection.identity == owner.package)?;
        let clauses =
            entry
                .view
                .domain_package()
                .records
                .iter()
                .filter_map(|record| match record {
                    DomainPackageRecord::Clause(clause) if &clause.owner == owner => Some(clause),
                    _ => None,
                });
        let (position, clause) = clauses.enumerate().find(|(_, clause)| {
            crate::model::intake::member_identity_name(&owner.node, &clause.key.node)
                == Some(clause_id)
        })?;
        match entry.view.type_clause_roles().role(&clause.key)? {
            ClauseRole::Invariant | ClauseRole::Guard => {
                entry.type_invariants.push(ParsedTypeInvariant {
                    clause: clause.key.clone(),
                    owner: owner.clone(),
                    position,
                    expression,
                });
            }
            ClauseRole::Contract => {
                for record in &entry.view.domain_package().records {
                    let DomainPackageRecord::OperationMember(operation) = record else {
                        continue;
                    };
                    for (kind, entries) in [
                        (OperationClauseKind::Requires, &operation.requires),
                        (OperationClauseKind::Ensures, &operation.ensures),
                    ] {
                        entry.operation_clauses.extend(
                            entries
                                .iter()
                                .filter(|entry| entry.clause == clause.key)
                                .map(|entry| ParsedOperationClause {
                                    clause: entry.clause.clone(),
                                    operation: operation.key.clone(),
                                    kind,
                                    position: entry.position,
                                    artifact: entry.artifact.clone(),
                                    span: entry.span,
                                    expression: expression.clone(),
                                    spans: None,
                                    text: entry.text.clone(),
                                }),
                        );
                    }
                }
            }
            ClauseRole::Unevaluated => return None,
        }
        Some(self)
    }

    /// The work the operation has consumed so far, for one limit kind.
    pub fn consumed(&self, kind: crate::model::accounting::NormalizationLimitKind) -> u64 {
        self.meter.consumed(kind)
    }

    /// The source package version of a selected package identity, when it
    /// was admitted from a package document. Synthetic fixture models have
    /// none. Identity is the lookup key because unit-local aliases can repeat
    /// across a multi-unit admission.
    pub fn version_for_identity(&self, identity: &str) -> Option<&str> {
        self.versions.get(identity).map(String::as_str)
    }

    /// Models whose admission is not under test: no work is counted.
    #[cfg(any(test, feature = "test-support"))]
    pub fn fixture_entries(entries: Vec<SelectedModel>) -> Self {
        Self {
            entries,
            versions: BTreeMap::new(),
            meter: NormalizationOwner::new(NormalizationSteps::new(
                ModelNormalizationLimits::UNLIMITED,
            )),
            rows: SelectedExactRows::default(),
            record_clauses: BTreeMap::new(),
        }
    }

    /// One package admitted through the same normalization producer, on its
    /// own meter under `limits`.
    #[cfg(any(test, feature = "test-support"))]
    pub fn fixture(
        alias: &str,
        span: Span,
        package: DomainPackage,
        limits: ModelNormalizationLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, UnitIntakeRefusal> {
        let mut meter = NormalizationSteps::new(limits).with_cancel(bounds.cancel().clone());
        let refuse = |cause| UnitIntakeRefusal {
            alias: alias.to_owned(),
            identity: String::new(),
            span,
            cause,
        };
        let view = match normalize_on(&package, &mut meter, bounds, storage) {
            NormalizeOutcome::Completed(view) => view,
            NormalizeOutcome::Refused(refusals) => {
                return Err(refuse(UnitIntakeCause::Refused(refusals)))
            }
            NormalizeOutcome::Incomplete(incomplete) => {
                return Err(refuse(UnitIntakeCause::Limit(incomplete)))
            }
            NormalizeOutcome::Stopped(stop) => return Err(refuse(UnitIntakeCause::Stopped(stop))),
        };
        Ok(Self {
            versions: BTreeMap::new(),
            entries: vec![SelectedModel {
                alias: alias.to_owned(),
                span,
                view,
                operation_clauses: Vec::new(),
                type_invariants: Vec::new(),
            }],
            meter: NormalizationOwner::new(meter),
            rows: SelectedExactRows::default(),
            record_clauses: BTreeMap::new(),
        })
    }
}

/// A kept clause the caller's parser refused: which clause, and the parser's
/// own refusal.
#[derive(Clone, Debug)]
pub struct OperationClauseFailure<E> {
    /// The operation whose clause it is.
    pub operation: DeclarationKey,
    /// The `Operation.pre[k]` or `Operation.post[k]` member the clause is at.
    pub member: MemberPath,
    /// The parser's refusal.
    pub cause: E,
}

/// A type invariant the caller's parser refused: which clause, where it is,
/// and the parser's own refusal.
#[derive(Clone, Debug)]
pub struct TypeInvariantFailure<E> {
    /// The refused clause's declaration key.
    pub clause: DeclarationKey,
    /// The `TypeDefinition.clauses[k]` member the clause is at.
    pub member: MemberPath,
    /// The parser's refusal.
    pub cause: E,
}

impl SelectedModel {
    /// FR-366: this model with the text of each type-level clause classified
    /// `Invariant` or `Guard` parsed by `parse`, the caller's FR-146 expression
    /// production. A clause in another language is carried without parsing.
    /// The first clause `parse` refuses stops the walk, located at
    /// `TypeDefinition.clauses[k]`, `k` the clause's position among its
    /// owner's clauses in the package.
    ///
    /// Marked `#[string_edge]`: a clause's `language` is the wire identifier
    /// of its authored language.
    #[ix_trace_rs::string_edge]
    #[implements("FR-366-AC-14", "FSpec-FR-470-AC-10")]
    pub fn with_parsed_type_invariants<E>(
        mut self,
        mut parse: impl FnMut(&str) -> Result<Expression, E>,
    ) -> Result<Self, TypeInvariantFailure<E>> {
        let roles = self.view.type_clause_roles();
        let mut positions: BTreeMap<&DeclarationKey, usize> = BTreeMap::new();
        let mut parsed = Vec::new();
        for record in &self.view.domain_package().records {
            let DomainPackageRecord::Clause(clause) = record else {
                continue;
            };
            let position = {
                let next = positions.entry(&clause.owner).or_default();
                let position = *next;
                *next += 1;
                position
            };
            if !matches!(
                roles.role(&clause.key),
                Some(ClauseRole::Invariant | ClauseRole::Guard)
            ) {
                continue;
            }
            let expression = parse(&clause.text).map_err(|cause| TypeInvariantFailure {
                clause: clause.key.clone(),
                member: MemberPath::new(MemberRoot::TypeDefinition)
                    .name("clauses")
                    .index(position),
                cause,
            })?;
            parsed.push(ParsedTypeInvariant {
                clause: clause.key.clone(),
                owner: clause.owner.clone(),
                position,
                expression,
            });
        }
        self.type_invariants = parsed;
        Ok(self)
    }

    /// FR-103: this model with each kept `filament`-language `requires` and
    /// `ensures` clause of its operations parsed by `parse`, the caller's
    /// FR-146 expression production. Intake keeps the text and parses none
    /// of it, so the semantics layer takes no dependency on S1: the compile
    /// driver passes its parser here. A clause in another language is kept
    /// verbatim and not parsed. The first clause `parse` refuses stops the
    /// walk.
    ///
    /// Marked `#[string_edge]`: a clause's `language` is the wire identifier
    /// of its authored language, compared here to pick the `filament` clauses.
    #[ix_trace_rs::string_edge]
    #[implements("FR-103-AC-7", "FR-103-AC-8", "FR-103-AC-13", "FR-105-AC-21")]
    pub fn with_parsed_operation_clauses<E>(
        mut self,
        mut parse: impl FnMut(&str) -> Result<fsl_forms::StateClauseForm, E>,
    ) -> Result<Self, OperationClauseFailure<E>> {
        let mut parsed = Vec::new();
        for record in &self.view.domain_package().records {
            let DomainPackageRecord::OperationMember(operation) = record else {
                continue;
            };
            for (kind, member, clauses) in [
                (OperationClauseKind::Requires, "pre", &operation.requires),
                (OperationClauseKind::Ensures, "post", &operation.ensures),
            ] {
                for clause in clauses.iter().filter(|clause| clause.is_filament()) {
                    let form = parse(&clause.text).map_err(|cause| OperationClauseFailure {
                        operation: operation.key.clone(),
                        member: MemberPath::new(MemberRoot::Operation)
                            .name(member)
                            .index(clause.position),
                        cause,
                    })?;
                    parsed.push(ParsedOperationClause {
                        clause: clause.clause.clone(),
                        operation: operation.key.clone(),
                        kind,
                        position: clause.position,
                        artifact: clause.artifact.clone(),
                        span: clause.span,
                        expression: form.body,
                        spans: Some(form.spans.body),
                        text: clause.text.clone(),
                    });
                }
            }
        }
        self.operation_clauses = parsed;
        Ok(self)
    }
}

/// Why I1 admitted no domain package for one `model` declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum UnitIntakeCause {
    /// FR-154 admission, the record reader or normalization refused, with
    /// every refusal the refusing step reports.
    Refused(Refusals),
    /// Normalization reached a `ModelNormalizationLimitsV1` ceiling.
    Limit(fsl_foundation::stop_record::StopRecord),
    /// The caller's bounds or storage owner stopped intake: cancellation,
    /// a value limit or the storage bound. Never a property of the package.
    Stopped(Stop),
    /// The record reader refused with no refusal: a broken invariant of
    /// intake, never a property of the package.
    Invariant,
}

impl UnitIntakeCause {
    /// This cause's catalog code and cause, from one source: the first model
    /// refusal's own catalog code (ADR-013 R-09), or the reached named stage
    /// limit. `None` for a cause with no catalog cause.
    pub fn catalog_code(&self) -> Option<CatalogCode> {
        match self {
            Self::Refused(refusals) => Some(refusals[0].catalog_code()),
            Self::Limit(record) => Some(fsl_foundation::stop_record::stage_limit_code(record)),
            Self::Invariant | Self::Stopped(_) => None,
        }
    }

    /// This cause's native code, read from [`Self::catalog_code`] where the
    /// cause has one.
    pub fn code(&self) -> Code {
        match self {
            Self::Invariant => Code::RuntimeInvariant,
            Self::Stopped(Stop::Cancelled { .. }) => Code::Cancelled,
            Self::Stopped(Stop::Physical(_)) => Code::ResourceExhausted,
            Self::Stopped(Stop::ValueLimit { .. }) => Code::StageLimitExceeded,
            Self::Stopped(Stop::Semantic(_)) => Code::RuntimeInvariant,
            Self::Refused(_) | Self::Limit(_) => self
                .catalog_code()
                .and_then(|catalog| Code::from_code(catalog.code()))
                .unwrap_or(Code::RuntimeInvariant),
        }
    }

    /// The catalog cause under [`Self::code`], where the cause names one.
    pub fn cause(&self) -> Option<&'static str> {
        self.catalog_code().map(|catalog| catalog.cause())
    }

    /// The caller-budget denial of a reached ceiling (FR-255 Behavior 1):
    /// a denied normalization charge, a walk ceiling or intake's byte limit.
    /// `None` for a cause that is no ceiling.
    pub fn stop_record(&self) -> Option<fsl_foundation::stop_record::StopRecord> {
        match self {
            Self::Refused(refusals) => refusals[0].cause.stop_record(),
            Self::Limit(incomplete) => Some(incomplete.clone()),
            Self::Invariant | Self::Stopped(_) => None,
        }
    }
}

/// I1's refusal: the `model` declaration it concerns and why.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnitIntakeRefusal {
    /// The declaration's alias.
    pub alias: String,
    /// The selected domain package identity.
    pub identity: String,
    /// The span of the `model` declaration.
    pub span: Span,
    /// The typed cause.
    pub cause: UnitIntakeCause,
}

/// Produce IR's selected-identity rows from the exact admitted document and
/// normalization that `SelectedModel` retains. The row payloads are minted
/// here; consumers only validate and carry these rows with the package.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct SelectedExactRows {
    declarations: Vec<SelectedExactDeclarationRow>,
    fields: Vec<SelectedExactFieldRow>,
    tuples: Vec<filament_contract_model::SelectedTupleDeclarationRow>,
}

impl SelectedExactRows {
    /// The declaration identity rows minted while the selected domain
    /// documents were admitted and normalized.
    pub fn declarations(&self) -> &[SelectedExactDeclarationRow] {
        &self.declarations
    }

    /// The record-field identity rows minted by the same admission.
    pub fn fields(&self) -> &[SelectedExactFieldRow] {
        &self.fields
    }

    /// The tuple declaration identities minted by the same admission.
    pub fn tuples(&self) -> &[filament_contract_model::SelectedTupleDeclarationRow] {
        &self.tuples
    }

    /// The declaration and field rows, validated against the package IR
    /// admission that retained the same selected declarations.
    pub fn exact_identities(
        &self,
        package: &filament_contract_model::CheckedPackageV2,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<SelectedExactIdentities, ExactTypeProjectionBoundedError> {
        super::selected_exact_identities_from_rows(
            package,
            &self.declarations,
            &self.fields,
            bounds,
            storage,
        )
    }

    fn extend(&mut self, other: Self) {
        self.declarations.extend(other.declarations);
        self.fields.extend(other.fields);
        self.tuples.extend(other.tuples);
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum SelectedExactRowsError {
    Limit(fsl_foundation::stop_record::StopRecord),
    Stopped(Stop),
    Invariant,
}

impl From<Stop> for SelectedExactRowsError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<NormalizationVisitFailure> for UnitIntakeCause {
    fn from(failure: NormalizationVisitFailure) -> Self {
        match failure {
            NormalizationVisitFailure::Limit(limit) => Self::Limit(limit),
            NormalizationVisitFailure::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

impl From<NormalizationVisitFailure> for SelectedExactRowsError {
    fn from(failure: NormalizationVisitFailure) -> Self {
        match failure {
            NormalizationVisitFailure::Limit(limit) => Self::Limit(limit),
            NormalizationVisitFailure::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

/// The alias-free producer shared by source-unit intake and snapshot intake.
#[implements("FR-086-AC-6")]
fn normalize_with_exact_rows(
    package: &DomainPackage,
    meter: &mut NormalizationSteps,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(EffectiveView, SelectedExactRows), UnitIntakeCause> {
    let view = match normalize_on(package, meter, bounds, storage) {
        NormalizeOutcome::Completed(view) => view,
        NormalizeOutcome::Refused(refusals) => return Err(UnitIntakeCause::Refused(refusals)),
        NormalizeOutcome::Incomplete(incomplete) => {
            return Err(UnitIntakeCause::Limit(incomplete));
        }
        NormalizeOutcome::Stopped(stop) => return Err(UnitIntakeCause::Stopped(stop)),
    };
    let systems = crate::model::systems::classify(package, meter).map_err(UnitIntakeCause::from)?;
    if let Ok(refusals) = Refusals::try_from(systems.refusals) {
        return Err(UnitIntakeCause::Refused(refusals));
    }
    let rows =
        selected_exact_rows(package, &view, meter, bounds, storage).map_err(
            |error| match error {
                SelectedExactRowsError::Limit(incomplete) => UnitIntakeCause::Limit(incomplete),
                SelectedExactRowsError::Stopped(stop) => UnitIntakeCause::Stopped(stop),
                SelectedExactRowsError::Invariant => UnitIntakeCause::Invariant,
            },
        )?;
    Ok((view, rows))
}

#[implements("FR-086-AC-6")]
pub(crate) fn normalize_model_with_provenance(
    package: &DomainPackage,
    limits: ModelNormalizationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<(EffectiveView, NormalizedModelProvenance), UnitIntakeCause> {
    let mut meter = NormalizationSteps::new(limits).with_cancel(bounds.cancel().clone());
    let (view, rows) = normalize_with_exact_rows(package, &mut meter, bounds, storage)?;
    Ok((
        view,
        NormalizedModelProvenance {
            rows,
            meter: NormalizationOwner::new(meter),
        },
    ))
}

fn charge_selected_row_inspection(
    meter: &mut NormalizationSteps,
) -> Result<(), SelectedExactRowsError> {
    meter
        .visit(StepVisit::new(NormalizationStage::NormalizeDeclaration))
        .map_err(SelectedExactRowsError::from)
}

fn selected_exact_rows(
    package: &DomainPackage,
    view: &EffectiveView,
    meter: &mut NormalizationSteps,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<SelectedExactRows, SelectedExactRowsError> {
    let selected_document = package.model_selection.identity.as_str();
    let mut declarations = Vec::new();
    let mut fields = Vec::new();
    let mut tuples = Vec::new();
    let mut record_keys = HashMap::new();
    let mut field_records = HashMap::new();
    let mut record_value_types = Vec::new();
    let mut declarations_by_owner = HashMap::new();
    let mut type_identities = HashMap::new();

    for entry in view.declarations() {
        charge_selected_row_inspection(meter)?;
        if !entry.visible() {
            continue;
        }
        if let Some(owner) = entry.owner_effective_type() {
            declarations_by_owner
                .entry(owner)
                .or_insert_with(Vec::new)
                .push(entry);
        } else {
            type_identities.insert(
                entry.original().clone(),
                entry.effective_id(bounds, storage)?,
            );
        }
    }

    for record in &package.records {
        charge_selected_row_inspection(meter)?;
        match record {
            DomainPackageRecord::RecordValueType(record) => {
                record_value_types.push(record);
                let exact = crate::model::key::model_node_key(
                    &record.key.package,
                    "model",
                    "record_value_type",
                    &record.key.node,
                    bounds,
                    storage,
                )
                .map_err(key_failure)?;
                let structural =
                    checked_model_node(&record.key.package, "record_value_type", &record.key.node);
                record_keys.insert(record.key.clone(), exact.clone());
                declarations.push(SelectedExactDeclarationRow::new(
                    structural,
                    selected_document,
                    SelectedExactDeclarationForm::RecordValueType,
                    record.key.node.as_str(),
                    SelectedExactIdentity::Record(exact),
                ));
            }
            DomainPackageRecord::ObjectType(record) => {
                let Some(effective) = type_identities.get(&record.key) else {
                    return Err(SelectedExactRowsError::Invariant);
                };
                crate::model::key::object_type_node_key(&record.key, bounds, storage)
                    .map_err(key_failure)?;
                declarations.push(SelectedExactDeclarationRow::new(
                    checked_model_node(&record.key.package, "object_type", &record.key.node),
                    selected_document,
                    SelectedExactDeclarationForm::ObjectType,
                    record.key.node.as_str(),
                    SelectedExactIdentity::Object(effective.clone()),
                ));
            }
            DomainPackageRecord::TupleValueType(record) => {
                let node_key = crate::model::key::model_node_key(
                    &record.key.package,
                    "model",
                    "tuple_value_type",
                    &record.key.node,
                    bounds,
                    storage,
                )
                .map_err(key_failure)?;
                tuples.push(filament_contract_model::SelectedTupleDeclarationRow::new(
                    checked_model_node(&record.key.package, "tuple_value_type", &record.key.node),
                    selected_document,
                    record.key.node.as_str(),
                    node_key,
                ));
            }
            DomainPackageRecord::FieldMember(field) => {
                field_records.insert(field.key.clone(), field);
            }
            _ => {}
        }
    }
    for unit in &package.units {
        charge_selected_row_inspection(meter)?;
        let exact = crate::model::key::model_node_key(
            &unit.key.package,
            "scalar_type",
            "unit",
            &unit.key.node,
            bounds,
            storage,
        )
        .map_err(key_failure)?;
        declarations.push(SelectedExactDeclarationRow::new(
            CheckedNodeId {
                package: unit.key.package.as_str().into(),
                path: vec![
                    CheckedNodePathSegment::Name("scalar_type".into()),
                    CheckedNodePathSegment::Name("unit".into()),
                    CheckedNodePathSegment::Name(unit.key.node.as_str().into()),
                ],
                ordinal: 0,
            },
            selected_document,
            SelectedExactDeclarationForm::DeclaredUnit,
            unit.key.node.as_str(),
            SelectedExactIdentity::DeclaredUnit(UnitId::Declared(exact)),
        ));
    }

    let mut originals = HashMap::with_capacity(package.originals.len());
    for (key, original) in &package.originals {
        charge_selected_row_inspection(meter)?;
        originals.insert(key, original);
    }

    for record in record_value_types {
        charge_selected_row_inspection(meter)?;
        let Some(record_key) = record_keys.get(&record.key) else {
            return Err(SelectedExactRowsError::Invariant);
        };
        let Some(effective) = type_identities.get(&record.key) else {
            return Err(SelectedExactRowsError::Invariant);
        };
        let Some(owner_declarations) = declarations_by_owner.get(effective) else {
            continue;
        };
        for entry in owner_declarations {
            let Some(field) = field_records.get(entry.original()) else {
                continue;
            };
            let Some(name) = originals
                .get(&field.key)
                .and_then(|original| original.member_name.as_deref())
            else {
                return Err(SelectedExactRowsError::Invariant);
            };
            let member_id = MemberId::construct(
                MemberOwner::Node(record_key.clone()),
                crate::model::key::owned_text(name, bounds)?,
                bounds,
                storage,
            )
            .map_err(|stop| match stop {
                Stop::Semantic(filament_exact::SemanticStop::EmptyMemberName) => {
                    SelectedExactRowsError::Invariant
                }
                other => SelectedExactRowsError::Stopped(other),
            })?;
            fields.push(SelectedExactFieldRow::new(
                checked_model_node(&record.key.package, "record_value_type", &record.key.node),
                selected_document,
                record.key.node.as_str(),
                field.key.node.as_str(),
                member_id,
            ));
        }
    }
    Ok(SelectedExactRows {
        declarations,
        fields,
        tuples,
    })
}

/// A malformed selected key breaks intake's own invariant; every other
/// kernel stop is the caller's and is kept.
fn key_failure(stop: Stop) -> SelectedExactRowsError {
    match stop {
        Stop::Semantic(filament_exact::SemanticStop::NodeKey(_)) => {
            SelectedExactRowsError::Invariant
        }
        other => SelectedExactRowsError::Stopped(other),
    }
}

/// Structural IR node recipe for one selected model declaration. The path
/// is exactly the `model/<form>/<original-node>` declaration key recipe used
/// by `model_node_key` above.
fn checked_model_node(package: &str, form: &str, node: &str) -> CheckedNodeId {
    CheckedNodeId {
        package: package.into(),
        path: vec![
            CheckedNodePathSegment::Name("model".into()),
            CheckedNodePathSegment::Name(form.into()),
            CheckedNodePathSegment::Name(node.into()),
        ],
        ordinal: 0,
    }
}

/// Admit each of a unit's `model` declarations, in source order, against
/// `packages` (a [`ModelPackageInput`]): FR-154 admission (one version of
/// each identity), [`crate::model::intake::read_records`], then normalization under `limits`. A
/// package identity is normalized once and may be selected under more than
/// one unit-local alias; every alias still receives its own declaration span.
/// It stops at the first identity that does not admit.
///
/// The cancellation of `bounds` is polled at every normalization charge
/// (FR-276); identities are built under `bounds` and `storage`.
#[implements("FR-086-AC-6")]
pub fn admit_unit(
    selections: &[ModelSelection],
    packages: &ModelPackageInput,
    limits: ModelNormalizationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<SelectedModels, UnitIntakeRefusal> {
    let refuse = |selection: &ModelSelection, cause| UnitIntakeRefusal {
        alias: selection.alias.clone(),
        identity: selection.identity.clone(),
        span: selection.span,
        cause,
    };
    // Normalize each package identity once, in canonical order (identity
    // bytes), never in source or alias order. A source unit may bind one
    // package identity under several aliases; package_input has already
    // established that each identity names exactly one supplied document.
    let mut offered: Vec<&ModelSelection> = selections.iter().collect();
    offered.sort_by(|left, right| left.identity.as_bytes().cmp(right.identity.as_bytes()));
    offered.dedup_by(|left, right| left.identity == right.identity);
    let admitted = admit_located(
        &offered,
        |selection| selection.identity.as_str(),
        packages,
        limits.intake,
    )
    .map_err(|(selection, refusal)| {
        refuse(
            selection,
            UnitIntakeCause::Refused(Refusals::new(refusal, Vec::new())),
        )
    })?;
    let mut meter = NormalizationSteps::new(limits).with_cancel(bounds.cancel().clone());
    let mut normalized = BTreeMap::new();
    let mut versions = BTreeMap::new();
    let mut rows = SelectedExactRows::default();
    for (selection, package_ref, document) in admitted {
        let package = read_domain_package(package_ref, &document, bounds, storage)
            .map_err(|stop| refuse(selection, UnitIntakeCause::Stopped(stop)))?
            .map_err(|refusals| {
                let cause = Refusals::try_from(refusals)
                    .map_or(UnitIntakeCause::Invariant, UnitIntakeCause::Refused);
                refuse(selection, cause)
            })?;
        let (view, normalized_rows) =
            normalize_with_exact_rows(&package, &mut meter, bounds, storage)
                .map_err(|cause| refuse(selection, cause))?;
        rows.extend(normalized_rows);
        if let Some(version) = document
            .tree()
            .get("package")
            .and_then(|package| package.get("version"))
            .and_then(serde_json::Value::as_str)
        {
            versions.insert(selection.identity.clone(), version.to_owned());
        }
        normalized.insert(
            selection.identity.clone(),
            SelectedModel {
                alias: selection.alias.clone(),
                span: selection.span,
                view,
                operation_clauses: Vec::new(),
                type_invariants: Vec::new(),
            },
        );
    }
    let entries = selections
        .iter()
        .map(|selection| {
            let mut model = normalized
                .get(&selection.identity)
                .cloned()
                .expect("each model declaration's identity was normalized");
            model.alias = selection.alias.clone();
            model.span = selection.span;
            model
        })
        .collect();
    Ok(SelectedModels {
        entries,
        versions,
        meter: NormalizationOwner::new(meter),
        rows,
        record_clauses: packages.record_clauses().clone(),
    })
}

/// Admit model selections from several source units together. An identity is
/// normalized once across the unit list, while each unit-local alias and
/// declaration span remains available in the aggregate `SelectedModels`.
/// Repeating one identity within a unit is admitted under each unit-local
/// alias, while each identity is normalized once.
pub fn admit_units(
    selections_by_unit: &[&[ModelSelection]],
    packages: &ModelPackageInput,
    limits: ModelNormalizationLimits,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<SelectedModels, UnitIntakeRefusal> {
    let mut selections = Vec::new();
    let mut unique = BTreeMap::<String, ModelSelection>::new();
    for unit in selections_by_unit {
        for selection in *unit {
            unique
                .entry(selection.identity.clone())
                .or_insert_with(|| selection.clone());
            selections.push(selection.clone());
        }
    }

    let unique: Vec<_> = unique.into_values().collect();
    let admitted = admit_unit(&unique, packages, limits, bounds, storage)?;
    let versions = admitted.versions.clone();
    let by_identity: BTreeMap<_, _> = unique
        .into_iter()
        .zip(admitted.entries)
        .map(|(selection, model)| (selection.identity, model))
        .collect();
    let entries = selections
        .into_iter()
        .map(|selection| {
            let mut model = by_identity
                .get(&selection.identity)
                .cloned()
                .expect("each source model selection has one admitted identity");
            model.alias = selection.alias;
            model.span = selection.span;
            model
        })
        .collect();
    Ok(SelectedModels {
        entries,
        versions,
        meter: admitted.meter,
        rows: admitted.rows,
        record_clauses: admitted.record_clauses,
    })
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod selected_exact_identity_tests {
    use super::*;
    use crate::model::domain_package::{
        ComponentRecord, EndpointRecord, FieldMemberRecord, Multiplicity, ObjectTypeRecord,
        OriginalDeclaration, PortDirection, RecordValueTypeRecord, TuplePositionRecord,
        TupleValueTypeRecord, ValueTypeRef,
    };
    use crate::model::normalize::{normalize_on, NormalizeOutcome};
    use filament_exact::Presence;
    use fsl_semantics_value::test_context::context;
    use ix_trace_rs::trace;
    use serde_json::json;

    fn key(node: &str) -> DeclarationKey {
        DeclarationKey {
            package: "acme/orders".into(),
            node: node.into(),
        }
    }

    fn flat_record_package(count: usize) -> DomainPackage {
        let mut records = Vec::with_capacity(count * 2);
        let mut fields = Vec::with_capacity(count);
        let mut originals = BTreeMap::new();
        for index in 0..count {
            let record = key(&format!("ix://acme/orders/R{index:05}"));
            records.push(DomainPackageRecord::RecordValueType(
                RecordValueTypeRecord {
                    key: record.clone(),
                    identity_fields: Vec::new(),
                    supertypes: Vec::new(),
                },
            ));
            let field = key(&format!("{}/f", record.node));
            fields.push(DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: field.clone(),
                owner: record,
                value_type: ValueTypeRef::Native(
                    crate::model::domain_package::NativeValueType::Integer,
                ),
                multiplicity: Multiplicity {
                    lower: 1,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                },
                presence: Presence::Required,
                subsets: Vec::new(),
                redefines: None,
                position: 0,
            }));
            originals.insert(
                field,
                OriginalDeclaration {
                    meaning: None,
                    origin: json!({}),
                    member_name: Some("f".into()),
                },
            );
        }
        records.extend(fields);
        let mut package = DomainPackage::new(
            filament_checked::model::domain_package::DomainPackageRef {
                identity: "acme/orders".into(),
            },
            records,
        );
        package.originals = originals;
        package
    }

    fn systems_port_package(valid: bool) -> DomainPackage {
        let mut package = flat_record_package(0);
        let object = |name: &str, interface| {
            DomainPackageRecord::ObjectType(ObjectTypeRecord {
                key: key(name),
                interface_features: interface,
                abstract_type: false,
                supertypes: Vec::new(),
            })
        };
        let one = Multiplicity {
            lower: 1,
            upper: Some(1),
            ordered: false,
            unique: true,
        };
        package.records = vec![
            object("ix://acme/orders/Sys", None),
            object("ix://acme/orders/Flow", Some(Vec::new())),
            DomainPackageRecord::Component(ComponentRecord {
                key: key("ix://acme/orders/pump"),
                owning_type: key("ix://acme/orders/Sys"),
                value_type: key("ix://acme/orders/Sys"),
                multiplicity: one,
                has_part_signature: true,
            }),
            DomainPackageRecord::Endpoint(EndpointRecord {
                key: key("ix://acme/orders/outlet"),
                owning_component: key("ix://acme/orders/pump"),
                value_type: key(if valid {
                    "ix://acme/orders/Flow"
                } else {
                    "ix://acme/orders/Sys"
                }),
                direction: Some(PortDirection::Out),
                multiplicity: one,
            }),
        ];
        package
    }

    #[trace("FR-086-AC-6", "FR-276-AC-7")]
    #[test]
    fn retained_model_normalization_keeps_the_cancelled_stop() {
        use filament_exact::CancelCause;

        let package = systems_port_package(true);
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let (bounds, storage) = context();
            bounds.cancel().cancel(cause);
            assert!(matches!(
                normalize_model_with_provenance(
                    &package,
                    ModelNormalizationLimits::UNLIMITED,
                    &bounds,
                    &storage,
                ),
                Err(UnitIntakeCause::Stopped(Stop::Cancelled { cause: actual }))
                    if actual == cause
            ));
        }
    }

    #[trace("FR-086-AC-6", "FR-276-AC-7")]
    #[test]
    fn cancelled_model_visits_stop_conformance_and_projection_directly() {
        use crate::model::conformance::{check_field_redefinition, ConformanceCheckOutcome};
        use filament_exact::CancelCause;

        let package = flat_record_package(1);
        let (bounds, storage) = context();
        let mut steps = NormalizationSteps::new(ModelNormalizationLimits::UNLIMITED)
            .with_cancel(bounds.cancel().clone());
        let NormalizeOutcome::Completed(view) =
            normalize_on(&package, &mut steps, &bounds, &storage)
        else {
            panic!("the field fixture must normalize");
        };
        let field = key("ix://acme/orders/R00000/f");
        let before = steps.step_count();
        let cause = CancelCause::Requested;
        bounds.cancel().cancel(cause);
        assert_eq!(
            check_field_redefinition(
                view.model_index(),
                &field,
                &field,
                &mut steps,
                &bounds,
                &storage,
            ),
            ConformanceCheckOutcome::Stopped(Stop::Cancelled { cause })
        );
        assert!(matches!(
            selected_exact_rows(&package, &view, &mut steps, &bounds, &storage),
            Err(SelectedExactRowsError::Stopped(Stop::Cancelled { cause: actual })) if actual == cause
        ));
        assert_eq!(steps.step_count(), before);
    }

    #[trace("FR-086-AC-6")]
    #[test]
    fn retained_model_systems_admission_keeps_refusals_and_the_original_meter() {
        let (bounds, storage) = context();
        use crate::model::accounting::NormalizationLimitKind;
        let valid = systems_port_package(true);
        let (view, provenance) = normalize_model_with_provenance(
            &valid,
            ModelNormalizationLimits::UNLIMITED,
            &bounds,
            &storage,
        )
        .expect("valid systems mapping admits for retained snapshot use");
        assert_eq!(view.model_selection(), &valid.model_selection);
        assert!(!provenance.rows.declarations.is_empty());

        let invalid = systems_port_package(false);
        let Err(UnitIntakeCause::Refused(refusals)) = normalize_model_with_provenance(
            &invalid,
            ModelNormalizationLimits::UNLIMITED,
            &bounds,
            &storage,
        ) else {
            panic!("an Object is no Port interface");
        };
        assert_eq!(refusals.len(), 1);
        let refusal = refusals.iter().next().expect("Port refusal");
        assert_eq!(refusal.code, Code::InvalidModelBinding);
        assert_eq!(
            refusal.cause,
            crate::model::normalize::ModelRefusalCause::WrongExport
        );
        assert!(refusal.detail.contains("required kind Interface"));

        let mut normalizing = NormalizationSteps::new(ModelNormalizationLimits::UNLIMITED);
        assert!(matches!(
            normalize_on(&valid, &mut normalizing, &bounds, &storage),
            NormalizeOutcome::Completed(_)
        ));
        let normalization_work = normalizing.consumed(NormalizationLimitKind::Steps);
        let prefix = 7;
        let bound = prefix + normalization_work + 1;
        let mut short =
            NormalizationSteps::new(ModelNormalizationLimits::UNLIMITED.with_steps(bound));
        short
            .visit(StepVisit::new(NormalizationStage::NormalizeDeclaration).steps(prefix))
            .expect("original caller prefix");
        let Err(UnitIntakeCause::Limit(denial)) =
            normalize_with_exact_rows(&valid, &mut short, &bounds, &storage)
        else {
            panic!("the second systems classification visit must use the same bound");
        };
        let stop = denial;
        assert_eq!(stop.setting, Some("model.steps"));
        assert_eq!(stop.bound, Some(bound));
        assert_eq!(
            stop.needed.map(|needed| needed.amount),
            Some(filament_exact::Needed::Exact(bound + 1))
        );
    }

    #[test]
    fn flat_selected_rows_scale_for_declarations_followed_by_fields() {
        let (bounds, storage) = context();
        let mut steps = Vec::new();
        for count in [1_000, 4_000, 16_000] {
            let package = flat_record_package(count);
            let mut meter = NormalizationSteps::new(ModelNormalizationLimits::default());
            let view = match normalize_on(&package, &mut meter, &bounds, &storage) {
                NormalizeOutcome::Completed(view) => view,
                other => panic!("{count} flat declarations and fields normalize: {other:?}"),
            };
            let rows = selected_exact_rows(&package, &view, &mut meter, &bounds, &storage)
                .unwrap_or_else(|error| panic!("{count} flat declarations project: {error:?}"));
            assert_eq!(rows.declarations.len(), count);
            assert_eq!(rows.fields.len(), count);
            let consumed = meter.consumed(crate::model::accounting::NormalizationLimitKind::Steps);
            eprintln!("flat-projection-scale N={count} Steps={consumed}");
            steps.push(consumed);
        }
        assert!(steps[1] <= 5 * steps[0]);
        assert!(steps[2] <= 5 * steps[1]);
    }

    #[test]
    fn intake_mints_record_field_and_reference_supply_rows_from_the_admitted_model() {
        let (bounds, storage) = context();
        let record = key("ix://acme/orders/Receipt");
        let parent = key("ix://acme/orders/Identified");
        let field = key("ix://acme/orders/Receipt/number");
        let inherited_field = key("ix://acme/orders/Identified/id");
        let unit = key("ix://acme/orders/unit/second");
        let object = key("ix://acme/orders/Order");
        let mut package = DomainPackage::new(
            filament_checked::model::domain_package::DomainPackageRef {
                identity: "acme/orders".into(),
            },
            vec![
                DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
                    key: parent.clone(),
                    identity_fields: Vec::new(),
                    supertypes: Vec::new(),
                }),
                DomainPackageRecord::FieldMember(FieldMemberRecord {
                    key: inherited_field.clone(),
                    owner: parent.clone(),
                    value_type: ValueTypeRef::Native(
                        crate::model::domain_package::NativeValueType::Integer,
                    ),
                    multiplicity: Multiplicity {
                        lower: 1,
                        upper: Some(1),
                        ordered: false,
                        unique: true,
                    },
                    presence: Presence::Required,
                    subsets: Vec::new(),
                    redefines: None,
                    position: 0,
                }),
                DomainPackageRecord::RecordValueType(RecordValueTypeRecord {
                    key: record.clone(),
                    identity_fields: Vec::new(),
                    supertypes: vec![parent.clone()],
                }),
                DomainPackageRecord::FieldMember(FieldMemberRecord {
                    key: field.clone(),
                    owner: record.clone(),
                    value_type: ValueTypeRef::Native(
                        crate::model::domain_package::NativeValueType::Integer,
                    ),
                    multiplicity: Multiplicity {
                        lower: 1,
                        upper: Some(1),
                        ordered: false,
                        unique: true,
                    },
                    presence: Presence::Required,
                    subsets: Vec::new(),
                    redefines: None,
                    position: 0,
                }),
                DomainPackageRecord::ObjectType(ObjectTypeRecord {
                    key: object.clone(),
                    interface_features: None,
                    abstract_type: false,
                    supertypes: Vec::new(),
                }),
            ],
        );
        package
            .units
            .push(crate::model::domain_package::PackageUnitRecord {
                key: unit.clone(),
                name: "second".into(),
                dimension: key("ix://acme/orders/dimension/Time"),
                target: None,
                scale: "1".into(),
                offset: "0".into(),
            });
        package.originals.insert(
            inherited_field.clone(),
            OriginalDeclaration {
                meaning: None,
                origin: json!({}),
                member_name: Some("id".into()),
            },
        );
        package.originals.insert(
            field.clone(),
            OriginalDeclaration {
                meaning: None,
                origin: json!({}),
                member_name: Some("number".into()),
            },
        );
        let mut meter = NormalizationSteps::new(ModelNormalizationLimits::UNLIMITED);
        let view = match normalize_on(&package, &mut meter, &bounds, &storage) {
            NormalizeOutcome::Completed(view) => view,
            other => panic!("the fixture model normalizes: {other:?}"),
        };

        let SelectedExactRows {
            declarations,
            fields,
            tuples,
        } = selected_exact_rows(&package, &view, &mut meter, &bounds, &storage)
            .expect("the admitted model produces typed identity rows");
        let record_node = checked_model_node(&record.package, "record_value_type", &record.node);
        let record_key = crate::model::key::model_node_key(
            &record.package,
            "model",
            "record_value_type",
            &record.node,
            &bounds,
            &storage,
        )
        .expect("the record declaration key is valid");
        assert!(declarations.iter().any(|row| {
            row.structural_node == record_node
                && row.selected_document.as_ref() == "acme/orders"
                && row.original_identity.as_ref() == record.node
                && row.form == SelectedExactDeclarationForm::RecordValueType
                && row.exact_identity == SelectedExactIdentity::Record(record_key.clone())
        }));
        assert!(declarations.iter().any(|row| {
            row.original_identity.as_ref() == object.node
                && row.form == SelectedExactDeclarationForm::ObjectType
                && row.exact_identity
                    == SelectedExactIdentity::Object(view.type_identities()[&object].clone())
        }));
        let unit_key = crate::model::key::model_node_key(
            &unit.package,
            "scalar_type",
            "unit",
            &unit.node,
            &bounds,
            &storage,
        )
        .expect("the declared unit key is valid");
        assert!(declarations.iter().any(|row| {
            row.structural_node.package.as_ref() == unit.package
                && row.original_identity.as_ref() == unit.node
                && row.form == SelectedExactDeclarationForm::DeclaredUnit
                && row.exact_identity
                    == SelectedExactIdentity::DeclaredUnit(UnitId::Declared(unit_key.clone()))
        }));
        assert!(fields.iter().any(|row| {
            row.record_node == record_node
                && row.selected_document.as_ref() == "acme/orders"
                && row.record_original_identity.as_ref() == record.node
                && row.field_original_identity.as_ref() == field.node
                && row.member_id
                    == MemberId::construct(
                        MemberOwner::Node(record_key.clone()),
                        "number".to_owned(),
                        &bounds,
                        &storage,
                    )
                    .expect("a declared field name produces a member identity")
        }));
        assert!(tuples.is_empty());
        assert!(fields.iter().any(|row| {
            row.record_node == record_node
                && row.record_original_identity.as_ref() == record.node
                && row.field_original_identity.as_ref() == inherited_field.node
                && row.member_id
                    == MemberId::construct(
                        MemberOwner::Node(record_key.clone()),
                        "id".to_owned(),
                        &bounds,
                        &storage,
                    )
                    .expect("an inherited field name produces a member identity")
        }));
    }

    /// QSL-1398 ticket-level acceptance evidence: intake retains a selected
    /// tuple's original identity and the Exact key for its checked declaration.
    #[test]
    fn intake_mints_a_tuple_row_from_the_selected_model_record() {
        let (bounds, storage) = context();
        let tuple = key("ix://acme/orders/Pair");
        let package = DomainPackage::new(
            filament_checked::model::domain_package::DomainPackageRef {
                identity: "acme/orders".into(),
            },
            vec![
                DomainPackageRecord::TupleValueType(TupleValueTypeRecord { key: tuple.clone() }),
                DomainPackageRecord::TuplePosition(TuplePositionRecord {
                    key: key("ix://acme/orders/Pair/p0"),
                    owner: tuple.clone(),
                    ordinal: 0,
                    value_type: ValueTypeRef::Native(
                        crate::model::domain_package::NativeValueType::Boolean,
                    ),
                }),
            ],
        );
        let mut meter = NormalizationSteps::new(ModelNormalizationLimits::UNLIMITED);
        let NormalizeOutcome::Completed(view) =
            normalize_on(&package, &mut meter, &bounds, &storage)
        else {
            panic!("the tuple model normalizes")
        };

        let SelectedExactRows {
            declarations,
            fields,
            tuples,
        } = selected_exact_rows(&package, &view, &mut meter, &bounds, &storage)
            .expect("tuple identity is valid");
        let row = tuples.first().expect("one selected tuple row");
        let exact = crate::model::key::model_node_key(
            &tuple.package,
            "model",
            "tuple_value_type",
            &tuple.node,
            &bounds,
            &storage,
        )
        .expect("the tuple key is valid");
        assert_eq!(tuples.len(), 1);
        assert_eq!(
            row.structural_node,
            checked_model_node(&tuple.package, "tuple_value_type", &tuple.node)
        );
        assert_eq!(row.selected_document.as_ref(), "acme/orders");
        assert_eq!(row.original_identity.as_ref(), tuple.node);
        assert_eq!(row.node_key, exact);
        assert!(declarations.is_empty());
        assert!(fields.is_empty());
    }
}

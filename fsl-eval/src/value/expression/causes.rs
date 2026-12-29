// SPDX-License-Identifier: AGPL-3.0-or-later
//! The family-owned evaluation-time causes S6a returns in
//! [`filament_eval::FamilyResult`] (FR-090, ADR-013 O-16, T-6), defined
//! beside the evaluator that raises them. Layer 5 `value::expression` holds
//! every family's evaluator (ADR-011 §6.1), so the module path does not
//! decide the owning family: [`ProtocolClauseSnapshot`] is `ProtocolClause`'s,
//! [`ModelQueryRefusal`] carries `StateModel`'s model-query refusal. The
//! `Value`-family causes both evaluators raise live in `filament-eval`
//! (FR-403).

use std::collections::BTreeMap;

use ix_trace_rs::implements;

use filament_exact::ObjectReference;
use filament_semantic_value::catalog::projection::{FieldFormatter, ProjectionFailure};
use filament_semantic_value::catalog::{
    render_identity, CatalogCode, CatalogCoded, UndefinedCoded, UndefinedReason, UndefinedRecord,
    STATE_MODEL_CATALOG_PREFIX,
};
use filament_semantic_value::location::{ExpressionLocation, ExpressionOwner};

use filament_checked::key::DeclarationKey;
use filament_semantic_value::call::WrongSnapshotCause;
use fsl_semantics::model::key::PopulationKey;
use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};
use fsl_semantics::model::observation::AdmissionRecord;

/// FR-139-AC-7: the public `only` undefined payload identifies its source
/// and enclosing row without exposing how many objects matched.
#[derive(Debug)]
pub struct OnlyNotOneCause {
    /// The population whose selection was not singular.
    pub population: String,
    /// The checked expression where selection failed.
    pub location: Option<ExpressionLocation>,
    /// The retained enclosing row, when supplied.
    pub enclosing_row: Option<String>,
}

impl UndefinedCoded for OnlyNotOneCause {
    fn catalog_prefix(&self) -> Option<&'static str> {
        Some(STATE_MODEL_CATALOG_PREFIX)
    }

    fn undefined_record(&self) -> UndefinedRecord {
        let row = self
            .enclosing_row
            .clone()
            .or_else(|| {
                self.location
                    .as_ref()
                    .map(|location| expression_owner_name(&location.origin))
            })
            .unwrap_or_else(|| "unknown".to_owned());
        let locus = match (&self.enclosing_row, &self.location) {
            (Some(row), Some(location)) => {
                format!("{row}#{}", expression_locus(location))
            }
            (Some(row), None) => format!("{row}#unknown"),
            (None, Some(location)) => format!(
                "{}#{}",
                expression_owner_name(&location.origin),
                expression_locus(location)
            ),
            (None, None) => "unknown".to_owned(),
        };
        UndefinedRecord {
            reason: UndefinedReason::OnlyNotOne,
            fields: BTreeMap::from([
                ("population", self.population.clone()),
                ("locus", locus),
                ("row", row),
            ]),
        }
    }
}

/// Render the owner only when a caller requests the public undefined record.
fn expression_owner_name(owner: &ExpressionOwner) -> String {
    match owner {
        ExpressionOwner::Body { function, .. } => format!("function {function}"),
        ExpressionOwner::Measure { function, .. } => format!("measure {function}"),
        ExpressionOwner::Expression => "expression".to_owned(),
        ExpressionOwner::TypeDeclaration { name } => name.clone(),
        ExpressionOwner::StateClause { clause, .. } => clause.clone(),
        ExpressionOwner::ProtocolAttempt {
            protocol, attempt, ..
        } => format!("protocol attempt {protocol}/{attempt}"),
        ExpressionOwner::ModelOperationClause {
            operation,
            kind,
            position,
        } => {
            let kind = match kind {
                filament_semantic_value::location::OperationClauseKind::Requires => "requires",
                filament_semantic_value::location::OperationClauseKind::Ensures => "ensures",
            };
            format!("{operation} {kind} clause {position}")
        }
    }
}

/// Render an expression path only when a caller requests the public undefined record.
fn expression_locus(location: &ExpressionLocation) -> String {
    let path = location.path();
    if path.is_empty() {
        "root".to_owned()
    } else {
        let suffix = path
            .iter()
            .map(usize::to_string)
            .collect::<Vec<_>>()
            .join("/");
        format!("root/{suffix}")
    }
}

/// A missing authenticated origin is a supported, typed boundary, rather
/// than permission to choose a population from object membership.
#[derive(Debug)]
pub struct ClockOriginUnavailable {
    /// The supplied reference-origin locus.
    pub locus: Option<fsl_semantics::model::object_environment::ReferenceOriginLocus>,
}

/// `locus` as a diagnostic field, its nodes and identities spelled in full.
fn origin_spelling(
    locus: &fsl_semantics::model::object_environment::ReferenceOriginLocus,
) -> String {
    use fsl_foundation::identity_text::{effective_text, node_for_message};
    use fsl_semantics::model::object_environment::ReferenceOriginLocus;
    let field_text = |field: &filament_semantic_value::declaration::FieldRef| {
        format!(
            "{}.{}",
            effective_text(&field.owner).unwrap_or_default(),
            field.name
        )
    };
    match locus {
        ReferenceOriginLocus::ObjectField {
            population,
            owner,
            field,
        } => format!(
            "ObjectField {{ population: {population}, owner: {owner:?}, field: {} }}",
            field_text(field),
            population = node_for_message(population),
        ),
        ReferenceOriginLocus::ContextField { owner, field } => format!(
            "ContextField {{ owner: {} {} {}, field: {} }}",
            node_for_message(owner.universe().root_type()),
            effective_text(owner.object_type()).unwrap_or_default(),
            owner.object(),
            field_text(field)
        ),
        other => format!("{other:?}"),
    }
}

impl CatalogCoded for ClockOriginUnavailable {
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("unknown_required_feature", "unsupported-feature")
    }

    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        let mut fields =
            BTreeMap::from([("reason", "clock-owner-population-authority".to_owned())]);
        if let Some(locus) = &self.locus {
            fields.insert("origin", origin_spelling(locus));
        }
        Some(fields)
    }
}

/// An exact rational cannot be placed in unbounded `Integer`. Unlike a
/// bounded target, it has no interval for a kernel domain-refusal payload.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct NonintegralNarrowing;

impl CatalogCoded for NonintegralNarrowing {
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("undefined_expression", "unproved-range")
    }

    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(BTreeMap::new())
    }

    /// The original cause writes its own fields through the native owner.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn project_catalog_fields(
        &self,
        _output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        Ok(Some(()))
    }
}

/// A typed unsupported construct refused before an evaluator invents
/// semantics for it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct UnsupportedConstruct {
    /// The construct whose semantics this path does not implement.
    pub what: &'static str,
}

impl CatalogCoded for UnsupportedConstruct {
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("unsupported_construct", "not-yet-implemented")
    }

    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(BTreeMap::from([("what", self.what.to_owned())]))
    }

    /// The original cause writes its own fields through the native owner.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn project_catalog_fields(
        &self,
        output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        output.text("what", self.what)?;
        Ok(Some(()))
    }
}

/// ADR-013 T-6: `ProtocolClause`'s evaluation-time refusal cause, carrying
/// [`WrongSnapshotCause`]. `ProtocolClause` owns `Pre` (ADR-012 §4.3;
/// FR-091-AC-8). The evaluator raises only
/// [`WrongSnapshotCause::WrongAnchor`]; [`WrongSnapshotCause::ForbiddenPreRead`]
/// is a checking-time cause. `catalog_code()` covers both (O-17).
///
/// Each variant carries the payload the catalog requires for its cause
/// (FR-096), read by [`CatalogCoded::catalog_fields`].
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub(crate) enum ProtocolClauseSnapshot {
    /// `wrong-anchor`: the required and the supplied anchor selection.
    WrongAnchor {
        /// The required anchor selection.
        required: &'static str,
        /// The supplied anchor selection.
        supplied: &'static str,
    },
    /// `forbidden-pre-read`: the exact prohibited read.
    #[cfg_attr(
        not(test),
        allow(
            dead_code,
            reason = "a checking-time cause: the evaluator raises only wrong-anchor (see the type doc); the checker's own refusal is `CheckCause::WrongSnapshot`"
        )
    )]
    ForbiddenPreRead {
        /// The prohibited read, rendered.
        read: String,
    },
}

impl ProtocolClauseSnapshot {
    /// The closed cause this payload belongs to.
    pub(crate) fn cause(&self) -> filament_semantic_value::call::WrongSnapshotCause {
        match self {
            Self::WrongAnchor { .. } => WrongSnapshotCause::WrongAnchor,
            Self::ForbiddenPreRead { .. } => WrongSnapshotCause::ForbiddenPreRead,
        }
    }
}

impl CatalogCoded for ProtocolClauseSnapshot {
    /// FR-063-AC-7: `#[deny(...)]` closes the `_ => unsupported(...)` escape
    /// hatch the seam probe alone cannot see.
    #[deny(clippy::wildcard_enum_match_arm)]
    fn catalog_code(&self) -> CatalogCode {
        match self.cause() {
            WrongSnapshotCause::WrongAnchor => CatalogCode::new("wrong_snapshot", "wrong-anchor"),
            WrongSnapshotCause::ForbiddenPreRead => {
                CatalogCode::new("wrong_snapshot", "forbidden-pre-read")
            }
            // FR-063: no arm for the probe variant under `--cfg seam_probe`
            // alone (`E0004`, this seam's evidence).
            //
            // The arm below exists only in the probe's build of the crates
            // above `fsl-eval` (`--cfg seam_probe_eval_downstream`):
            // `fsl-replay` depends on this crate, so it must compile there
            // for the root crate's own seams to be reached at all.
            #[cfg(seam_probe_eval_downstream)]
            WrongSnapshotCause::__SeamProbe => CatalogCode::new("__seam_probe__", "__seam_probe__"),
        }
    }

    /// FR-096's key table: `wrong-anchor` has `required` and `supplied`,
    /// `forbidden-pre-read` has `read`.
    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(match self {
            Self::WrongAnchor { required, supplied } => BTreeMap::from([
                ("required", (*required).to_owned()),
                ("supplied", (*supplied).to_owned()),
            ]),
            Self::ForbiddenPreRead { read } => BTreeMap::from([("read", read.clone())]),
        })
    }

    /// The original cause writes its own fields through the native owner.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn project_catalog_fields(
        &self,
        output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        match self {
            Self::WrongAnchor { required, supplied } => {
                output.text("required", required)?;
                output.text("supplied", supplied)?;
            }
            Self::ForbiddenPreRead { read } => output.text("read", read)?,
        }
        Ok(Some(()))
    }
}

/// FR-364 "Runtime navigation reads only the extent of its relationship":
/// the refusals a navigation decides itself, each retaining the relationship
/// by its declaration key and the receiver or target reference by its object
/// identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NavigationRefusal {
    /// `incomplete_population`/`incomplete-scope`: the relationship's extent
    /// is unlisted or incomplete, so it states nothing about the receiver's
    /// links.
    ExtentIncomplete {
        /// The navigated relationship.
        relationship: DeclarationKey,
        /// The receiver reference.
        receiver: ObjectReference,
    },
    /// `incomplete_population`/`incomplete-scope`: a selected target is
    /// missing and the manifest cannot decide whether it is dangling.
    TargetUndecidable {
        /// The navigated relationship.
        relationship: DeclarationKey,
        /// The first selected reference that is not present.
        reference: ObjectReference,
    },
    /// `dangling_reference`/`absent-target-in-complete-population`: a
    /// selected target is missing from populations the manifest closes.
    TargetDangling {
        /// The navigated relationship.
        relationship: DeclarationKey,
        /// The first selected reference that is not present.
        reference: ObjectReference,
    },
}

impl CatalogCoded for NavigationRefusal {
    fn catalog_code(&self) -> CatalogCode {
        match self {
            Self::ExtentIncomplete { .. } | Self::TargetUndecidable { .. } => {
                CatalogCode::new("incomplete_population", "incomplete-scope")
            }
            Self::TargetDangling { .. } => {
                CatalogCode::new("dangling_reference", "absent-target-in-complete-population")
            }
        }
    }

    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        let (relationship, name, object) = match self {
            Self::ExtentIncomplete {
                relationship,
                receiver,
            } => (relationship, "receiver", receiver),
            Self::TargetUndecidable {
                relationship,
                reference,
            }
            | Self::TargetDangling {
                relationship,
                reference,
            } => (relationship, "reference", reference),
        };
        Some(BTreeMap::from([
            ("relationship", relationship.node.clone()),
            (name, render_identity(object.object().as_str().as_bytes())),
        ]))
    }

    /// The original cause writes its own fields through the native owner.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn project_catalog_fields(
        &self,
        output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        let (relationship, name, object) = match self {
            Self::ExtentIncomplete {
                relationship,
                receiver,
            } => (relationship, "receiver", receiver),
            Self::TargetUndecidable {
                relationship,
                reference,
            }
            | Self::TargetDangling {
                relationship,
                reference,
            } => (relationship, "reference", reference),
        };
        output.text("relationship", &relationship.node)?;
        output.field(name, &mut |out| {
            out.identity(object.object().as_str().as_bytes())
        })?;
        Ok(Some(()))
    }
}

/// FR-049-AC-2/AC-3: a caller-supplied object environment holds, for an
/// attribute the expression reads, a value that is not of the attribute's
/// declared type under the evaluating package's own types (a foreign or
/// differently-typed unit, a wrong kind). The environment is caller input, so
/// the read refuses `invalid_runtime_input`/`wrong-value-kind` -- the pair the
/// argument admission uses for an ill-typed value -- and never completes or
/// faults.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct ObjectFieldIllTyped {
    /// The attribute's name.
    pub field: String,
}

impl CatalogCoded for ObjectFieldIllTyped {
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("invalid_runtime_input", "wrong-value-kind")
    }

    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(BTreeMap::from([("field", self.field.clone())]))
    }

    /// The original cause writes its own fields through the native owner.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn project_catalog_fields(
        &self,
        output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        output.text("field", &self.field)?;
        Ok(Some(()))
    }
}

/// FR-391 "Evaluation": a clause, `holds` atom, or source population query
/// reads a population the observation's snapshot does not list `complete`.
/// FR-106 requires a complete finite view before any such read: the read
/// stops with `incomplete_population`/`missing-required-artifact` when the
/// snapshot has no row for it and `incomplete_population`/`incomplete-scope`
/// when its row is not `complete` (FR-106 check 7; FSpec FR-153-AC-14).
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct NamedPopulationIncomplete {
    /// The population's declaration identity.
    pub population: PopulationKey,
    /// Whether the snapshot lists a row for the population at all.
    pub listed: bool,
}

impl CatalogCoded for NamedPopulationIncomplete {
    fn catalog_code(&self) -> CatalogCode {
        let cause = if self.listed {
            "incomplete-scope"
        } else {
            "missing-required-artifact"
        };
        CatalogCode::new("incomplete_population", cause)
    }

    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(BTreeMap::from([(
            "population",
            self.population.as_str().to_owned(),
        )]))
    }

    /// The original cause writes its own fields through the native owner.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn project_catalog_fields(
        &self,
        output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        output.text("population", self.population.as_str())?;
        Ok(Some(()))
    }
}

/// A read of a history field (FR-138) that holds no value at the instant the
/// read observes: the update of the step that reached the instant failed, so
/// the value is not known and a row must not read a stand-in. The read is
/// undetermined, naming the field.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct HistoryUnresolved {
    /// The history field's name.
    pub field: String,
}

impl CatalogCoded for HistoryUnresolved {
    /// `missing_declaration`/`missing-name`, naming the history field.
    fn catalog_code(&self) -> CatalogCode {
        CatalogCode::new("missing_declaration", "missing-name")
    }

    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(BTreeMap::from([("history", self.field.clone())]))
    }

    /// The original cause writes its own fields through the native owner.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn project_catalog_fields(
        &self,
        output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        output.text("history", &self.field)?;
        Ok(Some(()))
    }
}

/// FR-115: `ProtocolClause`'s refusal when a `Frame` run's check 11 cannot
/// evaluate the frame over the admitted invocation -- a declared delta that
/// disagrees (`population_delta_mismatch`/`delta-disagreement`), or the
/// conformance walk's ceiling. It carries FR-106's own admission record for
/// the finding, whose code and cause are the catalog's. A change outside the
/// frame is never this: it is a violation with a witness.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct ProtocolClauseFrameRefusal {
    /// The finding's admission record.
    pub(crate) record: AdmissionRecord,
}

impl CatalogCoded for ProtocolClauseFrameRefusal {
    fn catalog_code(&self) -> CatalogCode {
        self.record.catalog
    }

    /// The record's own input path (`population`, and `object` or `field`
    /// where the finding names one).
    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        Some(self.record.fields.clone().into_iter().collect())
    }
}

/// FR-090-AC-8: the `StateModel` model-query refusal as S6a carries it, in
/// `FamilyResult::Refused`. Holds the refusal's cause and detail and no
/// native-v1 `fsl_foundation::diagnostic::Code` (ADR-013 R-09); its catalog
/// code is the cause's own [`ModelRefusalCause::catalog_code`].
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelQueryRefusal {
    /// The refusal's closed cause.
    pub cause: ModelRefusalCause,
    /// The refusal's human-readable detail.
    pub detail: String,
}

impl From<ModelRefusal> for ModelQueryRefusal {
    fn from(refusal: ModelRefusal) -> Self {
        let ModelRefusal {
            code: _,
            cause,
            detail,
        } = refusal;
        Self { cause, detail }
    }
}

impl CatalogCoded for ModelQueryRefusal {
    fn catalog_code(&self) -> CatalogCode {
        self.cause
            .catalog_code()
            .with_prefix(fsl_semantics::family::FamilyKind::StateModel.catalog_code_prefix())
    }

    /// FR-096's key table rows for this cause (`absent-key` and
    /// `foreign-universe`); `None` for every cause with no row.
    fn catalog_fields(&self) -> Option<BTreeMap<&'static str, String>> {
        self.cause.catalog_fields()
    }

    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-80")]
    fn project_catalog_fields(
        &self,
        output: &mut FieldFormatter<'_>,
    ) -> Result<Option<()>, ProjectionFailure> {
        self.cause.project_catalog_fields(output)
    }
}

#[cfg(test)]
mod tests {
    use super::{
        ClockOriginUnavailable, ExpressionLocation, ExpressionOwner, ModelQueryRefusal,
        OnlyNotOneCause, ProtocolClauseSnapshot,
    };
    use filament_semantic_value::catalog::{CatalogCode, CatalogCoded, Category, UndefinedCoded};
    use fsl_foundation::diagnostic::{category_of, Code};
    use fsl_semantics::model::normalize::{ModelRefusal, ModelRefusalCause};
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    #[trace("FR-139-AC-7")]
    #[test]
    fn only_not_one_preserves_the_public_body_and_measure_loci() {
        for (origin, expected_row, expected_locus) in [
            (
                ExpressionOwner::Body {
                    function: "f".to_owned(),
                    index: 0,
                },
                "function f",
                "function f#root/2/1",
            ),
            (
                ExpressionOwner::Measure {
                    function: "m".to_owned(),
                    index: 0,
                },
                "measure m",
                "measure m#root/2/1",
            ),
        ] {
            let cause = OnlyNotOneCause {
                population: "P::objects".to_owned(),
                location: Some(ExpressionLocation::at(origin, &[2, 1])),
                enclosing_row: None,
            };
            let record = cause.undefined_record();
            assert_eq!(
                record.fields.get("row").map(String::as_str),
                Some(expected_row)
            );
            assert_eq!(
                record.fields.get("locus").map(String::as_str),
                Some(expected_locus)
            );
        }
    }

    fn wrong_anchor() -> ProtocolClauseSnapshot {
        ProtocolClauseSnapshot::WrongAnchor {
            required: "pre",
            supplied: "post",
        }
    }

    fn forbidden_pre_read() -> ProtocolClauseSnapshot {
        ProtocolClauseSnapshot::ForbiddenPreRead {
            read: "pre(p)".to_owned(),
        }
    }

    /// Clock causes retain typed data until the caller requests catalog fields.
    #[trace("FR-062-AC-6", "FR-096-AC-7")]
    #[test]
    fn clock_refusal_catalog_fields_preserve_typed_origin_and_allocation_size() {
        use fsl_semantics::model::object_environment::ReferenceOriginLocus;

        let origin = ClockOriginUnavailable {
            locus: Some(ReferenceOriginLocus::Parameter("holder".to_owned())),
        };
        assert_eq!(
            origin.locus,
            Some(ReferenceOriginLocus::Parameter("holder".to_owned()))
        );
        assert_eq!(
            origin.catalog_code(),
            CatalogCode::new("unknown_required_feature", "unsupported-feature")
        );
        assert_eq!(
            origin.catalog_fields(),
            Some(BTreeMap::from([
                ("reason", "clock-owner-population-authority".to_owned()),
                ("origin", "Parameter(\"holder\")".to_owned()),
            ]))
        );
        assert_eq!(
            ClockOriginUnavailable { locus: None }.catalog_fields(),
            Some(BTreeMap::from([(
                "reason",
                "clock-owner-population-authority".to_owned(),
            )]))
        );
    }

    /// TC-428 (FR-096-AC-7): each cause in FR-096's key table gives exactly
    /// the keys the table lists for it, valued from its own variant.
    #[trace("TC-428", "FR-096-AC-7")]
    #[test]
    fn catalog_fields_hold_exactly_the_keys_of_the_key_table() {
        fn keys(cause: &dyn CatalogCoded) -> Vec<(&'static str, String)> {
            cause
                .catalog_fields()
                .expect("a key-table row")
                .into_iter()
                .collect()
        }
        assert_eq!(
            keys(&wrong_anchor()),
            [
                ("required", "pre".to_owned()),
                ("supplied", "post".to_owned())
            ]
        );
        assert_eq!(keys(&forbidden_pre_read()), [("read", "pre(p)".to_owned())]);
        let absent = ModelQueryRefusal {
            cause: ModelRefusalCause::AbsentKey {
                binding: "pop-1".to_owned(),
                key: b"c9".to_vec(),
            },
            detail: String::new(),
        };
        assert_eq!(
            keys(&absent),
            [("binding", "pop-1".to_owned()), ("key", "c9".to_owned())]
        );
        let (bounds, storage) = crate::test_support::context();
        let identity = |key: &filament_exact::NodeKey| {
            crate::test_support::built(key.to_identity_text(&bounds, &storage))
                .as_str()
                .to_owned()
        };
        let required = identity(&crate::test_ids::node_key([0x11]));
        let supplied = identity(&crate::test_ids::node_key([0xAB]));
        let foreign = ModelQueryRefusal {
            cause: ModelRefusalCause::ForeignUniverse {
                actual: crate::test_ids::node_key([0xAB]),
                expected: crate::test_ids::universe_id([0x11]),
                required: required.clone(),
                supplied: supplied.clone(),
            },
            detail: String::new(),
        };
        assert_eq!(
            keys(&foreign),
            [("required", required), ("supplied", supplied)]
        );
        // A cause with no key-table row has no fields, not an empty map,
        // and builds no record.
        let mismatch = ModelQueryRefusal {
            cause: ModelRefusalCause::TypeMismatch,
            detail: String::new(),
        };
        assert_eq!(mismatch.catalog_fields(), None);
        assert_eq!(
            fsl_foundation::diagnostic::refusal_record(&mismatch, None),
            None
        );
    }

    /// TC-387 (FR-090-AC-6): each `WrongSnapshotCause` maps to
    /// `wrong_snapshot` with its own catalog cause tag, never through the
    /// native-v1 `Code`.
    #[trace("FR-090-AC-6", "TC-387")]
    #[test]
    fn protocol_clause_snapshot_catalog_code() {
        assert_eq!(
            wrong_anchor().catalog_code(),
            CatalogCode::new("wrong_snapshot", "wrong-anchor")
        );
        assert_eq!(
            forbidden_pre_read().catalog_code(),
            CatalogCode::new("wrong_snapshot", "forbidden-pre-read")
        );
    }

    /// TC-386 (FR-090-AC-5), steps 1 and 2: F `diagnostic`'s category map
    /// files every code the `ProtocolClause` snapshot cause and
    /// `ModelRefusal` return under `Category::Refusal`, except the
    /// incomplete-evidence codes, which it files under `Category::Incomplete`. The model-query
    /// causes come from `model::refusal`'s `exhaustive_samples`, which
    /// fails to compile when a cause variant is missing from it.
    #[trace("FR-090-AC-5", "TC-386")]
    #[test]
    fn family_refusal_codes_map_to_category_refusal() {
        for cause in [wrong_anchor(), forbidden_pre_read()] {
            let code = cause.catalog_code();
            assert_eq!(category_of(&code), Some(Category::Refusal), "{code}");
        }
        let samples = fsl_semantics::model::refusal::fixtures::exhaustive_samples();
        assert!(!samples.is_empty());
        for cause in samples {
            let code = cause.catalog_code();
            // The two incomplete-evidence codes are incomplete (FR-106,
            // ADR-012's admission table), as is a reached stage limit; every
            // other cause is a refusal.
            let expected = if [
                "incomplete_population",
                "unavailable_observation",
                "stage_limit_exceeded",
            ]
            .contains(&code.code())
            {
                Category::Incomplete
            } else {
                Category::Refusal
            };
            assert_eq!(category_of(&code), Some(expected), "{cause:?} -> {code}");
            // The catalog code is a native code spelling, and the cause tag
            // is the cause's own, except that a walk ceiling is a reached
            // stage limit on the edges walked.
            assert!(Code::from_code(code.code()).is_some(), "{code}");
            let tag = match cause {
                ModelRefusalCause::AncestorSteps { .. } | ModelRefusalCause::FamilySteps { .. } => {
                    "edge-count-exceeded"
                }
                _ => cause.as_str(),
            };
            assert_eq!(code.cause(), tag);
        }
    }

    /// TC-389 (FR-090-AC-8) step 4: the refusal S6a carries holds no
    /// native-v1 `Code`. The destructuring names every field and has no
    /// `..`, so a field added to `ModelQueryRefusal` fails to compile here;
    /// the field types are pinned by the annotations.
    #[trace("FR-090-AC-8", "TC-389")]
    #[test]
    fn model_query_refusal_carries_no_native_code() {
        let refusal = ModelRefusal {
            code: Code::CardinalityOutOfBound,
            cause: ModelRefusalCause::AboveMaximum {
                selected: 2,
                maximum: 1,
            },
            detail: "two members above a maximum of one".to_owned(),
        };
        let expected = refusal.catalog_code();
        let carried = ModelQueryRefusal::from(refusal);
        assert_eq!(carried.catalog_code(), expected);
        assert_eq!(carried.catalog_code().prefix(), Some("state-model"));
        assert_eq!(
            expected,
            CatalogCode::new("cardinality_out_of_bound", "above-maximum")
        );
        let ModelQueryRefusal { cause, detail } = carried;
        let _: ModelRefusalCause = cause;
        let _: String = detail;
    }
}

#[cfg(test)]
mod native_projection_tests;

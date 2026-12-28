// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1070: typed native profile admission and route selection.

pub use fsl_eval::execution::{
    NativePreparationBudget, NativePreparationFailure, NativePreparationLimit,
    NativePreparationLimits, NativePreparationNeeded,
};

/// Stable code for a native-profile admission refusal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeRefusalCode {
    /// A finite domain needs an explicit finite caller or model bound.
    RequiresExplicitBound,
    /// A construct has no implementation in native profile v1.
    Unsupported,
}

impl NativeRefusalCode {
    /// Stable wire/report spelling.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::RequiresExplicitBound => "requires-explicit-bound",
            Self::Unsupported => "unsupported",
        }
    }
}

/// Construct category named by a native admission refusal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum NativeUnsupportedConstruct {
    /// A binary32 field or parameter.
    Binary32,
    /// Rational values.
    Rational,
    /// An integer without a proven finite interval.
    UnboundedInteger,
    /// A value domain with no proven finite identity universe.
    UnboundedValueDomain,
    /// Text values.
    Text,
    /// Composite, record, or union values.
    CompositeValue,
    /// Sequence values.
    Sequence,
    /// Set values.
    Set,
    /// Map values.
    Map,
    /// Dynamic relationship extent.
    RelationshipExtent,
    /// Dynamic operation/function call.
    DynamicCall,
    /// An operation with a result value.
    OperationResult,
    /// Operation declaration or operation contract outside the profile.
    Operation,
    /// State constraint clause outside the profile.
    ConstraintClause,
    /// Random or probabilistic effects.
    ProbabilisticEffect,
    /// Expression outside the profile grammar.
    Expression,
    /// Value shape outside the named scalar categories.
    ValueShape,
    /// Operation frame outside the profile.
    Frame,
    /// Temporal or liveness request feature outside the profile.
    TemporalRequest,
    /// Reduction outside the profile.
    ReductionRequest,
    /// Fingerprint request member.
    FingerprintRequest,
    /// Spill request member.
    SpillRequest,
}

impl NativeUnsupportedConstruct {
    /// Stable profile spelling for diagnostics and tests.
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Binary32 => "binary32",
            Self::Rational => "rational",
            Self::UnboundedInteger => "unbounded-integer",
            Self::UnboundedValueDomain => "unbounded-value-domain",
            Self::Text => "text",
            Self::CompositeValue => "composite-record-union",
            Self::Sequence => "sequence",
            Self::Set => "set",
            Self::Map => "map",
            Self::RelationshipExtent => "relationship-extent",
            Self::DynamicCall => "dynamic-call",
            Self::OperationResult => "operation-result",
            Self::Operation => "operation",
            Self::ConstraintClause => "constraint-clause",
            Self::ProbabilisticEffect => "random-probabilistic-effect",
            Self::Expression => "expression-outside-grammar",
            Self::ValueShape => "value-shape-outside-profile",
            Self::Frame => "frame-outside-profile",
            Self::TemporalRequest => "temporal-request",
            Self::ReductionRequest => "reduction-request",
            Self::FingerprintRequest => "fingerprint-request",
            Self::SpillRequest => "spill-request",
        }
    }
}

/// Source location for a stable native refusal.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativeRefusalLocus {
    /// Exact checked exporter locus, including declaration, child identity,
    /// artifact and coordinates where the checked input retained them.
    Checked(fsl_eval::simulation::NativeSourceLocus),
    /// Request-only feature that has no authored source node.
    RequestMember {
        /// Stable request path such as `request.fingerprint`.
        path: String,
    },
}

/// Stable, source-located refusal from direct native preparation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct NativePreparationRefusal {
    /// Typed refusal code.
    pub code: NativeRefusalCode,
    /// The exact unsupported construct category.
    pub construct: NativeUnsupportedConstruct,
    /// The checked occurrence or request-member path that caused refusal.
    pub locus: NativeRefusalLocus,
}

/// Result of complete native-profile selection and preparation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum NativePreparationRoute {
    /// The request is outside native routing or has no finite packed layout.
    Reference,
    /// A checked construct is outside the native profile; retain its typed
    /// stable refusal and exact checked source locus for the API caller.
    ReferenceRefused(NativePreparationRefusal),
    /// The kernel was fully prepared and installed on the system.
    Native,
}

impl NativePreparationRefusal {
    /// Preserve the checked exporter’s typed refusal family and exact source
    /// locus at the public native preparation boundary.
    #[must_use]
    pub fn from_export(
        kind: fsl_eval::simulation::NativeIrUnsupported,
        locus: fsl_eval::simulation::NativeSourceLocus,
    ) -> Self {
        use fsl_eval::simulation::NativeIrUnsupported as Source;

        let code = if matches!(kind, Source::RequiresExplicitBound) {
            NativeRefusalCode::RequiresExplicitBound
        } else {
            NativeRefusalCode::Unsupported
        };
        let construct = match kind {
            Source::RequiresExplicitBound => NativeUnsupportedConstruct::UnboundedValueDomain,
            Source::Binary32 => NativeUnsupportedConstruct::Binary32,
            Source::Rational => NativeUnsupportedConstruct::Rational,
            Source::Text => NativeUnsupportedConstruct::Text,
            Source::CompositeValue => NativeUnsupportedConstruct::CompositeValue,
            Source::Sequence => NativeUnsupportedConstruct::Sequence,
            Source::Set => NativeUnsupportedConstruct::Set,
            Source::Map => NativeUnsupportedConstruct::Map,
            Source::RelationshipExtent => NativeUnsupportedConstruct::RelationshipExtent,
            Source::DynamicCall => NativeUnsupportedConstruct::DynamicCall,
            Source::OperationResult => NativeUnsupportedConstruct::OperationResult,
            Source::ProbabilisticEffect => NativeUnsupportedConstruct::ProbabilisticEffect,
            Source::ValueShape => NativeUnsupportedConstruct::ValueShape,
            Source::Expression => NativeUnsupportedConstruct::Expression,
            Source::Operation => NativeUnsupportedConstruct::Operation,
            Source::ConstraintClause => NativeUnsupportedConstruct::ConstraintClause,
            Source::Frame => NativeUnsupportedConstruct::Frame,
        };
        Self {
            code,
            construct,
            locus: NativeRefusalLocus::Checked(locus),
        }
    }

    /// Create a stable request-member refusal with no source-authored node.
    #[must_use]
    pub fn request_member(construct: NativeUnsupportedConstruct, path: impl Into<String>) -> Self {
        Self {
            code: NativeRefusalCode::Unsupported,
            construct,
            locus: NativeRefusalLocus::RequestMember { path: path.into() },
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::{Cancel, CancelCause, Needed};
    use fsl_eval::simulation::{NativeIrNodeIdentity, NativeSourceLocus};
    use fsl_foundation::stop_record::{StopCause, StopUnit};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1070-AC-6")]
    fn work_visits_charge_before_the_denied_node() {
        let cancel = Cancel::new();
        let mut budget = NativePreparationBudget::new(
            NativePreparationLimits {
                compile_work_units: 1,
                code_bytes: 8,
            },
            &cancel,
        );
        assert_eq!(budget.visit(), Ok(()));
        assert_eq!(budget.work_units(), 1);
        let stop = budget.visit().unwrap_err().stop_record();
        assert_eq!(stop.cause, StopCause::SearchLimit);
        assert_eq!(stop.setting, Some("model_check.native_prepare_work_units"));
        assert_eq!(stop.bound, Some(1));
        assert_eq!(
            stop.needed.map(|needed| (needed.amount, needed.unit)),
            Some((Needed::AtLeast(2), StopUnit::Count))
        );
        assert_eq!(budget.work_units(), 1);
    }

    #[test]
    #[trace("FR-1070-AC-7")]
    fn code_bytes_are_reserved_before_the_generated_chunk() {
        let cancel = Cancel::new();
        let mut budget = NativePreparationBudget::new(
            NativePreparationLimits {
                compile_work_units: 8,
                code_bytes: 4,
            },
            &cancel,
        );
        assert_eq!(budget.retain_code(4), Ok(()));
        let stop = budget.retain_code(1).unwrap_err().stop_record();
        assert_eq!(stop.cause, StopCause::StorageLimit);
        assert_eq!(stop.setting, Some("model_check.native_prepare_code_bytes"));
        assert_eq!(stop.bound, Some(4));
        assert_eq!(
            stop.needed.map(|needed| (needed.amount, needed.unit)),
            Some((Needed::AtLeast(5), StopUnit::Bytes))
        );
        assert_eq!(budget.code_bytes(), 4);
    }

    #[test]
    #[trace("FR-1070-AC-8")]
    fn cancellation_stops_preparation_before_a_charge() {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let mut budget = NativePreparationBudget::new(NativePreparationLimits::default(), &cancel);
        assert_eq!(
            budget.visit(),
            Err(NativePreparationFailure::Cancelled(CancelCause::Requested))
        );
        assert_eq!(budget.work_units(), 0);
        let stop = NativePreparationFailure::Cancelled(CancelCause::Requested).stop_record();
        assert_eq!(stop.cause, StopCause::Cancelled);
        assert_eq!(stop.setting, None);
    }

    #[test]
    #[trace("FR-1070-AC-6")]
    fn neutral_compiler_meter_preserves_the_typed_native_limit() {
        let cancel = Cancel::new();
        let mut budget = NativePreparationBudget::new(
            NativePreparationLimits {
                compile_work_units: 0,
                code_bytes: 0,
            },
            &cancel,
        );
        assert_eq!(
            fsl_eval::simulation::NativeKernelPreparationMeter::visit(&mut budget),
            Err(fsl_eval::simulation::NativeKernelPreparationStopped)
        );
        assert_eq!(
            budget.last_failure(),
            Some(NativePreparationFailure::Limit {
                limit: NativePreparationLimit::CompileWorkUnits,
                bound: 0,
                needed: NativePreparationNeeded::AtLeast(1),
            })
        );
    }

    #[test]
    #[trace("FR-1070-AC-5")]
    fn every_export_refusal_family_has_a_stable_public_code_and_source_locus() {
        use fsl_eval::simulation::NativeIrUnsupported as Source;

        let declaration = filament_checked::key::DeclarationKey {
            package: "test/native-profile".to_owned(),
            node: "ix://test/native-profile/Counter".to_owned(),
        };
        let source_locus = NativeSourceLocus {
            declaration: declaration.clone(),
            node: NativeIrNodeIdentity::Declaration(declaration.clone()),
            artifact_id: Some("model.native".to_owned()),
            coordinates: None,
        };
        let cases = [
            (
                Source::RequiresExplicitBound,
                NativeRefusalCode::RequiresExplicitBound,
                "unbounded-value-domain",
            ),
            (Source::Binary32, NativeRefusalCode::Unsupported, "binary32"),
            (Source::Rational, NativeRefusalCode::Unsupported, "rational"),
            (Source::Text, NativeRefusalCode::Unsupported, "text"),
            (
                Source::CompositeValue,
                NativeRefusalCode::Unsupported,
                "composite-record-union",
            ),
            (Source::Sequence, NativeRefusalCode::Unsupported, "sequence"),
            (Source::Set, NativeRefusalCode::Unsupported, "set"),
            (Source::Map, NativeRefusalCode::Unsupported, "map"),
            (
                Source::RelationshipExtent,
                NativeRefusalCode::Unsupported,
                "relationship-extent",
            ),
            (
                Source::DynamicCall,
                NativeRefusalCode::Unsupported,
                "dynamic-call",
            ),
            (
                Source::OperationResult,
                NativeRefusalCode::Unsupported,
                "operation-result",
            ),
            (
                Source::ProbabilisticEffect,
                NativeRefusalCode::Unsupported,
                "random-probabilistic-effect",
            ),
            (
                Source::ValueShape,
                NativeRefusalCode::Unsupported,
                "value-shape-outside-profile",
            ),
            (
                Source::Expression,
                NativeRefusalCode::Unsupported,
                "expression-outside-grammar",
            ),
            (
                Source::Operation,
                NativeRefusalCode::Unsupported,
                "operation",
            ),
            (
                Source::ConstraintClause,
                NativeRefusalCode::Unsupported,
                "constraint-clause",
            ),
            (
                Source::Frame,
                NativeRefusalCode::Unsupported,
                "frame-outside-profile",
            ),
        ];

        for (kind, code, construct) in cases {
            let refusal = NativePreparationRefusal::from_export(kind, source_locus.clone());
            assert_eq!(refusal.code, code, "{kind:?}");
            assert_eq!(refusal.construct.as_str(), construct, "{kind:?}");
            assert_eq!(
                refusal.locus,
                NativeRefusalLocus::Checked(source_locus.clone()),
                "{kind:?} preserves its source-authenticated locus"
            );
        }
        for (construct, path) in [
            (
                NativeUnsupportedConstruct::TemporalRequest,
                "request.temporal_clock_selections",
            ),
            (
                NativeUnsupportedConstruct::ReductionRequest,
                "request.reductions",
            ),
            (
                NativeUnsupportedConstruct::FingerprintRequest,
                "request.fingerprint",
            ),
            (
                NativeUnsupportedConstruct::SpillRequest,
                "request.spill_memory_ceiling_bytes",
            ),
        ] {
            let refusal = NativePreparationRefusal::request_member(construct, path);
            assert_eq!(refusal.code, NativeRefusalCode::Unsupported);
            assert_eq!(refusal.construct, construct);
            assert_eq!(
                refusal.locus,
                NativeRefusalLocus::RequestMember {
                    path: path.to_owned()
                }
            );
        }
    }
}

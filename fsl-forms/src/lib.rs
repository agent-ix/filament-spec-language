// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(not(test), deny(unreachable_pub))]
//! S2: parsed semantic forms, produced from a lossless CST with no error or
//! recovery node (ADR-011 §2.1 E2; ADR-012 §3, §4.3).
//!
//! This crate is the `forms` core (ADR-011 §6.1 layer 2) — the closed,
//! family-keyed dispatch entry table over the closed leading-token-kind
//! enum, and the shared parsed-form contract — and one form builder per
//! declaration family (`value`, `temporal_clause`, `protocol_clause`,
//! `hybrid_declaration`, `state_model` and the rest).
//!
//! The `Expression` arena, its `ExprNode` enum and their sibling
//! parsed-form types are defined exactly once, in `syntax`, and re-exported
//! at this crate's top level.
//!
//! ## Layering
//!
//! `fsl-forms` is layer 2 (ADR-011 §6.1), which depends on layer 1
//! (`fsl-cst`), F (`fsl-foundation`), K (`filament-exact`) and the shared
//! walker leaf W (`filament-walk`), and on nothing else. It carries kernel types directly as parsed-form payloads
//! (ADR-013 OQ-A): `IntegerLiteral`, the kernel's canonical decimal spelling, for an integer literal and
//! `filament_exact::CollectionKind` for a collection kind, both in an
//! [`ExprNode`] and in a [`TypeForm`]'s collection head. A parsed form
//! holds no `ValueType` and no `NodeKey` (FR-091-AC-11): [`ExprNode`]'s
//! `AllInstances`, `Lookup` and `Convert` variants, and
//! [`FunctionDeclaration`]'s `parameters`/`result`, each carry a
//! [`TypeForm`], resolved to the kernel `ValueType` only at check (E3,
//! ADR-013 O-14/C-26). See `syntax::TypeForm`'s own doc.

mod abstraction_declaration;
mod clause_text;
mod composition_declaration;
/// FR-710's model-unit parsing seam, which wraps layer-1 source and token
/// evidence without re-exporting any `fsl-cst` types.
pub mod cst;
mod dispatch;
mod extension_declaration;
mod guarantee_declaration;
mod hybrid_declaration;
mod hyper_clause;
mod induction_declaration;
mod object_declaration;
mod probabilistic;
mod protocol_clause;
mod protocol_control;
mod refinement;
mod spans;
mod state_graph;
mod state_model;
mod sum_case;
mod syntax;
mod synthesis_verify;
mod task_set;

/// Fixed source-form fixtures for downstream native qualification.
#[cfg(any(test, feature = "test-support"))]
pub mod test_support;

/// FR-286: the typed refusal pairs produced by forms validation.
pub const CATALOG_PAIRS: &[fsl_foundation::diagnostic::CatalogCode] = &[
    fsl_foundation::diagnostic::CatalogCode::new("ill_typed", "operator-ineligible"),
    fsl_foundation::diagnostic::CatalogCode::new("unsupported_construct", "expression-form"),
];
mod temporal_clause;
mod terminal_declaration;
mod time_model;
mod value;

pub use abstraction_declaration::{
    AbstractionBindingForm, AbstractionDeclarationForm, ConstructorForm, FieldBindingForm,
    FieldSelectorForm, FrameBindingForm, ObjectBindingForm, OutcomeBindingsForm, OutcomeForm,
    ParameterBindingForm, PopulationBindingForm, RelationshipBindingForm, RelationshipSelectorForm,
    RelationshipSelectorKind, RustSpelling, ValueViewForm, ValueViewMemberForm,
};
pub use clause_text::{
    parse_clause_form, parse_clause_text, parse_type_text, ClauseTextRefusal, CLAUSE_TEXT_OFFSET,
};
pub use composition_declaration::{
    ComponentClauseForm, CompositionComponentForm, CompositionDeclarationForm,
    CompositionGuaranteeForm, CompositionMemberForm, CompositionPremiseForm, CompositionRuleForm,
    CompositionSuppliesForm,
};
pub use dispatch::{
    build_unit, build_unit_with_protocol_results, leading_keywords, ConstructKind, FormsCause,
    FormsRefusal, LeadingTokenKind, ParsedForm, ParsedUnit, ProtocolFormsRefusal,
};
pub use guarantee_declaration::{
    GuaranteeDeclarationForm, GuaranteeEnvironmentForm, GuaranteeInitialForm, GuaranteeMeasureForm,
    GuaranteeMemberForm, GuaranteeProgressForm, GuaranteeSuppliesForm,
};
pub use hyper_clause::{
    AlignSkipForm, ExecutionBindingForm, HyperBehavioursForm, HyperFiniteForm, ModelRelationForm,
    QuantifierForm, QuantifierKind, TraceDomainForm,
};
pub use induction_declaration::{
    InductionDeclarationForm, InductionMemberForm, InductionMemberKind,
};
pub use protocol_control::{
    AwaitForm, ChannelForm, ChannelOrdering, FenceForm, JoinPolicy, LoopProofForm, Outstanding,
    ParallelForm, ProtocolMemberForm, RepeatForm, SchedulingForm, TerminalForm,
};
pub use refinement::{
    AbstractSideForm, ArgumentForm, FairnessRowForm, FairnessSide, FieldRowForm,
    HistoryLiteralForm, HistoryRowForm, HistoryUpdateForm, ObjectRowForm, PopulationRowForm,
    RefinementForm, RefinementRowForm, StepClassKeyword, StepRowForm, StepSourceForm,
    StepTargetForm,
};
pub use spans::{DeclarationSpans, ExpressionSpans, SpanId, SpanRefusal, SpansMismatch};
pub use syntax::{
    Accumulation, ActivationForm, AggregateAtomForm, AggregateComparison, AggregateKindForm,
    AggregateTermForm, AliasForm, AnchorForm, AnchorSegment, AnchorSite, ArmForm, ArrivalForm,
    AttemptForm, BinaryOperator, BinderForm, BinderKind, BinderQuery, BoundOp, BuiltinType,
    CaptureForm, CaseForm, CheckForm, ChoiceCaseForm, ChoiceForm, ClauseKind, ClockBoundForm,
    ClockForm, CompensationAttempts, CompensationCommit, CompensationForm, CompensationRecover,
    CompensationRetry, ConfidenceItemForm, ConfidenceKey, CriticalityForm, DecimalSpellingKind,
    DeclarationForm, DeclarationKind, DeclaredClauseKind, DeclaredName, DelayDistributionForm,
    DelayForm, DimensionEquivalenceForm, DimensionForm, DimensionTermForm, EnumForm,
    EnumMemberForm, EquationForm, EventForm, ExactNumberForm, ExactNumberKind, ExactValueForm,
    ExactValueKind, ExpectedQuantity, ExprId, ExprNode, ExprRef, Expression, ExpressionBuilder,
    ExpressionForm, ExtensionClauseForm, ExtensionForm, FairnessConstraintForm, FieldInitializer,
    FractionForm, FrameEntryForm, FunctionDeclaration, HorizonForm, HybridForm, HybridInitialForm,
    HybridModeForm, InitialEntryForm, IntegerLiteral, IntervalForm, IntervalUpper, MeasureForm,
    MeasureWindowForm, ModeSwitchForm, NameForm, ObjectFieldForm, ObjectForm, ObjectMemberForm,
    ObjectOperationForm, ObjectPopulationForm, OperationBodyForm, OperatorInterval, ParameterForm,
    PastWindowForm, PolicyForm, PopulationBoundForm, PopulationForm, PriorityForm,
    ProbabilisticBody, ProbabilisticForm, ProtocolBodyForm, ProtocolConstructForm,
    ProtocolConstructKind, ProtocolDeclarationForm, ProtocolNodeDeclaration,
    QuantifiedClockBoundForm, QuantityForm, RandomForm, RatioNumberForm, RatioNumberKind,
    RatioTermForm, RecordFieldForm, RecordForm, RedefinesForm, RelatedForm, RelationshipForm,
    ReleaseForm, ReplicatedRoleForm, RequirementForm, ResponseForm, RewardForm, RoleForm,
    RoleLifetime, SchedulableForm, SchedulerForm, ScopeEntry, ScopeId, ScopeName, ScopedAnchorForm,
    ShapeChanged, SignedQuantityForm, Spellings, StateClauseForm, StateGraphClaimForm,
    StateGraphClaimKind, StateGraphPredicateForm, StepLabelForm, StringLiteral,
    SynthesisDirectionForm, SynthesisForm, SynthesisObjectiveForm, TaskForm, TasksetForm,
    TemporalClauseForm, TemporalFormulaForm, TemporalNodeForm, TemporalOperatorForm,
    TemporalOperatorUse, TermOperator, TerminalDeclarationForm, TerminalDeclarationKind,
    TimeInvariantBoundForm, TimeInvariantForm, TimeSourceForm, TimeSourceSyntax, TimedIntervalForm,
    TimedUpper, TransitionForm, TreeRefusal, TupleForm, TypeForm, TypeFormHead, UnionForm,
    UnionMemberForm, UnitForm, UnitTermForm, UrgentForm, UrgentTarget, UsingAlias,
    VerificationPlanForm, VerificationStepForm, WeightedDelayForm, WeightedValueForm,
    WeightingForm, WorkloadForm, WorkloadWeightForm,
};

/// Each explicit heap stack S2 and the form traits keep grows by at most a
/// constant per CST node S1 already charged (ADR-030 D-1 item 3).
#[cfg(test)]
mod stack_charge_tests {
    use super::syntax::stack_peak::take;
    use super::{build_unit, DeclarationForm, ParsedUnit};
    use fsl_foundation::SourceIdentity;
    use ix_trace_rs::trace;

    /// The parenthesized collection operand keeps generic `only` distinct
    /// from the existing population form and preserves its actual binder.
    #[trace("TC-3084", "FR-1040-AC-11")]
    #[test]
    fn collection_only_retains_its_binder_in_the_expression_form() {
        use super::syntax::BinderQuery;
        use super::{DeclarationForm, ExprNode};

        let (unit, _) =
            build("function f using v(s: Boolean): Boolean pure { only(item in (s): item) }");
        let DeclarationForm::Function(function) = unit.forms()[0].form() else {
            panic!("a function form");
        };
        assert!(
            matches!(
                function.body.root_node(),
                ExprNode::Query {
                    query: BinderQuery::Only,
                    binder,
                    ..
                } if binder == "item"
            ),
            "parsed Only expression: {:?}",
            function.body.root_node()
        );
    }

    const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        model Config = \"example/config-version\";\n";

    /// Build `declarations` under S1 limits raised to fit them, returning
    /// the unit and the CST node count S1 charged.
    fn build(declarations: &str) -> (ParsedUnit, usize) {
        let text = format!("{HEADER}{declarations}\n");
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            SourceIdentity::new("a", "u"),
            "unit.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default()
                .with_source_bytes(usize::MAX)
                .with_tokens(usize::MAX)
                .with_nodes(usize::MAX),
        )
        .expect("S1 reads the unit");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let nodes = parsed.cst().nodes().len();
        (build_unit(&parsed).expect("S2 builds the unit"), nodes)
    }

    fn assert_charged(stack: &'static str, nodes: usize) {
        let peak = take(stack);
        assert!(peak > 0, "{stack} was not used");
        assert!(
            peak <= nodes,
            "{stack} peaked at {peak} for {nodes} CST nodes"
        );
    }

    /// The expression mapping stack and the expression `Debug` walk, on a
    /// 100,000-deep body.
    #[trace("TC-724", "FR-257-AC-1")]
    #[test]
    fn expression_stacks_grow_within_the_node_charge() {
        let (unit, nodes) = build(&format!(
            "function f using v(a: Boolean): Boolean pure {{ {}a }}",
            "not ".repeat(100_000)
        ));
        let DeclarationForm::Function(function) = unit.forms()[0].form() else {
            panic!("a function form");
        };
        assert!(!format!("{:?}", function.body).is_empty());
        assert_charged("expression", nodes);
        assert_charged("expression_debug", nodes);
    }

    /// The type-form build stack and the `TypeForm` clone, compare and
    /// `Debug` walks, on a 100,000-deep parameter type.
    #[trace("TC-724", "FR-257-AC-1")]
    #[test]
    fn type_form_stacks_grow_within_the_node_charge() {
        let (unit, nodes) = build(&format!(
            "function f using v(p: {}Boolean{}): Boolean pure {{ true }}",
            "Option<".repeat(100_000),
            ">".repeat(100_000)
        ));
        let DeclarationForm::Function(function) = unit.forms()[0].form() else {
            panic!("a function form");
        };
        let parameter = &function.parameters[0].1;
        let copy = parameter.clone();
        assert_eq!(&copy, parameter);
        assert!(!format!("{copy:?}").is_empty());
        for stack in [
            "type_form",
            "type_form_clone",
            "type_form_clone_built",
            "type_form_compare",
            "type_form_format",
        ] {
            assert_charged(stack, nodes);
        }
    }

    /// The control-anchor walk's stack, on a 10,000-deep `repeat` chain.
    #[trace("TC-724", "FR-257-AC-2")]
    #[test]
    fn the_control_anchor_stack_grows_within_the_node_charge() {
        let depth = 10_000;
        let mut chain = String::new();
        for level in 0..depth {
            chain.push_str(&format!(
                "repeat L{level} by R visible (true) max 2 invariant {{ true }} variant {{ 1 }} \
                 while {{ false }} sequence B{level} {{ }} exhausted sequence E{level} {{ "
            ));
        }
        chain.push_str(&"} ".repeat(depth));
        let (_, nodes) = build(&format!(
            "protocol P using v over (input: Config::ConfigVersion) on origin {{\n\
             role R on Config::ConfigVersion;\n\
             run sequence Main {{ {chain} }}\n\
             finish End as (outcome: Boolean) {{ true }};\n\
             }}"
        ));
        assert_charged("control_anchors", nodes);
    }
}

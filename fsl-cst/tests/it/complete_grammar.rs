// SPDX-License-Identifier: AGPL-3.0-or-later
//! The complete-V1 `Production` inventory against the accepted EBNF grammar.
use std::collections::BTreeSet;

use fsl_cst::{
    CompleteCause, CompleteCode, CstElement, ExtensionForms, ExtensionProduction, HostCause,
    ParsedSource, Production, SyntaxLimits, TokenClass,
};
use fsl_foundation::{SourceIdentity, Span};
use ix_trace_rs::trace;

// Independently transcribed from the accepted complete-V1 grammar, including
// FSL-local forms with owning criteria. This must not be generated from the
// implementation grammar: an omitted implementation variant must make this
// test fail to compile or compare unequal.
const ACCEPTED_PRODUCTIONS: &[Production] = &[
    Production::CompleteUnit,
    Production::ModelUnit,
    Production::DomainDeclaration,
    Production::DomainObject,
    Production::DomainRecordDeclaration,
    Production::DomainField,
    Production::DomainRelationship,
    Production::DomainMultiplicity,
    Production::DomainPopulation,
    Production::DomainOperation,
    Production::DomainContract,
    Production::DomainInvariant,
    Production::MapDeclaration,
    Production::EventDeclaration,
    Production::MachineDeclaration,
    Production::TransitionDeclaration,
    Production::ProcessDeclaration,
    Production::StepDeclaration,
    Production::StoreDeclaration,
    Production::NamespaceDeclaration,
    Production::InterfaceDeclaration,
    Production::PartDeclaration,
    Production::PortDeclaration,
    Production::ConnectionDeclaration,
    Production::AllocationDeclaration,
    Production::Header,
    Production::Profile,
    Production::ImportDeclaration,
    Production::Model,
    Production::Declaration,
    Production::TypeReference,
    Production::QualifiedName,
    Production::ModelName,
    Production::TypeName,
    Production::OperationName,
    Production::ParameterType,
    Production::RoundingMode,
    Production::TextProfile,
    Production::DimensionDeclaration,
    Production::DimensionTerm,
    Production::UnitExpression,
    Production::DimensionEquivalence,
    Production::RatioTerm,
    Production::UnitDeclaration,
    Production::EnumDeclaration,
    Production::EnumMember,
    Production::RecordDeclaration,
    Production::Field,
    Production::TupleDeclaration,
    Production::UnionDeclaration,
    Production::UnionMember,
    Production::AliasDeclaration,
    Production::FunctionDeclaration,
    Production::Predicate,
    Production::Parameter,
    Production::OperationParameter,
    Production::StateClause,
    Production::OperationBody,
    Production::PopulationBound,
    Production::ObjectDeclaration,
    Production::ObjectPopulation,
    Production::ObjectOperation,
    Production::FrameClause,
    Production::FieldTarget,
    Production::DeleteTarget,
    Production::PopulationName,
    Production::Block,
    Production::Expression,
    Production::Implication,
    Production::Disjunction,
    Production::Conjunction,
    Production::Comparison,
    Production::Sum,
    Production::Product,
    Production::Unary,
    Production::Postfix,
    Production::Primary,
    Production::CaseExpression,
    Production::CaseArm,
    Production::CaseBinder,
    Production::ScrutineeExpression,
    Production::ScrutineeImplication,
    Production::ScrutineeDisjunction,
    Production::ScrutineeConjunction,
    Production::ScrutineeComparison,
    Production::ScrutineeSum,
    Production::ScrutineeProduct,
    Production::ScrutineeUnary,
    Production::ScrutineePostfix,
    Production::ScrutineePrimary,
    Production::ExactNumber,
    Production::FloatValue,
    Production::Hex32,
    Production::Hex64,
    Production::HexDigit,
    Production::EnumValue,
    Production::CollectionValue,
    Production::MapValue,
    Production::MapEntry,
    Production::RecordValue,
    Production::FieldValue,
    Production::TupleValue,
    Production::ReferenceLiteral,
    Production::CollectionCall,
    Production::PopulationCall,
    Production::PopulationBinder,
    Production::SignedInteger,
    Production::TemporalClause,
    Production::Activation,
    Production::Capture,
    Production::Fairness,
    Production::Interval,
    Production::DeliveryInterval,
    Production::TimedInterval,
    Production::TimeDeclaration,
    Production::TimeInvariant,
    Production::ClockBound,
    Production::QuantifiedClockBound,
    Production::UrgentDeclaration,
    Production::TasksetDeclaration,
    Production::Task,
    Production::SignedQuantity,
    Production::SchedulableDeclaration,
    Production::ResponseDeclaration,
    Production::ReleaseDeclaration,
    Production::ModeSwitchDeclaration,
    Production::TemporalExpression,
    Production::TemporalImplication,
    Production::TemporalDisjunction,
    Production::TemporalConjunction,
    Production::TemporalRelation,
    Production::TemporalUnary,
    Production::TemporalPrimary,
    Production::AggregateAtom,
    Production::AggregateTerm,
    Production::AggregateKind,
    Production::PastWindow,
    Production::TerminalDeclaration,
    Production::RandomDeclaration,
    Production::WeightedValue,
    Production::RewardDeclaration,
    Production::DelayDeclaration,
    Production::DelayDistribution,
    Production::WeightedDelay,
    Production::WorkloadDeclaration,
    Production::WorkloadWeight,
    Production::ProbabilisticClause,
    Production::SchedulerClause,
    Production::FairnessItem,
    Production::Confidence,
    Production::ConfidenceItem,
    Production::ProbabilisticForm,
    Production::Event,
    Production::Measure,
    Production::Fraction,
    Production::Weighting,
    Production::Horizon,
    Production::ExactValue,
    Production::QuantityLiteral,
    Production::StateGraphClaim,
    Production::StateGraphBody,
    Production::StateGraphPredicate,
    Production::StateGraphImplication,
    Production::StateGraphDisjunction,
    Production::StateGraphConjunction,
    Production::StateGraphRelation,
    Production::StateGraphUnary,
    Production::ProtocolClause,
    Production::Role,
    Production::RoleLifetime,
    Production::Relationship,
    Production::Channel,
    Production::Ordering,
    Production::DeliveryPolicy,
    Production::Capacity,
    Production::OverflowPolicy,
    Production::ProtocolRequirement,
    Production::NodeReference,
    Production::Compensation,
    Production::ProtocolTerminal,
    Production::ProtocolScheduling,
    Production::MemoryClause,
    Production::MemoryOrder,
    Production::FenceOrder,
    Production::Fence,
    Production::Refinement,
    Production::PopulationRow,
    Production::ObjectRow,
    Production::FieldRow,
    Production::HistoryRow,
    Production::HistoryUpdate,
    Production::HistoryLiteral,
    Production::FairnessRow,
    Production::StepRow,
    Production::StepSource,
    Production::StepTarget,
    Production::StepArgument,
    Production::Control,
    Production::Sequence,
    Production::Visibility,
    Production::Choice,
    Production::Case,
    Production::Parallel,
    Production::JoinPolicy,
    Production::Branch,
    Production::Repetition,
    Production::AwaitControl,
    Production::Related,
    Production::EventNode,
    Production::Check,
    Production::Commit,
    Production::Finish,
    Production::RelationClause,
    Production::ExecutionBinding,
    Production::HyperClause,
    Production::TraceDomain,
    Production::BehavioursDomain,
    Production::Quantifier,
    Production::AlignSkip,
    Production::MatchBlock,
    Production::StepLabel,
    Production::IndexedRead,
    Production::HyperExpression,
    Production::HyperImplication,
    Production::HyperDisjunction,
    Production::HyperConjunction,
    Production::HyperComparison,
    Production::HyperSum,
    Production::HyperProduct,
    Production::HyperUnary,
    Production::HyperPostfix,
    Production::HyperPrimary,
    Production::HybridDeclaration,
    Production::HybridInitial,
    Production::InitialEntry,
    Production::HybridMode,
    Production::Equation,
    Production::SynthesisDeclaration,
    Production::StepSumObjective,
    Production::VerificationPlan,
    Production::VerificationStep,
    Production::AbstractionDeclaration,
    Production::ObjectBinding,
    Production::BindingConstructor,
    Production::FieldBinding,
    Production::BindingGetter,
    Production::BindingConversion,
    Production::PopulationBinding,
    Production::RelationshipBinding,
    Production::RelationshipSelector,
    Production::FrameBinding,
    Production::ParameterBinding,
    Production::ValueView,
    Production::ValueViewMember,
    Production::ResultView,
    Production::BindingOutcomes,
    Production::BindingOutcome,
    Production::BindingTypeArguments,
    Production::BindingEffects,
    Production::BindingExecutor,
    Production::GuaranteeDeclaration,
    Production::GuaranteeInitial,
    Production::GuaranteeProgress,
    Production::GuaranteeEnvironment,
    Production::InductionDeclaration,
    Production::InductionMember,
    Production::CompositionDeclaration,
    Production::CompositionComponent,
    Production::CompositionGuarantee,
    Production::CompositionRely,
    Production::CompositionDepends,
    Production::CompositionSupplies,
    Production::ExtensionDeclaration,
];

fn source(declarations: &str) -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\nprofile Complete = \"filament.value.complete/v1\";\n{declarations}"
    )
}

fn parse(id: &str, text: &str) -> ParsedSource {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity {
            authority: "test".into(),
            identity: format!("test:{id}"),
        },
        format!("{id}.native"),
        text.as_bytes(),
        SyntaxLimits::default(),
    )
    .unwrap()
}

fn significant_tokens(parsed: &ParsedSource) -> Vec<Vec<u8>> {
    parsed
        .cst()
        .tokens()
        .iter()
        .filter(|token| token.class() == TokenClass::Token)
        .map(|token| token.spelling().to_vec())
        .collect()
}

#[derive(Debug, Eq, PartialEq)]
struct ProductionTree {
    production: Production,
    children: Vec<ProductionChild>,
}

#[derive(Debug, Eq, PartialEq)]
enum ProductionChild {
    Token,
    Node(ProductionTree),
}

fn production_tree(parsed: &ParsedSource) -> ProductionTree {
    fn visit(parsed: &ParsedSource, node: &fsl_cst::CstNode) -> ProductionTree {
        let children = node
            .children()
            .iter()
            .filter_map(|child| match child {
                CstElement::Token(index)
                    if parsed.cst().tokens()[*index].class() == TokenClass::Token =>
                {
                    Some(ProductionChild::Token)
                }
                CstElement::Token(_) => None,
                CstElement::Node(index) => Some(ProductionChild::Node(visit(
                    parsed,
                    &parsed.cst().nodes()[*index],
                ))),
            })
            .collect();
        ProductionTree {
            production: node.production(),
            children,
        }
    }

    visit(parsed, parsed.cst().root())
}

#[path = "../support/complete_grammar_corpus.rs"]
mod complete_grammar_corpus;
use complete_grammar_corpus::corpus;

#[trace(
    "FSpec-TC-180",
    "FSpec-FR-339-AC-2",
    "FR-003-AC-14",
    "FR-600-AC-1",
    "FR-569-AC-1"
)]
#[test]
fn every_named_production_has_positive_vectors_and_exact_boundaries() {
    assert_eq!(Production::all(), ACCEPTED_PRODUCTIONS);
    let mut productions = BTreeSet::new();
    for (id, text) in corpus() {
        let parsed = parse(id, &text);
        assert!(
            parsed.diagnostics().is_empty(),
            "{id}: {:?}",
            parsed.diagnostics()
        );
        let formatted = fsl_cst::format::format(&parsed)
            .unwrap_or_else(|refusal| panic!("{id}: format refusal: {refusal}"));
        let reparsed = parse(id, &formatted);
        assert!(
            reparsed.diagnostics().is_empty(),
            "{id}: formatted parse: {:?}",
            reparsed.diagnostics()
        );
        assert_eq!(
            significant_tokens(&parsed),
            significant_tokens(&reparsed),
            "{id}"
        );
        assert_eq!(production_tree(&parsed), production_tree(&reparsed), "{id}");
        assert_eq!(
            fsl_cst::format::format(&reparsed).expect("idempotent format"),
            formatted,
            "{id}"
        );
        for node in parsed.cst().nodes() {
            let span = node.span();
            assert!(span.start <= span.end && span.end <= text.len());
            assert!(text.is_char_boundary(span.start) && text.is_char_boundary(span.end));
            assert_eq!(
                parsed.cst().render_node(node).unwrap(),
                text.as_bytes()[span.start..span.end],
                "half-open CST boundary for {:?}",
                node.production()
            );
            productions.insert(node.production());
        }
    }

    // An extension form exists only in a parse given a selected extension's
    // forms, which this core corpus has none of: `extension_forms.rs` covers it.
    let core: Vec<_> = Production::all()
        .iter()
        .filter(|production| **production != Production::ExtensionDeclaration)
        .collect();
    let missing: Vec<_> = core
        .iter()
        .filter(|production| !productions.contains(**production))
        .collect();
    assert!(missing.is_empty(), "uncovered productions: {missing:?}");
}

#[trace(
    "FSpec-TC-180",
    "FSpec-FR-339-AC-1",
    "FSpec-FR-339-AC-2",
    "FR-091-AC-49",
    "FR-569-AC-1"
)]
#[test]
fn grammar_combinators_enforce_authored_boundaries_at_the_failing_token() {
    struct Vector {
        name: &'static str,
        valid: &'static str,
        invalid: &'static str,
        failure_prefix: &'static str,
        failure_token: &'static str,
    }

    let vectors = [
        Vector {
            name: "choice-alternatives",
            valid: concat!(
                "record RoundingChoices { ",
                "exactValue: Decimal[-2, 4; 18, 4; exact]; ",
                "zero: Decimal[-2, 4; 18, 4; toward-zero]; ",
                "positive: Decimal[-2, 4; 18, 4; toward-positive]; ",
                "negative: Decimal[-2, 4; 18, 4; toward-negative]; ",
                "even: Decimal[-2, 4; 18, 4; nearest-even]; ",
                "away: Decimal[-2, 4; 18, 4; nearest-away]; ",
                "}",
            ),
            invalid: "record RoundingChoice { amount: Decimal[-2, 4; 18, 4; sideways]; }",
            failure_prefix: "amount: Decimal[-2, 4; 18, 4; ",
            failure_token: "sideways",
        },
        Vector {
            name: "optional-present-absent-and-repeat-zero-many",
            valid: concat!(
                "dimension Plain; ",
                "dimension Derived = M::Length^2 * M::Time / M::Length;",
            ),
            invalid: "dimension Broken = ;",
            failure_prefix: "dimension Broken = ",
            failure_token: ";",
        },
        Vector {
            name: "repeat-minimum-one",
            valid: "record Minimum { alpha: Integer; beta: Integer; }",
            invalid: "record Empty { }",
            failure_prefix: "record Empty { ",
            failure_token: "}",
        },
        Vector {
            name: "hex32-one-short",
            valid: "function F32 using Complete (): Float32[exact] pure { float32(bits: 0x12345678) }",
            invalid: "function F32 using Complete (): Float32[exact] pure { float32(bits: 0x1234567) }",
            failure_prefix: "function F32 using Complete (): Float32[exact] pure { ",
            failure_token: "float32(bits: 0x1234567)",
        },
        Vector {
            name: "hex32-one-long",
            valid: "function F32 using Complete (): Float32[exact] pure { float32(bits: 0x12345678) }",
            invalid: "function F32 using Complete (): Float32[exact] pure { float32(bits: 0x123456789) }",
            failure_prefix: "function F32 using Complete (): Float32[exact] pure { ",
            failure_token: "float32(bits: 0x123456789)",
        },
        Vector {
            name: "hex64-one-short",
            valid: "function F64 using Complete (): Float64[exact] pure { float64(bits: 0x123456789abcdef0) }",
            invalid: "function F64 using Complete (): Float64[exact] pure { float64(bits: 0x123456789abcdef) }",
            failure_prefix: "function F64 using Complete (): Float64[exact] pure { ",
            failure_token: "float64(bits: 0x123456789abcdef)",
        },
        Vector {
            name: "hex64-uppercase",
            valid: "function F64 using Complete (): Float64[exact] pure { float64(bits: 0x3ff0000000000000) }",
            invalid: "function F64 using Complete (): Float64[exact] pure { float64(bits: 0x3FF0000000000000) }",
            failure_prefix: "function F64 using Complete (): Float64[exact] pure { ",
            failure_token: "float64(bits: 0x3FF0000000000000)",
        },
        Vector {
            name: "hex64-one-long",
            valid: "function F64 using Complete (): Float64[exact] pure { float64(bits: 0x123456789abcdef0) }",
            invalid: "function F64 using Complete (): Float64[exact] pure { float64(bits: 0x123456789abcdef01) }",
            failure_prefix: "function F64 using Complete (): Float64[exact] pure { ",
            failure_token: "float64(bits: 0x123456789abcdef01)",
        },
        Vector {
            name: "required-colon",
            valid: "record Required { datum: Integer; }",
            invalid: "record Required { datum Integer; }",
            failure_prefix: "record Required { datum ",
            failure_token: "Integer",
        },
        Vector {
            name: "required-semicolon",
            valid: "record Required { datum: Integer; }",
            invalid: "record Required { datum: Integer }",
            failure_prefix: "record Required { datum: Integer ",
            failure_token: "}",
        },
        Vector {
            name: "operation-parameter-reserved-word",
            valid: "object Meter { operation adjust(by: P, step: P, steps: Sequence<P>[0, 3]); }",
            invalid: "object Meter { operation adjust(using: P, step: P, steps: Sequence<P>[0, 3]); }",
            failure_prefix: "object Meter { operation adjust(",
            failure_token: "using",
        },
    ];

    for vector in vectors {
        let valid = source(vector.valid);
        let parsed = parse(vector.name, &valid);
        assert!(
            parsed.is_admissible(),
            "{} positive vector: {:?}",
            vector.name,
            parsed.diagnostics()
        );

        let invalid = source(vector.invalid);
        let expected_start = invalid
            .find(vector.failure_prefix)
            .expect("the table's failure prefix must occur")
            + vector.failure_prefix.len();
        assert_eq!(
            &invalid[expected_start..expected_start + vector.failure_token.len()],
            vector.failure_token,
            "{} table locus",
            vector.name
        );
        let parsed = parse(vector.name, &invalid);
        assert!(!parsed.is_admissible(), "{} negative vector", vector.name);
        let diagnostic = &parsed.diagnostics()[0];
        assert_eq!(
            diagnostic.byte_span().unwrap().start,
            expected_start,
            "{} diagnostic start",
            vector.name
        );
        assert_eq!(
            diagnostic.byte_span().unwrap().end,
            expected_start + vector.failure_token.len(),
            "{} diagnostic end",
            vector.name
        );
    }
}

#[trace("FSpec-TC-180", "FSpec-FR-339-AC-1", "FSpec-FR-339-AC-2")]
#[test]
fn exact_ebnf_name_boundaries_refuse_overbroad_qualified_names() {
    let relationship = source(
        "protocol P using Complete over (input: M::Input) on origin { role R on M::Actor; relationship Link = Local; run sequence Main { } finish End as (outcome: Boolean) { true }; }",
    );
    let parsed = parse("relationship-model-name", &relationship);
    let at = relationship.find("Local;").unwrap() + "Local".len();
    assert!(!parsed.is_admissible());
    assert_eq!(parsed.diagnostics()[0].byte_span().unwrap().start, at);

    let valid = corpus()
        .into_iter()
        .find(|(id, _)| *id == "protocol")
        .unwrap()
        .1;
    let invalid = valid.replace("M::Actor::undo", "Actor");
    let parsed = parse("compensation-operation-name", &invalid);
    let at = invalid.find("Actor using").unwrap() + "Actor ".len();
    assert!(!parsed.is_admissible());
    assert_eq!(parsed.diagnostics()[0].byte_span().unwrap().start, at);

    let invalid = valid.replace("attempts 2 of M::Attempt", "attempts 2 of Integer");
    let parsed = parse("compensation-attempt-type-name", &invalid);
    let at = invalid.find("attempts 2 of Integer").unwrap() + "attempts 2 of ".len();
    assert!(!parsed.is_admissible());
    assert_eq!(parsed.diagnostics()[0].byte_span().unwrap().start, at);

    let invalid = valid.replace(
        "attempt Tried by Buyer on M::Actor::act",
        "attempt Tried by Buyer on Local",
    );
    let parsed = parse("attempt-operation-name", &invalid);
    let at = invalid.find("Local contracts").unwrap() + "Local ".len();
    assert!(!parsed.is_admissible());
    assert_eq!(parsed.diagnostics()[0].byte_span().unwrap().start, at);
}

#[trace("FSpec-TC-180", "FSpec-FR-339-AC-4")]
#[test]
fn undeclared_extension_refuses_at_the_extension_token() {
    let text = source("widget Surprise { }");
    let parsed = parse("unknown", &text);
    let start = text.find("widget").unwrap();
    assert!(!parsed.is_admissible());
    assert_eq!(parsed.diagnostics()[0].byte_span().unwrap().start, start);
    assert_eq!(parsed.cst().render(), text.as_bytes());
    assert_eq!(
        parsed.cst().recoveries()[0].span,
        Span {
            start,
            end: start + "widget".len(),
        }
    );
}

#[trace("FSpec-TC-180", "FSpec-FR-339-AC-1")]
#[test]
fn contextual_complete_words_remain_eligible_identifiers() {
    let contextual = [
        "exact",
        "set",
        "bag",
        "orderedSet",
        "unknown",
        "helper",
        "rec",
        "cast",
        "Tuple",
    ];
    let declarations = contextual
        .iter()
        .map(|word| format!("record {word} {{ {word}: M::{word}; }}"))
        .collect::<Vec<_>>()
        .join("\n");
    let text = source(&declarations);
    let parsed = parse("contextual-identifiers", &text);
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    assert_eq!(parsed.cst().render(), text.as_bytes());
}

#[trace("FSpec-TC-180", "FSpec-FR-131-AC-2", "FSpec-FR-339-AC-4")]
#[test]
fn profile_identity_is_syntactic_and_retained_for_package_resolution() {
    let valid = source("record R { datum: Integer; }");
    let unknown = valid.replace("filament.value.complete/v1", "filament.value.unknown/v1");
    let parsed = parse("unknown-profile", &unknown);
    let start = unknown.find("\"filament.value.unknown/v1\"").unwrap();
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    assert_eq!(parsed.selections().profiles[0].identity_span.start, start);
    assert_eq!(
        parsed.selections().profiles[0].selection.identity,
        "filament.value.unknown/v1"
    );
    assert_eq!(parsed.cst().render(), unknown.as_bytes());
}

#[trace("FSpec-TC-180", "FSpec-FR-131-AC-2", "FSpec-FR-339-AC-1")]
#[test]
fn reserved_member_spellings_do_not_create_phantom_profile_selections() {
    let text = source(
        "predicate Member using Complete (): Boolean { M::profile = \"x\" and true and true and true }",
    );
    let parsed = parse("member-profile", &text);
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    assert_eq!(parsed.selections().profiles.len(), 1);
    assert_eq!(parsed.selections().profiles[0].selection.alias, "Complete");
}

fn first_diagnostic(id: &str, bytes: &[u8]) -> (CompleteCode, CompleteCause) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let identity = SourceIdentity {
        authority: "test".into(),
        identity: format!("test:{id}"),
    };
    match fsl_cst::parse(
        &qsl3309_parser_context,
        identity,
        format!("{id}.native"),
        bytes,
        SyntaxLimits::default(),
    ) {
        Ok(parsed) => {
            for diagnostic in parsed.diagnostics() {
                assert!(diagnostic.cause.is_cause_of(diagnostic.code), "{id}");
            }
            let first = parsed.diagnostics().first().expect(id);
            (first.code, first.cause)
        }
        Err(refusal) => {
            assert!(refusal.cause.is_cause_of(refusal.code), "{id}");
            (refusal.code, refusal.cause)
        }
    }
}

#[trace("FSpec-TC-047", "FSpec-FR-047-AC-3")]
#[test]
fn complete_source_diagnostics_carry_their_catalogued_typed_cause() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let profile = |identity: &str| {
        format!(
            "language \"ix:native\" edition \"1-draft\";\nprofile Complete = \"{identity}\";\nrecord Reading {{ datum: Integer; }}"
        )
    };
    let cases: [(&str, Vec<u8>, CompleteCode, CompleteCause); 9] = [
        (
            "unexpected-token",
            source("record Broken { value: Integer }").into_bytes(),
            CompleteCode::InvalidSyntax,
            CompleteCause::UnexpectedToken,
        ),
        (
            "unexpected-end",
            b"language \"ix:native\" edition \"1-draft\"".to_vec(),
            CompleteCode::InvalidSyntax,
            CompleteCause::UnexpectedEnd,
        ),
        (
            "invalid-token",
            source("record Broken { datum: Integer; } $").into_bytes(),
            CompleteCode::InvalidSyntax,
            CompleteCause::InvalidToken,
        ),
        (
            "invalid-escape",
            source("ordered enum Color { Red = \"r\\q\" }").into_bytes(),
            CompleteCode::InvalidSyntax,
            CompleteCause::InvalidEscape,
        ),
        (
            "unknown-language",
            b"language \"ix:other\" edition \"1-draft\";".to_vec(),
            CompleteCode::UnknownLanguage,
            CompleteCause::UnsupportedSelection,
        ),
        (
            "invalid-identifier",
            profile("").into_bytes(),
            CompleteCode::InvalidIdentifier,
            CompleteCause::Host(HostCause::SelectionIdentity),
        ),
        (
            "invalid-utf8",
            vec![0xff],
            CompleteCode::InvalidUtf8,
            CompleteCause::Host(HostCause::InvalidUtf8),
        ),
        (
            "nul",
            b"language\0".to_vec(),
            CompleteCode::InvalidSyntax,
            CompleteCause::InvalidToken,
        ),
        (
            "unnamed",
            Vec::new(),
            CompleteCode::InvalidSourceIdentity,
            CompleteCause::Host(HostCause::BlankLabel {
                label: fsl_foundation::SourceLabel::Identity,
            }),
        ),
    ];
    for (id, bytes, code, cause) in cases {
        let observed = if id == "unnamed" {
            let refusal = fsl_cst::parse(
                &qsl3309_parser_context,
                SourceIdentity {
                    authority: "test".into(),
                    identity: String::new(),
                },
                "unnamed.native",
                &bytes,
                SyntaxLimits::default(),
            )
            .unwrap_err();
            (refusal.code, refusal.cause)
        } else {
            first_diagnostic(id, &bytes)
        };
        assert_eq!(observed, (code, cause), "{id}");
        assert!(cause.is_cause_of(code), "{id}");
    }
    assert_eq!(CompleteCause::InvalidEscape.as_str(), "invalid-escape");
    assert!(!CompleteCause::UnexpectedEnd.is_cause_of(CompleteCode::ResourceExhausted));
}

/// TC-1335 step 4 (FR-093-AC-59): the one-occurrence forms fix their arity in
/// the grammar, so another argument count is `invalid_syntax`/`unexpected-token`,
/// while the right count is admissible.
#[trace("FR-093-AC-59", "TC-1335")]
#[test]
fn one_occurrence_forms_fix_their_arity_in_the_grammar() {
    for (id, body, admitted) in [
        ("drop-one", "dropFirst(s)", true),
        ("remove-two", "removeOne(s, 1)", true),
        ("drop-two", "dropFirst(s, s)", false),
        ("remove-one", "removeOne(s)", false),
    ] {
        let text = source(&format!(
            "function f using Complete (s: Sequence<Integer>[0, 9]): Sequence<Integer>[0, 9] pure {{ {body} }}"
        ));
        if admitted {
            assert!(parse(id, &text).is_admissible(), "{body}");
        } else {
            assert_eq!(
                first_diagnostic(id, text.as_bytes()),
                (CompleteCode::InvalidSyntax, CompleteCause::UnexpectedToken),
                "{body}"
            );
        }
    }
}

/// FR-680-AC-2 and AC-3 (TC-1821, TC-1822): tuple positions use bracket
/// indexing, and maps are writable source type references with optional bounds.
#[trace("FR-680-AC-2", "FR-680-AC-3", "TC-1821", "TC-1822")]
#[test]
fn tuple_position_reads_and_map_types_parse() {
    let tuple_read = source(
        "tuple Pair(Boolean, Integer);\nfunction f using Complete (p: Pair): Boolean pure { p[0] }",
    );
    let tuple_parsed = parse("tuple-position", &tuple_read);
    assert!(
        tuple_parsed.is_admissible(),
        "{:?}",
        tuple_parsed.diagnostics()
    );

    let map_type = source(
        "function values using Complete (m: Map<Int[0, 3], Integer>[0, 4]): Integer pure { size(m) }",
    );
    assert!(parse("map-type", &map_type).is_admissible());

    let tuple_dot = source(
        "tuple Pair(Boolean, Integer);\nfunction f using Complete (p: Pair): Boolean pure { p.0 }",
    );
    assert_eq!(
        first_diagnostic("tuple-dot", tuple_dot.as_bytes()),
        (CompleteCode::InvalidSyntax, CompleteCause::UnexpectedToken)
    );
}

/// FR-001-AC-6, AC-11: the complete reader carries `blank-label` with the
/// first blank label, and `empty-path` only when every label is non-blank;
/// neither names a region.
#[trace("TC-424", "FR-001-AC-11")]
#[test]
fn the_reader_reports_blank_label_before_empty_path() {
    let read = |identity: SourceIdentity, path: &str| {
        *fsl_cst::diagnostic::read_source(identity, path, b"b", 1024).expect_err("a refused source")
    };
    let labels = |authority: &str, identity: &str| SourceIdentity {
        authority: authority.into(),
        identity: identity.into(),
    };
    let blank = read(labels("a", "\u{3000}"), "");
    assert_eq!(
        blank.cause,
        CompleteCause::Host(HostCause::BlankLabel {
            label: fsl_foundation::SourceLabel::Identity
        })
    );
    assert_eq!(blank.cause.as_str(), "blank-label");
    let empty = read(labels("a", "u"), "");
    assert_eq!(empty.cause, CompleteCause::Host(HostCause::EmptyPath));
    assert_eq!(empty.cause.as_str(), "empty-path");
    for refused in [blank, empty] {
        assert_eq!(refused.code, CompleteCode::InvalidSourceIdentity);
        assert_eq!(refused.region, None);
    }
}

/// FSpec FR-039-AC-4 and AC-1: `rational(n, d)` takes two signed integer
/// constants, so a runtime-expression argument is `invalid_syntax`/
/// `unexpected-token` rather than a literal of some chosen domain, while
/// signed constants parse and keep their written spelling.
#[trace("FSpec-FR-039-AC-1", "FSpec-FR-039-AC-4", "FSpec-TC-039")]
#[test]
fn a_rational_literal_takes_signed_constants_and_never_a_runtime_expression() {
    for (id, argument, admitted) in [
        ("constants", "rational(2, 4)", true),
        ("negatives", "rational(-2, -4)", true),
        ("zero", "rational(0, -7)", true),
        ("name", "rational(n, 4)", false),
        ("sum", "rational(1 + 1, 4)", false),
        ("denominator-name", "rational(2, d)", false),
    ] {
        let text = source(&format!(
            "function f using Complete (n: Integer, d: Integer): Boolean pure {{ {argument} = {argument} }}"
        ));
        if admitted {
            let parsed = parse(id, &text);
            assert!(parsed.is_admissible(), "{argument}");
            // The retained spelling is read off the parsed tokens: from the
            // first `rational` token to the first `)` after it, compared with
            // the literal as the test wrote it.
            let tokens = parsed.cst().tokens();
            let open = tokens
                .iter()
                .position(|token| token.spelling() == b"rational")
                .expect("the parsed tokens hold the rational literal");
            let close = open
                + tokens[open..]
                    .iter()
                    .position(|token| token.spelling() == b")")
                    .expect("the literal closes");
            let span = Span {
                start: tokens[open].span().start,
                end: tokens[close].span().end,
            };
            assert_eq!(
                parsed.source().slice(span),
                Some(argument),
                "{argument} keeps its source spelling"
            );
        } else {
            assert_eq!(
                first_diagnostic(id, text.as_bytes()),
                (CompleteCode::InvalidSyntax, CompleteCause::UnexpectedToken),
                "{argument}"
            );
        }
    }
}

/// FR-003-AC-14: every corpus unit formats idempotently, with an equal
/// significant token sequence and an equal production tree.
#[trace("TC-2784", "FR-003-AC-14")]
#[test]
fn every_corpus_unit_formats_idempotently_with_its_tokens_and_tree() {
    let shape = |parsed: &ParsedSource| {
        let tokens: Vec<Vec<u8>> = parsed
            .cst()
            .tokens()
            .iter()
            .filter(|token| token.class() == fsl_cst::TokenClass::Token)
            .map(|token| token.spelling().to_vec())
            .collect();
        let productions: Vec<Production> = parsed
            .cst()
            .nodes()
            .iter()
            .map(|node| node.production())
            .collect();
        (tokens, productions)
    };
    for (id, text) in corpus() {
        let parsed = parse(id, &text);
        let formatted = fsl_cst::format::format(&parsed)
            .unwrap_or_else(|refusal| panic!("{id} formats: {refusal:?}"));
        let reparsed = parse(id, &formatted);
        assert_eq!(shape(&parsed), shape(&reparsed), "{id}");
        assert_eq!(
            fsl_cst::format::format(&reparsed).expect("formats again"),
            formatted,
            "{id}"
        );
    }
}

#[trace("NFR-141-AC-10")]
#[test]
fn default_and_caller_forms_preserve_parser_outputs() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let no_forms = ExtensionForms::default();
    for (id, text) in corpus() {
        let identity = SourceIdentity {
            authority: "test".into(),
            identity: format!("test:{id}"),
        };
        let default = fsl_cst::parse(
            &qsl3309_parser_context,
            identity.clone(),
            format!("{id}.native"),
            text.as_bytes(),
            SyntaxLimits::default(),
        )
        .unwrap();
        let with_empty_forms = fsl_cst::parse_with_extensions(
            &qsl3309_parser_context,
            identity,
            format!("{id}.native"),
            text.as_bytes(),
            SyntaxLimits::default(),
            &no_forms,
            &filament_exact::Cancel::new(),
        )
        .unwrap();
        assert_eq!(
            significant_tokens(&default),
            significant_tokens(&with_empty_forms),
            "{id}"
        );
        assert_eq!(
            production_tree(&default),
            production_tree(&with_empty_forms),
            "{id}"
        );
        assert_eq!(
            default.diagnostics(),
            with_empty_forms.diagnostics(),
            "{id}"
        );
    }

    let forms = ExtensionForms::new([ExtensionProduction::new("deploy", ["by"])]);
    let text = source("deploy Instance { by: \"team/service\" }");
    let parsed = fsl_cst::parse_with_extensions(
        &qsl3309_parser_context,
        SourceIdentity {
            authority: "test".into(),
            identity: "test:caller-forms".into(),
        },
        "caller-forms.native",
        text.as_bytes(),
        SyntaxLimits::default(),
        &forms,
        &filament_exact::Cancel::new(),
    )
    .unwrap();
    assert!(
        parsed.diagnostics().is_empty(),
        "{:?}",
        parsed.diagnostics()
    );
    assert!(parsed
        .cst()
        .nodes()
        .iter()
        .any(|node| node.production() == Production::ExtensionDeclaration));
}

#[trace("FR-611-AC-1", "NFR-141-AC-8")]
#[test]
fn extension_keyword_expectations_preserve_derived_form_messages() {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let forms = ExtensionForms::new([ExtensionProduction::new("once", ["by"])]);
    let text = source("temporal T using Complete over (s: Integer) on origin { previous true }");
    let parsed = fsl_cst::parse_with_extensions(
        &qsl3309_parser_context,
        SourceIdentity {
            authority: "test".into(),
            identity: "test:extension-keyword-expectation".into(),
        },
        "extension-keyword-expectation.native",
        text.as_bytes(),
        SyntaxLimits::default(),
        &forms,
        &filament_exact::Cancel::new(),
    )
    .unwrap();

    assert!(
        parsed.diagnostics().iter().any(|diagnostic| diagnostic
            .message
            .contains("strong previous is written `once[1,1] p`")),
        "{:?}",
        parsed.diagnostics()
    );
}

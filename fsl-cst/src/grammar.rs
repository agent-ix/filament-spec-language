// SPDX-License-Identifier: AGPL-3.0-or-later
//! Declarative transcription of the frozen complete-V1 EBNF.
use ix_trace_rs::implements;

use std::collections::{BTreeMap, BTreeSet};

use super::{ExtensionForms, ExtensionProduction, Production as P};

#[cfg(feature = "test-support")]
pub mod generate;

/// The built-in time type's spelling (FR-393).
const CLOCK: &str = "Clock";

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Terminal {
    Exact(&'static str),
    Literal(&'static str),
    /// A contextual word recognized only at the grammar position that uses
    /// it; unlike `Exact`, it remains available as an ordinary identifier.
    ContextualWord(&'static str),
    Identifier,
    /// A function or predicate name, or its `using` profile alias: an
    /// identifier, or the one explicitly allowed reserved spelling, that the
    /// recognizer has not classed as unsupported (FR-035-AC-7).
    CallableName(Option<&'static str>),
    MemberName,
    Text,
    TextValue(&'static str),
    UnsignedInteger,
    /// A `decimal-literal`: digits, a point and digits, with no exponent.
    DecimalLiteral,
    /// An unsigned integer that fits `u64`: an interval bound or a
    /// compensation's `attempts` count.
    Bound,
    /// The built-in `Clock` type: the unqualified word `Clock` not followed
    /// by `::`, so `Clock::T` stays a qualified name (FR-393).
    ClockType {
        /// The built-in's spelling.
        word: &'static str,
        /// The qualifier that makes the word a qualified name instead.
        qualifier: &'static str,
    },
    /// An identifier that may name a declared type: any identifier but
    /// `Clock`, which an unqualified type position always reads as the
    /// built-in (FR-393).
    TypeIdentifier {
        /// The built-in's spelling, which no declared type may take.
        except: &'static str,
    },
    /// The end of a qualified empty call, except for intrinsic names that
    /// require an argument before `)` (FR-397-AC-16/25).
    EmptyCallEnd {
        namespace: &'static [&'static str],
        names: &'static [&'static str],
    },
    /// A selected extension's leading keyword (FR-354): this spelling,
    /// compared as a word. Not a reserved word of the core grammar, so the
    /// same spelling stays an ordinary identifier everywhere else.
    ExtensionKeyword(Box<str>),
    /// A clause name of an extension production, in the production's order.
    ExtensionClause(Box<str>),
    /// The `,` between two clauses of an extension production, expected
    /// before the named next clause.
    ExtensionSeparator(Box<str>),
    End,
    /// Matches without consuming when the next token is one of these
    /// spellings: a lookahead that lets a production end where its caller
    /// resumes.
    Peek(&'static [&'static str]),
}

/// One declarative grammar rule. Deliberately not `Clone`: the interpreter
/// only ever borrows rules from the grammar table, and a shared sub-rule
/// is built by calling its builder again (`list`, `bound_parameter`).
#[derive(Debug)]
pub(super) enum Rule {
    Terminal(Terminal),
    Production(P),
    Sequence(Vec<Rule>),
    Choice(Vec<Rule>),
    Optional(Box<Rule>),
    Repeat {
        rule: Box<Rule>,
        minimum: usize,
        commit_on_progress: bool,
    },
}

pub(super) type Grammar = BTreeMap<P, Rule>;

#[derive(Clone, Copy, Debug)]
pub(super) enum SelectionPart {
    Exact(&'static str),
    Alias,
    Identity,
    OptionalAlias,
}

pub(super) fn selection_schema(production: P) -> Option<&'static [SelectionPart]> {
    use SelectionPart::{Alias, Exact, Identity, OptionalAlias};
    match production {
        P::Profile => Some(&[Exact("profile"), Alias, Exact("="), Identity, Exact(";")]),
        P::ImportDeclaration => Some(&[Exact("import"), Identity, OptionalAlias, Exact(";")]),
        P::Model => Some(&[Exact("model"), Alias, Exact("="), Identity, Exact(";")]),
        _ => None,
    }
}

fn selection_rule(production: P) -> Rule {
    let rules = selection_schema(production)
        .expect("selection production has a schema")
        .iter()
        .map(|part| match part {
            SelectionPart::Exact(value) => x(value),
            SelectionPart::Alias => ident(),
            SelectionPart::Identity => text(),
            SelectionPart::OptionalAlias => opt(s(vec![x("as"), ident()])),
        })
        .collect();
    s(rules)
}

fn x(value: &'static str) -> Rule {
    Rule::Terminal(Terminal::Exact(value))
}
fn contextual(value: &'static str) -> Rule {
    Rule::Terminal(Terminal::ContextualWord(value))
}
fn literal(value: &'static str) -> Rule {
    Rule::Terminal(Terminal::Literal(value))
}
fn ident() -> Rule {
    Rule::Terminal(Terminal::Identifier)
}
fn callable_name(allowed: Option<&'static str>) -> Rule {
    Rule::Terminal(Terminal::CallableName(allowed))
}
fn member() -> Rule {
    Rule::Terminal(Terminal::MemberName)
}
fn text() -> Rule {
    Rule::Terminal(Terminal::Text)
}
fn uint() -> Rule {
    Rule::Terminal(Terminal::UnsignedInteger)
}
fn decimal_literal() -> Rule {
    Rule::Terminal(Terminal::DecimalLiteral)
}
fn bound() -> Rule {
    Rule::Terminal(Terminal::Bound)
}
fn type_ident() -> Rule {
    Rule::Terminal(Terminal::TypeIdentifier { except: CLOCK })
}
fn r(production: P) -> Rule {
    Rule::Production(production)
}
fn s(rules: Vec<Rule>) -> Rule {
    Rule::Sequence(rules)
}
fn c(rules: Vec<Rule>) -> Rule {
    Rule::Choice(rules)
}
fn opt(rule: Rule) -> Rule {
    Rule::Optional(Box::new(rule))
}
fn star(rule: Rule) -> Rule {
    Rule::Repeat {
        rule: Box::new(rule),
        minimum: 0,
        commit_on_progress: true,
    }
}
fn backtracking_star(rule: Rule) -> Rule {
    Rule::Repeat {
        rule: Box::new(rule),
        minimum: 0,
        commit_on_progress: false,
    }
}
fn plus(rule: Rule) -> Rule {
    Rule::Repeat {
        rule: Box::new(rule),
        minimum: 1,
        commit_on_progress: true,
    }
}
fn list(item: impl Fn() -> Rule) -> Rule {
    // The caller may admit one trailing comma after this list. Retain the
    // delimiter when it is not followed by an item so that outer grammar owns it.
    s(vec![item(), backtracking_star(s(vec![x(","), item()]))])
}
/// `eventually`, `always`, `once` or `historically`.
fn temporal_unary() -> Rule {
    c(vec![
        x("eventually"),
        x("always"),
        x("once"),
        x("historically"),
    ])
}
/// `until`, `release`, `since` or `triggered`.
fn temporal_binary() -> Rule {
    c(vec![x("until"), x("release"), x("since"), x("triggered")])
}
/// `( <parameter> )`: one bracket pair around a single bound parameter.
fn bound_parameter() -> Rule {
    s(vec![x("("), r(P::Parameter), x(")")])
}

#[implements("FR-284-AC-4", "NFR-141-AC-10")]
pub(super) fn complete_v1() -> Grammar {
    complete_v1_with(&ExtensionForms::default())
}

#[implements("FR-284-AC-4", "NFR-141-AC-10")]
pub(super) fn default_reserved_words(grammar: &Grammar) -> BTreeSet<&'static str> {
    complete_reserved_words(grammar)
}

#[implements("FR-284-AC-4", "NFR-141-AC-10")]
pub(super) fn default_compound_spellings(grammar: &Grammar) -> Box<[&'static str]> {
    complete_compound_spellings(grammar).into_boxed_slice()
}

/// The complete-V1 grammar where each production of `forms` is also a
/// top-level declaration (FR-354; FSpec FR-467 "Production").
pub(super) fn complete_v1_with(forms: &ExtensionForms) -> Grammar {
    let mut grammar = Grammar::new();
    if !forms.productions().is_empty() {
        grammar.insert(
            P::ExtensionDeclaration,
            c(forms
                .productions()
                .iter()
                .map(extension_production)
                .collect()),
        );
    }
    source_and_types(&mut grammar);
    expressions(&mut grammar);
    temporal(&mut grammar);
    protocol(&mut grammar);
    analysis(&mut grammar);
    probabilistic(&mut grammar);
    grammar
}

/// Every reserved keyword and symbol spelling in the base (non-complete)
/// grammar, for editor completion candidates.
// Widened to `pub`: the root crate's `complete::editor` calls it across the
// crate boundary (ADR-011 §7.3 X-3).
pub fn base_reserved_spellings() -> std::collections::BTreeSet<&'static str> {
    fn collect(rule: &Rule, output: &mut std::collections::BTreeSet<&'static str>) {
        match rule {
            Rule::Terminal(Terminal::Exact(value) | Terminal::Literal(value)) => {
                output.insert(value);
            }
            Rule::Sequence(rules) | Rule::Choice(rules) => {
                for rule in rules {
                    collect(rule, output);
                }
            }
            Rule::Optional(rule) | Rule::Repeat { rule, .. } => collect(rule, output),
            Rule::Terminal(_) | Rule::Production(_) => {}
        }
    }
    let grammar = complete_v1();
    let mut output = std::collections::BTreeSet::new();
    for rule in grammar.values() {
        collect(rule, &mut output);
    }
    output
}

pub(super) fn complete_reserved_words(
    grammar: &Grammar,
) -> std::collections::BTreeSet<&'static str> {
    fn collect(rule: &Rule, output: &mut std::collections::BTreeSet<&'static str>) {
        match rule {
            Rule::Terminal(Terminal::Exact(value)) if crate::token::identifier_spelling(value) => {
                output.insert(value);
            }
            Rule::Sequence(rules) | Rule::Choice(rules) => {
                for rule in rules {
                    collect(rule, output);
                }
            }
            Rule::Optional(rule) | Rule::Repeat { rule, .. } => collect(rule, output),
            Rule::Terminal(_) | Rule::Production(_) => {}
        }
    }

    let mut output = std::collections::BTreeSet::new();
    for rule in grammar.values() {
        collect(rule, &mut output);
    }
    output
}

pub(super) fn complete_compound_spellings(grammar: &Grammar) -> Vec<&'static str> {
    fn is_compound(value: &str) -> bool {
        let mut parts = value.split('-');
        let Some(first) = parts.next() else {
            return false;
        };
        let Some(second) = parts.next() else {
            return false;
        };
        crate::token::identifier_spelling(first)
            && crate::token::identifier_spelling(second)
            && parts.all(crate::token::identifier_spelling)
    }

    fn collect(rule: &Rule, output: &mut std::collections::BTreeSet<&'static str>) {
        match rule {
            Rule::Terminal(Terminal::Exact(value) | Terminal::Literal(value))
                if is_compound(value) =>
            {
                output.insert(value);
            }
            Rule::Sequence(rules) | Rule::Choice(rules) => {
                for rule in rules {
                    collect(rule, output);
                }
            }
            Rule::Optional(rule) | Rule::Repeat { rule, .. } => collect(rule, output),
            Rule::Terminal(_) | Rule::Production(_) => {}
        }
    }

    let mut output = std::collections::BTreeSet::new();
    for rule in grammar.values() {
        collect(rule, &mut output);
    }
    output.into_iter().collect()
}

/// `keyword ident '{' [clause {',' clause}] '}'` over `production`'s clauses
/// in order, with `clause = name ':' expression`.
fn extension_production(production: &ExtensionProduction) -> Rule {
    let mut rules = vec![
        Rule::Terminal(Terminal::ExtensionKeyword(production.keyword().into())),
        ident(),
        x("{"),
    ];
    for (index, clause) in production.clauses().iter().enumerate() {
        if index > 0 {
            rules.push(Rule::Terminal(Terminal::ExtensionSeparator(
                clause.as_str().into(),
            )));
        }
        rules.push(Rule::Terminal(Terminal::ExtensionClause(
            clause.as_str().into(),
        )));
        rules.push(x(":"));
        rules.push(r(P::Expression));
    }
    rules.push(x("}"));
    s(rules)
}

fn source_and_types(g: &mut Grammar) {
    g.insert(
        P::CompleteUnit,
        c(vec![
            s(vec![
                r(P::Header),
                star(r(P::Profile)),
                star(r(P::ImportDeclaration)),
                star(r(P::Model)),
                star(r(P::Declaration)),
                Rule::Terminal(Terminal::End),
            ]),
            r(P::ModelUnit),
        ]),
    );
    g.insert(
        P::ModelUnit,
        s(vec![
            r(P::Header),
            x("domain"),
            text(),
            x(";"),
            star(r(P::DomainDeclaration)),
            Rule::Terminal(Terminal::End),
        ]),
    );
    g.insert(
        P::Header,
        s(vec![
            x("language"),
            Rule::Terminal(Terminal::TextValue("ix:native")),
            x("edition"),
            Rule::Choice(
                crate::EDITIONS
                    .iter()
                    .map(|edition| Rule::Terminal(Terminal::TextValue(edition)))
                    .collect(),
            ),
            x(";"),
        ]),
    );
    g.insert(P::Profile, selection_rule(P::Profile));
    g.insert(P::ImportDeclaration, selection_rule(P::ImportDeclaration));
    g.insert(P::Model, selection_rule(P::Model));
    g.insert(
        P::DomainDeclaration,
        c(vec![
            r(P::DomainObject),
            r(P::DomainRecordDeclaration),
            r(P::EnumDeclaration),
            r(P::TupleDeclaration),
            r(P::UnionDeclaration),
            r(P::AliasDeclaration),
            r(P::MapDeclaration),
            r(P::DimensionDeclaration),
            r(P::UnitDeclaration),
            r(P::EventDeclaration),
            r(P::MachineDeclaration),
            r(P::ProcessDeclaration),
            r(P::StoreDeclaration),
            r(P::NamespaceDeclaration),
            r(P::DomainPopulation),
            r(P::InterfaceDeclaration),
            r(P::PartDeclaration),
            r(P::PortDeclaration),
            r(P::ConnectionDeclaration),
            r(P::AllocationDeclaration),
        ]),
    );
    g.insert(
        P::DomainObject,
        s(vec![
            opt(contextual("abstract")),
            contextual("object"),
            type_ident(),
            opt(s(vec![
                x("extends"),
                ident(),
                star(s(vec![x(","), ident()])),
            ])),
            opt(s(vec![
                x("identity"),
                x("("),
                ident(),
                star(s(vec![x(","), ident()])),
                x(")"),
            ])),
            x("{"),
            star(c(vec![
                r(P::DomainField),
                r(P::DomainRelationship),
                r(P::DomainOperation),
                r(P::DomainInvariant),
            ])),
            x("}"),
        ]),
    );
    g.insert(
        P::DomainRecordDeclaration,
        s(vec![
            x("record"),
            type_ident(),
            x("{"),
            plus(c(vec![r(P::Field), r(P::DomainOperation)])),
            x("}"),
        ]),
    );
    g.insert(
        P::DomainField,
        s(vec![
            member(),
            x(":"),
            r(P::TypeReference),
            opt(x("?")),
            opt(r(P::DomainMultiplicity)),
            opt(s(vec![contextual("subsets"), ident()])),
            opt(s(vec![x("redefines"), ident(), x("::"), member()])),
            x(";"),
        ]),
    );
    g.insert(
        P::DomainRelationship,
        s(vec![
            x("relationship"),
            member(),
            x(":"),
            ident(),
            r(P::DomainMultiplicity),
            opt(s(vec![
                contextual("inverse"),
                ident(),
                r(P::DomainMultiplicity),
            ])),
            x(";"),
        ]),
    );
    g.insert(
        P::DomainMultiplicity,
        s(vec![
            x("["),
            uint(),
            x(","),
            c(vec![uint(), x("*")]),
            x("]"),
            opt(x("ordered")),
            opt(x("unique")),
        ]),
    );
    g.insert(
        P::DomainPopulation,
        s(vec![
            opt(contextual("open")),
            opt(x("symmetric")),
            contextual("population"),
            ident(),
            x(":"),
            ident(),
            star(s(vec![x(","), ident()])),
            x(";"),
        ]),
    );
    g.insert(
        P::DomainOperation,
        s(vec![
            contextual("operation"),
            member(),
            x("("),
            opt(list(|| r(P::Parameter))),
            x(")"),
            opt(s(vec![x(":"), r(P::TypeReference)])),
            opt(s(vec![x("redefines"), ident(), x("::"), member()])),
            star(r(P::FrameClause)),
            c(vec![
                x(";"),
                s(vec![x("{"), star(r(P::DomainContract)), x("}")]),
            ]),
        ]),
    );
    g.insert(
        P::DomainContract,
        s(vec![
            c(vec![x("pre"), x("post")]),
            ident(),
            r(P::Block),
            x(";"),
        ]),
    );
    g.insert(
        P::DomainInvariant,
        s(vec![x("invariant"), ident(), r(P::Block), x(";")]),
    );
    g.insert(
        P::MapDeclaration,
        s(vec![
            x("map"),
            ident(),
            x("="),
            x("Map"),
            x("<"),
            r(P::TypeReference),
            x(","),
            r(P::TypeReference),
            x(">"),
            x("["),
            uint(),
            x(","),
            c(vec![uint(), x("*")]),
            x("]"),
            x(";"),
        ]),
    );
    g.insert(
        P::EventDeclaration,
        s(vec![
            x("event"),
            ident(),
            x("{"),
            backtracking_star(c(vec![r(P::DomainField), r(P::DomainInvariant)])),
            contextual("occurs"),
            ident(),
            x(";"),
            x("}"),
        ]),
    );
    g.insert(
        P::MachineDeclaration,
        s(vec![
            contextual("machine"),
            ident(),
            opt(s(vec![
                x("extends"),
                ident(),
                star(s(vec![x(","), ident()])),
            ])),
            x("{"),
            backtracking_star(c(vec![
                r(P::DomainField),
                r(P::DomainOperation),
                r(P::DomainInvariant),
            ])),
            contextual("states"),
            x("("),
            ident(),
            star(s(vec![x(","), ident()])),
            x(")"),
            x(";"),
            star(r(P::TransitionDeclaration)),
            x("}"),
        ]),
    );
    g.insert(
        P::TransitionDeclaration,
        s(vec![
            x("transition"),
            ident(),
            x("->"),
            ident(),
            x("on"),
            ident(),
            opt(s(vec![x("when"), r(P::Block)])),
            opt(s(vec![
                contextual("emits"),
                ident(),
                star(s(vec![x(","), ident()])),
            ])),
            x(";"),
        ]),
    );
    g.insert(
        P::ProcessDeclaration,
        s(vec![
            contextual("process"),
            ident(),
            opt(s(vec![
                x("extends"),
                ident(),
                star(s(vec![x(","), ident()])),
            ])),
            x("{"),
            star(c(vec![
                r(P::DomainField),
                r(P::DomainOperation),
                r(P::DomainInvariant),
                r(P::StepDeclaration),
            ])),
            x("}"),
        ]),
    );
    g.insert(
        P::StepDeclaration,
        s(vec![
            contextual("step"),
            ident(),
            x(":"),
            ident(),
            opt(s(vec![
                contextual("consumes"),
                ident(),
                star(s(vec![x(","), ident()])),
            ])),
            opt(s(vec![
                contextual("emits"),
                ident(),
                star(s(vec![x(","), ident()])),
            ])),
            x(";"),
        ]),
    );
    g.insert(
        P::StoreDeclaration,
        s(vec![
            contextual("store"),
            ident(),
            contextual("persists"),
            ident(),
            star(s(vec![x(","), ident()])),
            x("{"),
            star(r(P::DomainOperation)),
            x("}"),
        ]),
    );
    g.insert(
        P::NamespaceDeclaration,
        s(vec![
            contextual("namespace"),
            ident(),
            x("{"),
            opt(s(vec![
                contextual("members"),
                ident(),
                star(s(vec![x(","), ident()])),
                x(";"),
            ])),
            star(s(vec![contextual("term"), ident(), x("="), text(), x(";")])),
            x("}"),
        ]),
    );
    g.insert(
        P::InterfaceDeclaration,
        s(vec![
            contextual("interface"),
            ident(),
            x("{"),
            star(c(vec![r(P::DomainField), r(P::DomainOperation)])),
            x("}"),
        ]),
    );
    g.insert(
        P::PartDeclaration,
        s(vec![
            contextual("part"),
            ident(),
            x(":"),
            ident(),
            r(P::DomainMultiplicity),
            x("in"),
            ident(),
            x(";"),
        ]),
    );
    g.insert(
        P::PortDeclaration,
        s(vec![
            contextual("port"),
            ident(),
            x(":"),
            ident(),
            r(P::DomainMultiplicity),
            c(vec![x("in"), contextual("out"), contextual("inout")]),
            x("on"),
            ident(),
            x(";"),
        ]),
    );
    g.insert(
        P::ConnectionDeclaration,
        s(vec![
            contextual("connection"),
            ident(),
            ident(),
            x("."),
            ident(),
            c(vec![x("->"), x("<->")]),
            ident(),
            x("."),
            ident(),
            x(";"),
        ]),
    );
    g.insert(
        P::AllocationDeclaration,
        s(vec![
            contextual("allocate"),
            ident(),
            x("from"),
            ident(),
            opt(s(vec![x("::"), ident()])),
            x("to"),
            ident(),
            x(";"),
        ]),
    );
    let declarations = vec![
        r(P::DimensionEquivalence),
        r(P::DimensionDeclaration),
        r(P::UnitDeclaration),
        r(P::EnumDeclaration),
        r(P::RecordDeclaration),
        r(P::TupleDeclaration),
        r(P::UnionDeclaration),
        r(P::AliasDeclaration),
        r(P::FunctionDeclaration),
        r(P::Predicate),
        r(P::StateClause),
        r(P::OperationBody),
        r(P::PopulationBound),
        r(P::ObjectDeclaration),
        r(P::TemporalClause),
        r(P::TerminalDeclaration),
        r(P::TimeInvariant),
        r(P::TimeDeclaration),
        r(P::UrgentDeclaration),
        r(P::TasksetDeclaration),
        r(P::SchedulableDeclaration),
        r(P::ResponseDeclaration),
        r(P::ReleaseDeclaration),
        r(P::ModeSwitchDeclaration),
        r(P::RandomDeclaration),
        r(P::RewardDeclaration),
        r(P::DelayDeclaration),
        r(P::WorkloadDeclaration),
        r(P::ProbabilisticClause),
        r(P::StateGraphClaim),
        r(P::ProtocolClause),
        r(P::Refinement),
        r(P::RelationClause),
        r(P::HyperClause),
        r(P::HybridDeclaration),
        r(P::SynthesisDeclaration),
        r(P::VerificationPlan),
        r(P::AbstractionDeclaration),
        r(P::GuaranteeDeclaration),
        r(P::InductionDeclaration),
        r(P::CompositionDeclaration),
    ];
    let mut declarations = declarations;
    if g.contains_key(&P::ExtensionDeclaration) {
        declarations.push(r(P::ExtensionDeclaration));
    }
    g.insert(P::Declaration, c(declarations));
    g.insert(
        P::QualifiedName,
        s(vec![ident(), star(s(vec![x("::"), member()]))]),
    );
    g.insert(P::ModelName, s(vec![ident(), x("::"), member()]));
    let name_or_model_name = || s(vec![ident(), opt(s(vec![x("::"), member()]))]);
    g.insert(P::TypeName, name_or_model_name());
    g.insert(P::PopulationName, name_or_model_name());
    g.insert(
        P::OperationName,
        s(vec![
            ident(),
            x("::"),
            member(),
            opt(s(vec![x("::"), member()])),
        ]),
    );
    g.insert(P::SignedInteger, s(vec![opt(x("-")), uint()]));
    g.insert(
        P::RoundingMode,
        c(vec![
            literal("exact"),
            x("toward-zero"),
            x("toward-positive"),
            x("toward-negative"),
            x("nearest-even"),
            x("nearest-away"),
        ]),
    );
    g.insert(
        P::TextProfile,
        c(vec![
            x("unicode-scalars"),
            x("nfc"),
            x("nfd"),
            x("nfkc"),
            x("nfkd"),
            x("binary-utf8"),
        ]),
    );
    g.insert(
        P::TypeReference,
        c(vec![
            x("Boolean"),
            x("Integer"),
            s(vec![
                x("Int"),
                x("["),
                r(P::SignedInteger),
                x(","),
                r(P::SignedInteger),
                opt(s(vec![x(";"), r(P::RoundingMode)])),
                x("]"),
            ]),
            s(vec![
                x("Rational"),
                x("["),
                r(P::SignedInteger),
                x(","),
                r(P::SignedInteger),
                x(";"),
                uint(),
                x(","),
                uint(),
                x("]"),
            ]),
            s(vec![
                x("Decimal"),
                x("["),
                r(P::SignedInteger),
                x(","),
                r(P::SignedInteger),
                x(";"),
                uint(),
                x(","),
                uint(),
                x(";"),
                r(P::RoundingMode),
                x("]"),
            ]),
            s(vec![
                c(vec![x("Float32"), x("Float64")]),
                opt(s(vec![x("["), r(P::RoundingMode), x("]")])),
            ]),
            s(vec![
                x("Text"),
                x("["),
                uint(),
                x(","),
                uint(),
                x(";"),
                r(P::TextProfile),
                x("]"),
            ]),
            s(vec![x("Option"), x("<"), r(P::TypeReference), x(">")]),
            s(vec![
                x("Map"),
                x("<"),
                r(P::TypeReference),
                x(","),
                r(P::TypeReference),
                x(">"),
                opt(s(vec![x("["), uint(), x(","), uint(), x("]")])),
            ]),
            s(vec![
                c(vec![x("Sequence"), x("Set"), x("Bag"), x("OrderedSet")]),
                x("<"),
                r(P::TypeReference),
                x(">"),
                opt(s(vec![x("["), uint(), x(","), uint(), x("]")])),
            ]),
            s(vec![x("Reference"), x("<"), r(P::QualifiedName), x(">")]),
            s(vec![
                x("Quantity"),
                x("<"),
                r(P::UnitExpression),
                opt(s(vec![x(","), r(P::TypeReference)])),
                x(">"),
                opt(s(vec![
                    x("["),
                    r(P::QuantityLiteral),
                    x(","),
                    r(P::QuantityLiteral),
                    x("]"),
                ])),
            ]),
            s(vec![
                x("Population"),
                x("<"),
                r(P::QualifiedName),
                x(">"),
                opt(s(vec![x("["), uint(), x("]")])),
            ]),
            Rule::Terminal(Terminal::ClockType {
                word: CLOCK,
                qualifier: "::",
            }),
            r(P::QualifiedName),
        ]),
    );
    g.insert(P::ParameterType, r(P::TypeReference));
    g.insert(
        P::DimensionTerm,
        s(vec![
            r(P::QualifiedName),
            opt(s(vec![x("^"), r(P::SignedInteger)])),
        ]),
    );
    g.insert(
        P::UnitExpression,
        s(vec![
            r(P::DimensionTerm),
            star(s(vec![x("*"), r(P::DimensionTerm)])),
        ]),
    );
    g.insert(
        P::DimensionDeclaration,
        s(vec![
            x("dimension"),
            ident(),
            opt(s(vec![
                x("="),
                r(P::DimensionTerm),
                star(s(vec![c(vec![x("*"), x("/")]), r(P::DimensionTerm)])),
            ])),
            x(";"),
        ]),
    );
    g.insert(
        P::RatioTerm,
        s(vec![
            c(vec![uint(), r(P::ExactNumber)]),
            r(P::QualifiedName),
        ]),
    );
    g.insert(
        P::DimensionEquivalence,
        s(vec![
            x("dimension"),
            r(P::QualifiedName),
            x("~"),
            r(P::QualifiedName),
            x("by"),
            r(P::RatioTerm),
            x("="),
            r(P::RatioTerm),
            x(";"),
        ]),
    );
    g.insert(
        P::UnitDeclaration,
        s(vec![
            x("unit"),
            ident(),
            x(":"),
            r(P::QualifiedName),
            x("="),
            r(P::ExactNumber),
            opt(s(vec![x("*"), r(P::QualifiedName)])),
            opt(s(vec![x("+"), r(P::ExactNumber)])),
            x(";"),
        ]),
    );
    g.insert(
        P::EnumMember,
        s(vec![ident(), opt(s(vec![x("="), text()]))]),
    );
    g.insert(
        P::EnumDeclaration,
        s(vec![
            opt(x("ordered")),
            x("enum"),
            type_ident(),
            x("{"),
            list(|| r(P::EnumMember)),
            opt(x(",")),
            x("}"),
        ]),
    );
    g.insert(
        P::Field,
        s(vec![
            ident(),
            x(":"),
            r(P::TypeReference),
            opt(x("?")),
            x(";"),
        ]),
    );
    g.insert(
        P::RecordDeclaration,
        s(vec![
            x("record"),
            type_ident(),
            x("{"),
            plus(r(P::Field)),
            x("}"),
        ]),
    );
    g.insert(
        P::TupleDeclaration,
        s(vec![
            x("tuple"),
            type_ident(),
            x("("),
            list(|| r(P::TypeReference)),
            x(")"),
            x(";"),
        ]),
    );
    g.insert(
        P::UnionDeclaration,
        s(vec![
            x("union"),
            type_ident(),
            x("{"),
            list(|| r(P::UnionMember)),
            opt(x(",")),
            x("}"),
        ]),
    );
    g.insert(
        P::UnionMember,
        s(vec![
            ident(),
            opt(s(vec![x("("), list(|| r(P::TypeReference)), x(")")])),
        ]),
    );
    g.insert(
        P::AliasDeclaration,
        s(vec![
            x("type"),
            type_ident(),
            x("="),
            r(P::TypeReference),
            x(";"),
        ]),
    );
    g.insert(P::Parameter, s(vec![ident(), x(":"), r(P::ParameterType)]));
    g.insert(
        P::OperationParameter,
        s(vec![callable_name(Some("by")), x(":"), r(P::ParameterType)]),
    );
    let parameters = || s(vec![x("("), opt(list(|| r(P::Parameter))), x(")")]);
    g.insert(
        P::FunctionDeclaration,
        s(vec![
            x("function"),
            callable_name(Some("Text")),
            opt(s(vec![x("using"), callable_name(None)])),
            parameters(),
            x(":"),
            r(P::TypeReference),
            x("pure"),
            opt(s(vec![x("decreases"), x("("), r(P::Expression), x(")")])),
            r(P::Block),
        ]),
    );
    g.insert(
        P::Predicate,
        s(vec![
            x("predicate"),
            callable_name(None),
            opt(s(vec![x("using"), callable_name(None)])),
            parameters(),
            x(":"),
            x("Boolean"),
            opt(s(vec![x("decreases"), x("("), r(P::Expression), x(")")])),
            r(P::Block),
        ]),
    );
    g.insert(
        P::StateClause,
        c(vec![
            s(vec![
                c(vec![x("invariant"), x("constraint")]),
                ident(),
                x("using"),
                ident(),
                x("on"),
                r(P::TypeName),
                x("at"),
                x("current"),
                r(P::Block),
            ]),
            s(vec![
                c(vec![x("pre"), x("post")]),
                ident(),
                x("using"),
                ident(),
                x("on"),
                r(P::OperationName),
                r(P::Block),
            ]),
        ]),
    );
    // `body <label> using <alias> on <qualified-name> ( [ <ident>, ... ] ) <block>`
    // (FSpec Complete-V1 `operation-body`): the label and the receiver-less
    // parameter names are plain identifiers; the parameter list may be empty.
    g.insert(
        P::OperationBody,
        s(vec![
            x("body"),
            ident(),
            x("using"),
            ident(),
            x("on"),
            r(P::QualifiedName),
            x("("),
            opt(list(ident)),
            x(")"),
            r(P::Block),
        ]),
    );
    // `bound <label> on <alias>::<population> [ <digits> ]` (FR-380): an
    // authored finite maximum for a domain-package population.
    g.insert(
        P::PopulationBound,
        s(vec![
            x("bound"),
            ident(),
            x("on"),
            r(P::PopulationName),
            x("["),
            uint(),
            x("]"),
        ]),
    );
    g.insert(
        P::ObjectDeclaration,
        s(vec![
            opt(literal("abstract")),
            literal("object"),
            type_ident(),
            opt(s(vec![
                x("extends"),
                r(P::TypeName),
                star(s(vec![x(","), r(P::TypeName)])),
            ])),
            opt(s(vec![
                x("identity"),
                x("("),
                ident(),
                star(s(vec![x(","), ident()])),
                x(")"),
            ])),
            x("{"),
            star(c(vec![
                r(P::ObjectPopulation),
                r(P::ObjectOperation),
                r(P::Field),
            ])),
            x("}"),
        ]),
    );
    g.insert(
        P::ObjectPopulation,
        s(vec![
            opt(x("symmetric")),
            literal("population"),
            ident(),
            x(";"),
        ]),
    );
    g.insert(
        P::ObjectOperation,
        s(vec![
            literal("operation"),
            member(),
            x("("),
            opt(list(|| r(P::OperationParameter))),
            x(")"),
            opt(s(vec![x(":"), r(P::TypeReference)])),
            opt(s(vec![x("redefines"), ident(), x("::"), member()])),
            star(r(P::FrameClause)),
            x(";"),
        ]),
    );
    g.insert(
        P::FrameClause,
        c(vec![
            s(vec![
                x("modifies"),
                r(P::FieldTarget),
                star(s(vec![x(","), r(P::FieldTarget)])),
            ]),
            s(vec![x("creates"), ident(), star(s(vec![x(","), ident()]))]),
            s(vec![
                x("deletes"),
                r(P::DeleteTarget),
                star(s(vec![x(","), r(P::DeleteTarget)])),
            ]),
        ]),
    );
    g.insert(
        P::FieldTarget,
        c(vec![
            s(vec![x("self"), x("."), member()]),
            s(vec![ident(), opt(s(vec![x("."), member()]))]),
        ]),
    );
    g.insert(P::DeleteTarget, c(vec![x("self"), ident()]));
    g.insert(P::Block, s(vec![x("{"), r(P::Expression), x("}")]));
}

#[implements("FR-002-AC-2")]
#[implements("FR-002-AC-5")]
#[implements("FR-764-AC-1")]
fn expressions(g: &mut Grammar) {
    g.insert(
        P::HexDigit,
        c(vec![
            literal("0"),
            literal("1"),
            literal("2"),
            literal("3"),
            literal("4"),
            literal("5"),
            literal("6"),
            literal("7"),
            literal("8"),
            literal("9"),
            literal("a"),
            literal("b"),
            literal("c"),
            literal("d"),
            literal("e"),
            literal("f"),
        ]),
    );
    g.insert(
        P::Hex32,
        s(std::iter::once(x("0x"))
            .chain((0..8).map(|_| r(P::HexDigit)))
            .collect()),
    );
    g.insert(
        P::Hex64,
        s(std::iter::once(x("0x"))
            .chain((0..16).map(|_| r(P::HexDigit)))
            .collect()),
    );
    g.insert(
        P::Expression,
        c(vec![
            s(vec![
                x("let"),
                ident(),
                opt(s(vec![x(":"), r(P::TypeReference)])),
                x("="),
                r(P::Expression),
                x("in"),
                r(P::Expression),
            ]),
            s(vec![
                x("if"),
                r(P::Expression),
                x("then"),
                r(P::Expression),
                x("else"),
                r(P::Expression),
            ]),
            r(P::CaseExpression),
            r(P::Implication),
        ]),
    );
    g.insert(
        P::Implication,
        s(vec![
            r(P::Disjunction),
            opt(s(vec![x("implies"), r(P::Implication)])),
        ]),
    );
    g.insert(
        P::Disjunction,
        s(vec![
            r(P::Conjunction),
            star(s(vec![x("or"), r(P::Conjunction)])),
        ]),
    );
    g.insert(
        P::Conjunction,
        s(vec![
            r(P::Comparison),
            star(s(vec![x("and"), r(P::Comparison)])),
        ]),
    );
    g.insert(
        P::Comparison,
        s(vec![
            r(P::Sum),
            opt(s(vec![
                c(vec![x("="), x("!="), x("<"), x("<="), x(">"), x(">=")]),
                r(P::Sum),
            ])),
        ]),
    );
    g.insert(
        P::Sum,
        s(vec![
            r(P::Product),
            star(s(vec![c(vec![x("+"), x("-")]), r(P::Product)])),
        ]),
    );
    g.insert(
        P::Product,
        s(vec![
            r(P::Unary),
            star(s(vec![
                c(vec![x("*"), x("/"), x("div"), x("rem"), x("mod")]),
                r(P::Unary),
            ])),
        ]),
    );
    g.insert(
        P::Unary,
        c(vec![
            s(vec![c(vec![x("not"), x("-")]), r(P::Unary)]),
            // FSpec's `power = postfix, [ '^', signed-int ]` (FSL FR-091
            // "Integer power spelling"): one exponent, never chained.
            s(vec![
                r(P::Postfix),
                opt(s(vec![x("^"), r(P::SignedInteger)])),
            ]),
        ]),
    );
    g.insert(
        P::Postfix,
        s(vec![
            r(P::Primary),
            star(c(vec![
                s(vec![
                    x("."),
                    member(),
                    opt(s(vec![x("("), opt(list(|| r(P::Expression))), x(")")])),
                ]),
                s(vec![x("["), r(P::Expression), x("]")]),
            ])),
        ]),
    );
    g.insert(
        P::ExactNumber,
        c(vec![
            s(vec![
                x("rational"),
                x("("),
                r(P::SignedInteger),
                x(","),
                r(P::SignedInteger),
                x(")"),
            ]),
            s(vec![
                x("decimal"),
                x("("),
                r(P::SignedInteger),
                x(","),
                uint(),
                x(")"),
            ]),
        ]),
    );
    g.insert(
        P::FloatValue,
        c(vec![
            s(vec![
                x("float32"),
                x("("),
                x("bits"),
                x(":"),
                r(P::Hex32),
                x(")"),
            ]),
            s(vec![
                x("float64"),
                x("("),
                x("bits"),
                x(":"),
                r(P::Hex64),
                x(")"),
            ]),
        ]),
    );
    g.insert(
        P::EnumValue,
        s(vec![
            ident(),
            x("::"),
            member(),
            star(s(vec![x("::"), member()])),
        ]),
    );
    g.insert(
        P::ReferenceLiteral,
        s(vec![r(P::QualifiedName), x("#"), text()]),
    );
    g.insert(
        P::CollectionValue,
        s(vec![
            c(vec![
                x("sequence"),
                literal("set"),
                literal("bag"),
                literal("orderedSet"),
            ]),
            x("["),
            opt(list(|| r(P::Expression))),
            x("]"),
        ]),
    );
    g.insert(
        P::MapEntry,
        s(vec![r(P::Expression), x("->"), r(P::Expression)]),
    );
    g.insert(
        P::MapValue,
        s(vec![x("map"), x("["), opt(list(|| r(P::MapEntry))), x("]")]),
    );
    g.insert(P::FieldValue, s(vec![ident(), x(":"), r(P::Expression)]));
    g.insert(
        P::RecordValue,
        s(vec![
            r(P::QualifiedName),
            x("{"),
            r(P::FieldValue),
            star(s(vec![x(","), r(P::FieldValue)])),
            x("}"),
        ]),
    );
    g.insert(
        P::TupleValue,
        s(vec![
            r(P::QualifiedName),
            x("("),
            r(P::Expression),
            star(s(vec![x(","), r(P::Expression)])),
            x(")"),
        ]),
    );
    g.insert(
        P::CollectionCall,
        s(vec![
            Rule::Terminal(Terminal::Peek(&[
                "map",
                "collect",
                "filter",
                "flatMap",
                "only",
                "flatten",
                "dropFirst",
                "fold",
                "reduce",
                "forall",
                "exists",
                "count",
                "sum",
            ])),
            c(vec![
                s(vec![
                    c(vec![x("map"), x("collect"), x("filter"), x("flatMap")]),
                    x("("),
                    ident(),
                    x("in"),
                    r(P::Expression),
                    x(":"),
                    r(P::Expression),
                    x(")"),
                ]),
                // FSpec shared grammar (FR-339): `only` is a keyword spelling in
                // its forms and an identifier elsewhere, so this head reserves
                // nothing.
                s(vec![
                    literal("only"),
                    x("("),
                    ident(),
                    x("in"),
                    r(P::Expression),
                    x(":"),
                    r(P::Expression),
                    x(")"),
                ]),
                s(vec![
                    c(vec![x("flatten"), x("dropFirst")]),
                    x("("),
                    r(P::Expression),
                    x(")"),
                ]),
                s(vec![
                    c(vec![x("fold"), x("reduce")]),
                    x("<"),
                    r(P::QualifiedName),
                    x(">"),
                    x("("),
                    ident(),
                    x(","),
                    ident(),
                    x("in"),
                    r(P::Expression),
                    x(":"),
                    r(P::Expression),
                    opt(s(vec![x(","), x("identity"), x(":"), r(P::Expression)])),
                    x(")"),
                ]),
                s(vec![
                    c(vec![x("forall"), x("exists")]),
                    x("("),
                    ident(),
                    x("in"),
                    r(P::Expression),
                    x(":"),
                    r(P::Expression),
                    x(")"),
                ]),
                s(vec![
                    c(vec![x("count"), x("sum")]),
                    x("<"),
                    r(P::QualifiedName),
                    x(">"),
                    x("("),
                    ident(),
                    x("in"),
                    r(P::Expression),
                    x(":"),
                    r(P::Expression),
                    x(")"),
                ]),
            ]),
        ]),
    );
    g.insert(
        P::PopulationBinder,
        s(vec![
            ident(),
            x("in"),
            r(P::PopulationName),
            opt(s(vec![literal("where"), r(P::Expression)])),
        ]),
    );
    g.insert(
        P::PopulationCall,
        s(vec![
            Rule::Terminal(Terminal::Peek(&[
                "count", "exists", "all", "sum", "only", "seq",
            ])),
            population_call(),
        ]),
    );
    g.insert(
        P::CaseExpression,
        s(vec![
            x("case"),
            r(P::ScrutineeExpression),
            x("{"),
            plus(r(P::CaseArm)),
            x("}"),
        ]),
    );
    g.insert(
        P::CaseArm,
        s(vec![
            r(P::QualifiedName),
            opt(s(vec![x("("), list(|| r(P::CaseBinder)), x(")")])),
            x(":"),
            r(P::Expression),
            x(";"),
        ]),
    );
    g.insert(P::CaseBinder, ident());
    let args = || s(vec![x("("), opt(list(|| r(P::Expression))), x(")")]);
    g.insert(
        P::Primary,
        c(vec![
            x("true"),
            x("false"),
            x("null"),
            x("none"),
            x("absent"),
            x("self"),
            x("result"),
            s(vec![x("protocol"), r(P::QualifiedName)]),
            r(P::ReferenceLiteral),
            r(P::QuantityLiteral),
            decimal_literal(),
            uint(),
            text(),
            r(P::ExactNumber),
            r(P::FloatValue),
            r(P::CollectionValue),
            r(P::MapValue),
            r(P::RecordValue),
            r(P::TupleValue),
            s(vec![
                Rule::Terminal(Terminal::Peek(&[
                    "present",
                    "value",
                    "deref",
                    "ref",
                    "pre",
                    "convert",
                    "allInstances",
                ])),
                c(vec![
                    s(vec![
                        c(vec![
                            x("present"),
                            x("value"),
                            x("deref"),
                            x("ref"),
                            x("pre"),
                        ]),
                        x("("),
                        r(P::Expression),
                        x(")"),
                    ]),
                    s(vec![
                        c(vec![x("convert"), x("allInstances")]),
                        x("<"),
                        r(P::TypeReference),
                        x(">"),
                        x("("),
                        r(P::Expression),
                        x(")"),
                    ]),
                ]),
            ]),
            // Tried before the keyword forms: every nesting level of `((..))` then
            // pays one terminal, not one per keyword alternative.
            s(vec![x("("), r(P::Expression), x(")")]),
            r(P::PopulationCall),
            r(P::CollectionCall),
            s(vec![
                Rule::Terminal(Terminal::Peek(&[
                    "lookup",
                    "size",
                    "contains",
                    "removeOne",
                    "Text",
                    "reaches",
                    "max",
                ])),
                c(vec![
                    s(vec![
                        x("lookup"),
                        x("<"),
                        r(P::TypeReference),
                        x(">"),
                        x("("),
                        r(P::Expression),
                        x(","),
                        r(P::Expression),
                        x(")"),
                        x("absent"),
                        c(vec![
                            literal("undefined"),
                            literal("empty"),
                            literal("refused"),
                        ]),
                    ]),
                    s(vec![
                        x("size"),
                        opt(s(vec![x("<"), r(P::TypeReference), x(">")])),
                        x("("),
                        r(P::Expression),
                        x(")"),
                    ]),
                    s(vec![
                        c(vec![x("contains"), x("removeOne")]),
                        x("("),
                        r(P::Expression),
                        x(","),
                        r(P::Expression),
                        x(")"),
                    ]),
                    // `Text` is also a type keyword, so unlike `UUID` and other
                    // constructor names it cannot pass through the identifier-call
                    // alternative below.
                    s(vec![
                        x("Text"),
                        s(vec![x("("), opt(list(|| r(P::Expression))), x(")")]),
                    ]),
                    s(vec![
                        x("reaches"),
                        x("("),
                        r(P::Expression),
                        x(","),
                        r(P::Expression),
                        x(","),
                        r(P::QualifiedName),
                        x(")"),
                    ]),
                    // FR-701-AC-3: `max` is a reserved word elsewhere in the
                    // language, but is also the spelling of the Set/Bag fold step.
                    s(vec![x("max"), args()]),
                ]),
            ]),
            s(vec![ident(), args()]),
            // `qualified-name '(' ')'`: the empty call of a qualified name
            // (FSpec FR-339-AC-1). A nonempty one is a `TupleValue` and an
            // unqualified one the identifier call above. It precedes
            // `EnumValue`, which would otherwise take the name and leave the
            // `(`; no alternative between `TupleValue` and here admits a
            // name followed by `::`, so `EnumValue` keeps every match it had.
            s(vec![
                r(P::QualifiedName),
                x("("),
                Rule::Terminal(Terminal::EmptyCallEnd {
                    namespace: &["filament", "::", "value", "::", "ieee", "::"],
                    names: &["sqrt", "fma", "numericEqual", "totalOrder", "bitIdentical"],
                }),
            ]),
            r(P::EnumValue),
            r(P::QualifiedName),
        ]),
    );
    scrutinee_rules(g);
    hyper_expression_rules(g);
}

/// The three shapes of a population-valued form (FR-139), after the guard
/// that keeps every other primary from trying them.
fn population_call() -> Rule {
    c(vec![
        s(vec![
            c(vec![x("count"), x("exists"), x("all")]),
            x("("),
            r(P::PopulationBinder),
            x(")"),
        ]),
        s(vec![
            c(vec![x("sum"), literal("only")]),
            x("("),
            r(P::PopulationBinder),
            x(":"),
            r(P::Expression),
            x(")"),
        ]),
        s(vec![
            literal("seq"),
            x("("),
            ident(),
            x("in"),
            r(P::Expression),
            x(".."),
            r(P::Expression),
            x(":"),
            r(P::Expression),
            x(")"),
        ]),
    ])
}

/// Derive the scrutinee precedence tree from the ordinary expression rules.
/// Only unbracketed expression edges are restricted. Primary's delimited
/// operands (parentheses, calls, indexes and constructors) keep ordinary
/// expressions, so their records are admitted. Separate productions preserve
/// the interpreter's production/position memo key (FR-256).
fn scrutinee_rules(g: &mut Grammar) {
    const PAIRS: &[(P, P)] = &[
        (P::Expression, P::ScrutineeExpression),
        (P::Implication, P::ScrutineeImplication),
        (P::Disjunction, P::ScrutineeDisjunction),
        (P::Conjunction, P::ScrutineeConjunction),
        (P::Comparison, P::ScrutineeComparison),
        (P::Sum, P::ScrutineeSum),
        (P::Product, P::ScrutineeProduct),
        (P::Unary, P::ScrutineeUnary),
        (P::Postfix, P::ScrutineePostfix),
        (P::Primary, P::ScrutineePrimary),
    ];
    for &(base, restricted) in PAIRS {
        let rule = g.get(&base).expect("expression rule was installed");
        // Postfix's Primary edge is unbracketed; its later Expression
        // operands are indexes or call arguments and remain unrestricted.
        let restricted_rule = if base == P::Postfix {
            let Rule::Sequence(rules) = rule else {
                unreachable!("postfix is a sequence")
            };
            s(rules
                .iter()
                .enumerate()
                .map(|(index, rule)| copy_rule(rule, PAIRS, index != 0, true))
                .collect())
        } else {
            copy_rule(rule, PAIRS, base == P::Primary, true)
        };
        g.insert(restricted, restricted_rule);
    }
}

/// Copy `rule`, replacing each reference to a base production in `pairs` by
/// its counterpart. A `delimited` copy keeps every reference as written, and
/// `drop_records` leaves record constructors out of a choice.
fn copy_rule(rule: &Rule, pairs: &[(P, P)], delimited: bool, drop_records: bool) -> Rule {
    match rule {
        Rule::Terminal(terminal) => Rule::Terminal(terminal.clone()),
        Rule::Production(production) => r(if delimited {
            *production
        } else {
            pairs
                .iter()
                .find_map(|(base, restricted)| (base == production).then_some(*restricted))
                .unwrap_or(*production)
        }),
        Rule::Sequence(rules) => s(rules
            .iter()
            .map(|rule| copy_rule(rule, pairs, delimited, drop_records))
            .collect()),
        Rule::Choice(rules) => c(rules
            .iter()
            .filter(|rule| !(drop_records && matches!(rule, Rule::Production(P::RecordValue))))
            .map(|rule| copy_rule(rule, pairs, delimited, drop_records))
            .collect()),
        Rule::Optional(rule) => opt(copy_rule(rule, pairs, delimited, drop_records)),
        Rule::Repeat {
            rule,
            minimum,
            commit_on_progress,
        } => Rule::Repeat {
            rule: Box::new(copy_rule(rule, pairs, delimited, drop_records)),
            minimum: *minimum,
            commit_on_progress: *commit_on_progress,
        },
    }
}

/// Derive the expression tree a `hyper` clause reads its `match` block and
/// its `holds` conditions with. It is the ordinary expression tree with two
/// additions: an indexed read `e @ t` binds tighter than every operator and
/// looser than member navigation, and a step label `t.step.op` and the
/// `stutter` label are primaries.
/// Every reference inside the copy, including a bracketed operand, stays in
/// the copy, so a read or label is admitted wherever the ordinary tree admits
/// a postfix or a primary.
fn hyper_expression_rules(g: &mut Grammar) {
    const PAIRS: &[(P, P)] = &[
        (P::Expression, P::HyperExpression),
        (P::Implication, P::HyperImplication),
        (P::Disjunction, P::HyperDisjunction),
        (P::Conjunction, P::HyperConjunction),
        (P::Comparison, P::HyperComparison),
        (P::Sum, P::HyperSum),
        (P::Product, P::HyperProduct),
        (P::Unary, P::HyperUnary),
        (P::Postfix, P::HyperPostfix),
        (P::Primary, P::HyperPrimary),
    ];
    for &(base, hyper) in PAIRS {
        let rule = g.get(&base).expect("expression rule was installed");
        let copied = copy_rule(rule, PAIRS, false, false);
        let rule = match (base, copied) {
            (P::Unary, Rule::Choice(mut alternatives)) => {
                // `e @ t` is admitted wherever a postfix is, including as
                // the base of a power: `v.l @ a ^ 2` is `(v.l @ a) ^ 2`.
                let Some(Rule::Sequence(mut power)) = alternatives.pop() else {
                    unreachable!("the last unary alternative is the power sequence")
                };
                let base = std::mem::replace(&mut power[0], r(P::IndexedRead));
                power[0] = c(vec![r(P::IndexedRead), base]);
                alternatives.push(s(power));
                c(alternatives)
            }
            (P::Primary, Rule::Choice(mut alternatives)) => {
                alternatives.insert(0, literal("stutter"));
                alternatives.insert(0, r(P::StepLabel));
                c(alternatives)
            }
            (_, copied) => copied,
        };
        g.insert(hyper, rule);
    }
}

#[implements("FR-230-AC-73", "FR-230-AC-76")]
fn temporal(g: &mut Grammar) {
    g.insert(
        P::Activation,
        c(vec![
            s(vec![x("on"), x("origin")]),
            s(vec![
                x("on"),
                x("each"),
                bound_parameter(),
                // The guard reads the same expression trees as a `holds`
                // condition, so a hyper-only form in it is refused by the
                // same S2 rule, not as a syntax error (FR-612).
                opt(c(vec![
                    s(vec![x("when"), x("("), r(P::Expression), x(")")]),
                    s(vec![x("when"), x("("), r(P::HyperExpression), x(")")]),
                ])),
            ]),
        ]),
    );
    g.insert(
        P::Capture,
        s(vec![
            x("capture"),
            r(P::Parameter),
            x("="),
            r(P::Expression),
            x(";"),
        ]),
    );
    g.insert(
        P::Fairness,
        s(vec![
            x("fair"),
            opt(c(vec![x("weak"), x("strong")])),
            opt(c(vec![x("whole"), x("each")])),
            r(P::QualifiedName),
            x(";"),
        ]),
    );
    g.insert(
        P::TerminalDeclaration,
        s(vec![
            literal("terminal"),
            ident(),
            x("using"),
            ident(),
            x("on"),
            ident(),
            c(vec![s(vec![x("when"), r(P::Block)]), x("any")]),
            x(";"),
        ]),
    );
    // A bracketed interval uses one kind of bound at both ends (FR-393),
    // and a step bound fits `u64` (FR-325). The grammar admits any unsigned
    // integer and, at the upper end, the other kind's bound, so that the
    // parser's interval check refuses each at that bound's own span
    // (`parser::interval_bounds`), rather than wherever the ordered choice
    // happened to stop.
    g.insert(
        P::StateGraphClaim,
        c(vec![
            s(vec![
                x("possible"),
                ident(),
                x("using"),
                ident(),
                opt(s(vec![x("over"), bound_parameter()])),
                r(P::StateGraphBody),
            ]),
            s(vec![
                x("always"),
                x("possible"),
                ident(),
                x("using"),
                ident(),
                opt(s(vec![x("over"), bound_parameter()])),
                opt(s(vec![
                    x("from"),
                    x("("),
                    r(P::StateGraphPredicate),
                    x(")"),
                ])),
                r(P::StateGraphBody),
            ]),
            s(vec![
                x("unique"),
                x("path"),
                ident(),
                x("using"),
                ident(),
                opt(s(vec![x("over"), bound_parameter()])),
                x("from"),
                x("("),
                r(P::StateGraphPredicate),
                x(")"),
                x("to"),
                x("("),
                r(P::StateGraphPredicate),
                x(")"),
                x(";"),
            ]),
        ]),
    );
    g.insert(
        P::StateGraphBody,
        s(vec![
            x("{"),
            star(r(P::Fairness)),
            r(P::StateGraphPredicate),
            x("}"),
        ]),
    );
    // FSpec's `graph-predicate`. A predicate that derives as an `expr` is
    // read as that `expr` (the first alternative, taken only where the
    // predicate ends); the `let`, `if` and graph alternatives apply to a
    // phrase that does not. The graph levels read a temporal operator at any
    // operand position so the checker can refuse it at its span.
    g.insert(
        P::StateGraphPredicate,
        c(vec![
            s(vec![
                r(P::Expression),
                Rule::Terminal(Terminal::Peek(&["}", ")", "else"])),
            ]),
            s(vec![
                x("let"),
                ident(),
                x("="),
                r(P::Expression),
                x("in"),
                r(P::StateGraphPredicate),
            ]),
            s(vec![
                x("if"),
                r(P::Expression),
                x("then"),
                r(P::StateGraphPredicate),
                x("else"),
                r(P::StateGraphPredicate),
            ]),
            r(P::StateGraphImplication),
        ]),
    );
    g.insert(
        P::StateGraphImplication,
        s(vec![
            r(P::StateGraphDisjunction),
            opt(s(vec![x("implies"), r(P::StateGraphImplication)])),
        ]),
    );
    g.insert(
        P::StateGraphDisjunction,
        s(vec![
            r(P::StateGraphConjunction),
            star(s(vec![x("or"), r(P::StateGraphConjunction)])),
        ]),
    );
    g.insert(
        P::StateGraphConjunction,
        s(vec![
            r(P::StateGraphRelation),
            star(s(vec![x("and"), r(P::StateGraphRelation)])),
        ]),
    );
    // At most one binary temporal operator, as `temporal-relation`.
    g.insert(
        P::StateGraphRelation,
        s(vec![
            r(P::StateGraphUnary),
            opt(s(vec![
                temporal_binary(),
                opt(r(P::Interval)),
                r(P::StateGraphUnary),
            ])),
        ]),
    );
    g.insert(
        P::StateGraphUnary,
        c(vec![
            r(P::Comparison),
            s(vec![x("not"), r(P::StateGraphUnary)]),
            s(vec![
                temporal_unary(),
                opt(r(P::Interval)),
                r(P::StateGraphUnary),
            ]),
            s(vec![x("("), r(P::StateGraphPredicate), x(")")]),
        ]),
    );
    g.insert(
        P::Interval,
        s(vec![
            x("["),
            uint(),
            x(","),
            c(vec![r(P::QuantityLiteral), uint(), x("*")]),
            x("]"),
        ]),
    );
    // `timed-interval = ( '[' | '(' ), quantity-literal, ',',
    // quantity-literal, ( ']' | ')' )`. A `(` opens one only when a
    // quantity literal follows it (the shared grammar's second-token rule).
    g.insert(
        P::TimedInterval,
        s(vec![
            c(vec![x("["), x("(")]),
            r(P::QuantityLiteral),
            x(","),
            c(vec![r(P::QuantityLiteral), uint(), x("*")]),
            c(vec![x("]"), x(")")]),
        ]),
    );
    // `time-decl`, `time-invariant`, `clock-bound` and `urgent-decl`. The
    // words `time`, `urgent`, `dense`, `tick` and `period` are contextual:
    // reserved nowhere, so they stay identifiers outside these heads.
    g.insert(
        P::TimeDeclaration,
        s(vec![
            literal("time"),
            ident(),
            opt(s(vec![x("::"), member()])),
            c(vec![
                literal("dense"),
                s(vec![
                    literal("tick"),
                    r(P::QualifiedName),
                    literal("period"),
                    r(P::QuantityLiteral),
                ]),
            ]),
            x("unit"),
            r(P::QualifiedName),
            x(";"),
        ]),
    );
    g.insert(
        P::TimeInvariant,
        s(vec![
            literal("time"),
            x("invariant"),
            ident(),
            x("when"),
            r(P::Block),
            x("{"),
            c(vec![r(P::ClockBound), r(P::QuantifiedClockBound)]),
            star(s(vec![
                x("and"),
                c(vec![r(P::ClockBound), r(P::QuantifiedClockBound)]),
            ])),
            x("}"),
        ]),
    );
    g.insert(
        P::ClockBound,
        s(vec![
            r(P::Postfix),
            c(vec![x("<"), x("<=")]),
            r(P::QuantityLiteral),
        ]),
    );
    g.insert(
        P::QuantifiedClockBound,
        s(vec![
            c(vec![x("forall"), x("exists")]),
            x("("),
            ident(),
            x("in"),
            r(P::Expression),
            x(":"),
            r(P::Postfix),
            c(vec![x("<"), x("<=")]),
            r(P::QuantityLiteral),
            x(")"),
        ]),
    );
    g.insert(
        P::UrgentDeclaration,
        s(vec![
            literal("urgent"),
            ident(),
            c(vec![s(vec![x("when"), r(P::Block)]), r(P::QualifiedName)]),
            x(";"),
        ]),
    );
    // `taskset-decl`, `task`, `signed-quantity` and `schedulability-clause`
    // (FSpec FR-419). Every word they introduce is contextual, so no keyword
    // is reserved; `on` is the one reserved word they use.
    g.insert(
        P::TasksetDeclaration,
        s(vec![
            literal("taskset"),
            ident(),
            x("{"),
            star(r(P::Task)),
            x("}"),
        ]),
    );
    g.insert(
        P::Task,
        s(vec![
            literal("task"),
            ident(),
            c(vec![literal("periodic"), literal("sporadic")]),
            r(P::SignedQuantity),
            literal("deadline"),
            r(P::SignedQuantity),
            opt(s(vec![literal("bcet"), r(P::SignedQuantity)])),
            literal("wcet"),
            r(P::SignedQuantity),
            opt(s(vec![literal("priority"), uint()])),
            opt(s(vec![literal("jitter"), r(P::SignedQuantity)])),
            opt(s(vec![literal("blocking"), r(P::SignedQuantity)])),
            c(vec![
                s(vec![
                    literal("lo"),
                    opt(s(vec![literal("wcet_hi"), r(P::SignedQuantity)])),
                ]),
                s(vec![
                    literal("hi"),
                    literal("wcet_hi"),
                    r(P::SignedQuantity),
                ]),
            ]),
            x(";"),
        ]),
    );
    g.insert(
        P::SignedQuantity,
        s(vec![opt(x("-")), r(P::QuantityLiteral)]),
    );
    g.insert(
        P::SchedulableDeclaration,
        s(vec![
            literal("schedulable"),
            ident(),
            x("on"),
            ident(),
            literal("under"),
            c(vec![
                literal("fixed_priority"),
                literal("edf"),
                literal("amc"),
            ]),
            x(";"),
        ]),
    );
    g.insert(
        P::ResponseDeclaration,
        s(vec![
            literal("response"),
            ident(),
            x("on"),
            ident(),
            x("."),
            ident(),
            x("<="),
            r(P::QuantityLiteral),
            literal("under"),
            literal("fixed_priority"),
            x(";"),
        ]),
    );
    // `release-decl`. `release` is the reserved temporal operator (`until`,
    // `release`, `since`, `triggered`), so the head is the reserved word, not a
    // contextual one. The operator is infix and follows an operand, a
    // declaration head never does, so the two never compete for a position.
    g.insert(
        P::ReleaseDeclaration,
        s(vec![
            x("release"),
            ident(),
            x("."),
            ident(),
            x("on"),
            r(P::QualifiedName),
            x(";"),
        ]),
    );
    // `mode-switch-decl`. `mode` keeps its reservation and begins this
    // declaration only at declaration level; inside a `hybrid` body it begins
    // `initial-entry` and `hybrid-mode`, which are not declarations. `hi` is a
    // keyword spelling here and in `task` only and an identifier elsewhere.
    // There is no `lo` form (FSpec FR-419 defines no return to `LO`).
    g.insert(
        P::ModeSwitchDeclaration,
        s(vec![
            x("mode"),
            ident(),
            literal("hi"),
            x("on"),
            r(P::QualifiedName),
            x(";"),
        ]),
    );
    g.insert(
        P::TemporalClause,
        s(vec![
            x("temporal"),
            ident(),
            x("using"),
            ident(),
            x("over"),
            bound_parameter(),
            opt(s(vec![x("clock"), text()])),
            r(P::Activation),
            x("{"),
            star(r(P::Fairness)),
            star(r(P::Capture)),
            r(P::TemporalExpression),
            x("}"),
        ]),
    );
    g.insert(P::TemporalExpression, r(P::TemporalImplication));
    g.insert(
        P::TemporalImplication,
        s(vec![
            r(P::TemporalDisjunction),
            opt(s(vec![x("implies"), r(P::TemporalImplication)])),
        ]),
    );
    g.insert(
        P::TemporalDisjunction,
        s(vec![
            r(P::TemporalConjunction),
            star(s(vec![x("or"), r(P::TemporalConjunction)])),
        ]),
    );
    g.insert(
        P::TemporalConjunction,
        s(vec![
            r(P::TemporalRelation),
            star(s(vec![x("and"), r(P::TemporalRelation)])),
        ]),
    );
    // An operator's interval is a choice, not an option: a `(` after an
    // operator either opens a timed interval or is its parenthesized
    // operand, and only the whole alternative can tell (FR-393).
    let interval = || c(vec![r(P::Interval), r(P::TimedInterval)]);
    let binary = || c(vec![x("until"), x("release"), x("since"), x("triggered")]);
    let unary = || {
        c(vec![
            x("eventually"),
            x("always"),
            x("once"),
            x("historically"),
        ])
    };
    g.insert(
        P::TemporalRelation,
        s(vec![
            r(P::TemporalUnary),
            opt(c(vec![
                s(vec![binary(), interval(), r(P::TemporalUnary)]),
                s(vec![binary(), r(P::TemporalUnary)]),
            ])),
        ]),
    );
    g.insert(
        P::TemporalUnary,
        c(vec![
            s(vec![x("not"), r(P::TemporalUnary)]),
            s(vec![unary(), interval(), r(P::TemporalUnary)]),
            s(vec![unary(), r(P::TemporalUnary)]),
            r(P::TemporalPrimary),
        ]),
    );
    g.insert(
        P::TemporalPrimary,
        c(vec![
            x("true"),
            x("false"),
            s(vec![x("("), r(P::TemporalExpression), x(")")]),
            r(P::AggregateAtom),
            s(vec![x("holds"), x("("), r(P::Expression), x(")")]),
            s(vec![x("holds"), x("("), r(P::HyperExpression), x(")")]),
        ]),
    );
    g.insert(
        P::AggregateAtom,
        s(vec![
            r(P::AggregateTerm),
            c(vec![x("<"), x("<="), x("="), x(">="), x(">")]),
            r(P::Sum),
        ]),
    );
    g.insert(
        P::AggregateTerm,
        s(vec![
            r(P::AggregateKind),
            opt(s(vec![literal("of"), r(P::Expression)])),
            opt(s(vec![
                literal("where"),
                literal("holds"),
                x("("),
                r(P::Expression),
                x(")"),
            ])),
            literal("over"),
            literal("past"),
            r(P::PastWindow),
            opt(s(vec![literal("min_count"), uint()])),
        ]),
    );
    g.insert(
        P::AggregateKind,
        c(vec![
            literal("count"),
            literal("sum"),
            literal("min"),
            literal("max"),
            s(vec![
                literal("fraction"),
                literal("holds"),
                x("("),
                r(P::Expression),
                x(")"),
            ]),
            s(vec![literal("quantile"), r(P::ExactValue)]),
        ]),
    );
    g.insert(
        P::PastWindow,
        s(vec![x("["), r(P::Horizon), x(","), r(P::Horizon), x("]")]),
    );
}

fn protocol(g: &mut Grammar) {
    g.insert(
        P::RoleLifetime,
        c(vec![
            x("workflow"),
            x("scope"),
            s(vec![x("until"), x("("), r(P::Expression), x(")")]),
        ]),
    );
    g.insert(
        P::Role,
        c(vec![
            s(vec![
                opt(contextual("observe")),
                x("role"),
                ident(),
                x("on"),
                r(P::QualifiedName),
                x(";"),
            ]),
            s(vec![
                opt(contextual("observe")),
                x("role"),
                ident(),
                x("each"),
                r(P::QualifiedName),
                x("from"),
                ident(),
                x("max"),
                uint(),
                x("lifetime"),
                r(P::RoleLifetime),
                x(";"),
            ]),
        ]),
    );
    g.insert(
        P::Relationship,
        s(vec![
            x("relationship"),
            ident(),
            x("="),
            r(P::ModelName),
            x(";"),
        ]),
    );
    g.insert(
        P::Ordering,
        c(vec![
            x("unordered"),
            s(vec![x("fifo"), x("by"), bound_parameter(), r(P::Block)]),
        ]),
    );
    g.insert(
        P::DeliveryPolicy,
        c(vec![
            literal("unknown"),
            x("at-most-once"),
            x("at-least-once"),
            x("exactly-once-premise"),
            r(P::DeliveryInterval),
        ]),
    );
    g.insert(
        P::DeliveryInterval,
        s(vec![x("["), uint(), x(","), uint(), x("]")]),
    );
    g.insert(
        P::Capacity,
        c(vec![
            bound(),
            s(vec![x("symbolic"), x("("), ident(), x(")")]),
        ]),
    );
    g.insert(
        P::OverflowPolicy,
        c(vec![
            x("reject"),
            x("block"),
            s(vec![
                x("loss"),
                c(vec![literal("head"), literal("tail"), literal("new")]),
            ]),
        ]),
    );
    g.insert(
        P::Channel,
        s(vec![
            x("channel"),
            ident(),
            x("from"),
            ident(),
            x("to"),
            ident(),
            opt(s(vec![x("via"), ident()])),
            x("carries"),
            r(P::TypeReference),
            x("ordering"),
            r(P::Ordering),
            x("delivery"),
            r(P::DeliveryPolicy),
            x("capacity"),
            r(P::Capacity),
            x("overflow"),
            r(P::OverflowPolicy),
            x(";"),
        ]),
    );
    g.insert(
        P::ProtocolRequirement,
        s(vec![
            x("requires"),
            x("temporal"),
            ident(),
            star(s(vec![x("::"), ident()])),
            x(";"),
        ]),
    );
    g.insert(
        P::NodeReference,
        s(vec![ident(), star(s(vec![x("::"), ident()]))]),
    );
    g.insert(
        P::Compensation,
        s(vec![
            x("compensate"),
            ident(),
            x("for"),
            r(P::NodeReference),
            x("as"),
            bound_parameter(),
            x("by"),
            ident(),
            x("on"),
            r(P::OperationName),
            x("using"),
            ident(),
            x("clock"),
            text(),
            x("{"),
            star(r(P::Capture)),
            x("activate"),
            x("first"),
            bound_parameter(),
            x("when"),
            r(P::Block),
            x("{"),
            star(r(P::Capture)),
            x("}"),
            x("within"),
            r(P::Interval),
            x(";"),
            x("attempts"),
            bound(),
            x("of"),
            r(P::TypeName),
            x(";"),
            x("retry"),
            x("("),
            r(P::Parameter),
            x(","),
            r(P::Parameter),
            x(")"),
            r(P::Block),
            x(";"),
            x("commit"),
            c(vec![r(P::NodeReference), x("never")]),
            x(";"),
            x("recover"),
            bound_parameter(),
            r(P::Block),
            x(";"),
            x("}"),
        ]),
    );
    g.insert(
        P::ProtocolTerminal,
        s(vec![
            literal("terminal"),
            c(vec![s(vec![x("when"), r(P::Block)]), x("any")]),
            x(";"),
        ]),
    );
    g.insert(
        P::ProtocolScheduling,
        s(vec![literal("scheduling"), literal("adversarial"), x(";")]),
    );
    g.insert(
        P::Visibility,
        s(vec![
            x("visible"),
            x("("),
            opt(list(|| r(P::Expression))),
            x(")"),
        ]),
    );
    g.insert(
        P::Sequence,
        s(vec![
            x("sequence"),
            ident(),
            x("{"),
            star(r(P::Control)),
            x("}"),
        ]),
    );
    g.insert(
        P::Case,
        s(vec![
            x("case"),
            ident(),
            x("when"),
            r(P::Block),
            r(P::Control),
        ]),
    );
    g.insert(
        P::Choice,
        s(vec![
            x("choice"),
            ident(),
            x("by"),
            ident(),
            r(P::Visibility),
            x("{"),
            r(P::Case),
            r(P::Case),
            star(r(P::Case)),
            x("}"),
        ]),
    );
    g.insert(P::Branch, s(vec![x("branch"), ident(), r(P::Control)]));
    g.insert(
        P::JoinPolicy,
        c(vec![
            x("all"),
            x("any"),
            s(vec![x("quorum"), x("("), bound(), x(")")]),
            s(vec![x("predicate"), x("("), ident(), x(")")]),
        ]),
    );
    g.insert(
        P::Parallel,
        s(vec![
            x("parallel"),
            ident(),
            opt(r(P::MemoryClause)),
            x("{"),
            r(P::Branch),
            r(P::Branch),
            star(r(P::Branch)),
            x("}"),
            x("join"),
            r(P::JoinPolicy),
            x("["),
            list(ident),
            x("]"),
            opt(s(vec![
                x("outstanding"),
                c(vec![x("continue"), x("cancel")]),
            ])),
            x(";"),
        ]),
    );
    let loop_proof = || s(vec![x("invariant"), r(P::Block), x("variant"), r(P::Block)]);
    g.insert(
        P::Repetition,
        s(vec![
            x("repeat"),
            ident(),
            x("by"),
            ident(),
            r(P::Visibility),
            c(vec![
                s(vec![
                    x("max"),
                    bound(),
                    opt(loop_proof()),
                    x("while"),
                    r(P::Block),
                    r(P::Control),
                    x("exhausted"),
                    r(P::Control),
                ]),
                s(vec![
                    opt(loop_proof()),
                    x("while"),
                    r(P::Block),
                    r(P::Control),
                ]),
            ]),
        ]),
    );
    g.insert(
        P::AwaitControl,
        s(vec![
            x("await"),
            ident(),
            x("after"),
            r(P::NodeReference),
            x("using"),
            ident(),
            x("clock"),
            text(),
            x("within"),
            r(P::Interval),
            x("match"),
            r(P::EventNode),
            x("then"),
            r(P::Control),
            x("timeout"),
            r(P::Control),
        ]),
    );
    g.insert(
        P::Related,
        s(vec![
            x("related"),
            x("by"),
            ident(),
            x("("),
            r(P::Expression),
            x(","),
            r(P::Expression),
            x(")"),
        ]),
    );
    let event_tail = || {
        s(vec![
            x("as"),
            bound_parameter(),
            star(r(P::Related)),
            r(P::Block),
            x(";"),
        ])
    };
    g.insert(
        P::EventNode,
        c(vec![
            s(vec![
                contextual("recommend"),
                ident(),
                x("by"),
                ident(),
                x("on"),
                r(P::OperationName),
                x("contracts"),
                x("["),
                opt(list(ident)),
                x("]"),
                x("as"),
                bound_parameter(),
                star(r(P::Related)),
                r(P::Block),
                x(";"),
            ]),
            s(vec![x("send"), ident(), x("via"), ident(), event_tail()]),
            s(vec![
                x("receive"),
                ident(),
                x("via"),
                ident(),
                x("of"),
                r(P::NodeReference),
                event_tail(),
            ]),
            s(vec![
                x("attempt"),
                ident(),
                x("by"),
                ident(),
                x("on"),
                r(P::OperationName),
                opt(s(vec![x("ordering"), r(P::MemoryOrder)])),
                x("contracts"),
                x("["),
                opt(list(ident)),
                x("]"),
                event_tail(),
            ]),
            s(vec![
                x("effect"),
                ident(),
                x("of"),
                r(P::NodeReference),
                event_tail(),
            ]),
            s(vec![
                x("event"),
                ident(),
                x("by"),
                ident(),
                opt(s(vec![x("for"), r(P::NodeReference)])),
                event_tail(),
            ]),
        ]),
    );
    g.insert(
        P::Check,
        s(vec![
            x("check"),
            ident(),
            x("using"),
            ident(),
            r(P::Block),
            x(";"),
        ]),
    );
    g.insert(
        P::Commit,
        s(vec![
            x("commit"),
            ident(),
            x("by"),
            ident(),
            x("as"),
            bound_parameter(),
            r(P::Block),
            x(";"),
        ]),
    );
    g.insert(
        P::Control,
        c(vec![
            s(vec![opt(contextual("observe")), r(P::Sequence)]),
            s(vec![opt(contextual("observe")), r(P::Choice)]),
            s(vec![opt(contextual("observe")), r(P::Parallel)]),
            s(vec![opt(contextual("observe")), r(P::Repetition)]),
            s(vec![opt(contextual("observe")), r(P::AwaitControl)]),
            s(vec![opt(contextual("observe")), r(P::EventNode)]),
            s(vec![opt(contextual("observe")), r(P::Check)]),
            s(vec![opt(contextual("observe")), r(P::Commit)]),
            s(vec![opt(contextual("observe")), r(P::Fence)]),
        ]),
    );
    g.insert(
        P::MemoryClause,
        s(vec![
            literal("memory"),
            c(vec![literal("sc"), literal("tso"), literal("ra")]),
        ]),
    );
    g.insert(
        P::MemoryOrder,
        c(vec![
            literal("relaxed"),
            literal("acquire"),
            x("release"),
            literal("acq_rel"),
            literal("seq_cst"),
        ]),
    );
    g.insert(
        P::FenceOrder,
        c(vec![
            literal("acquire"),
            x("release"),
            literal("acq_rel"),
            literal("seq_cst"),
        ]),
    );
    g.insert(
        P::Fence,
        s(vec![
            literal("fence"),
            ident(),
            x("ordering"),
            r(P::FenceOrder),
            x(";"),
        ]),
    );
    g.insert(
        P::Refinement,
        s(vec![
            literal("refinement"),
            ident(),
            x("using"),
            ident(),
            literal("abstract"),
            ident(),
            opt(s(vec![x("::"), member()])),
            literal("concrete"),
            ident(),
            x("{"),
            star(c(vec![
                r(P::PopulationRow),
                r(P::ObjectRow),
                r(P::StepRow),
                r(P::HistoryRow),
                r(P::FairnessRow),
            ])),
            x("}"),
        ]),
    );
    g.insert(
        P::PopulationRow,
        s(vec![
            literal("population"),
            r(P::PopulationName),
            x("from"),
            r(P::PopulationName),
            x(";"),
        ]),
    );
    g.insert(
        P::ObjectRow,
        s(vec![
            literal("object"),
            r(P::TypeName),
            x("from"),
            r(P::TypeName),
            x("{"),
            star(r(P::FieldRow)),
            x("}"),
        ]),
    );
    g.insert(
        P::FieldRow,
        s(vec![member(), x("="), r(P::Expression), x(";")]),
    );
    g.insert(
        P::HistoryRow,
        s(vec![
            literal("history"),
            r(P::TypeName),
            x("."),
            member(),
            x(":"),
            r(P::TypeReference),
            x("="),
            r(P::HistoryLiteral),
            x("{"),
            star(r(P::HistoryUpdate)),
            x("}"),
        ]),
    );
    g.insert(
        P::HistoryUpdate,
        s(vec![
            x("on"),
            r(P::OperationName),
            x(":"),
            r(P::Expression),
            x(";"),
        ]),
    );
    g.insert(
        P::HistoryLiteral,
        c(vec![
            r(P::SignedInteger),
            x("true"),
            x("false"),
            x("none"),
            text(),
            r(P::ExactNumber),
            r(P::QualifiedName),
        ]),
    );
    g.insert(
        P::FairnessRow,
        s(vec![
            c(vec![literal("assume"), literal("ensure")]),
            x("fair"),
            c(vec![x("weak"), x("strong")]),
            opt(c(vec![x("each"), x("whole")])),
            r(P::OperationName),
            x(";"),
        ]),
    );
    g.insert(
        P::StepRow,
        s(vec![
            literal("step"),
            r(P::StepSource),
            x("->"),
            r(P::StepTarget),
            x(";"),
        ]),
    );
    g.insert(
        P::StepSource,
        c(vec![
            s(vec![literal("memory"), ident()]),
            s(vec![
                opt(c(vec![
                    literal("fork"),
                    x("join"),
                    literal("cend"),
                    literal("cfail"),
                    literal("ctimeout"),
                    literal("cexpire"),
                    literal("duplicate"),
                    literal("lose"),
                    literal("spawn"),
                    literal("retire"),
                    x("activate"),
                ])),
                r(P::QualifiedName),
            ]),
        ]),
    );
    g.insert(P::StepArgument, c(vec![literal("_"), r(P::Expression)]));
    g.insert(
        P::StepTarget,
        c(vec![
            literal("stutter"),
            x("any"),
            s(vec![
                literal("node"),
                r(P::QualifiedName),
                opt(s(vec![
                    x("("),
                    r(P::StepArgument),
                    star(s(vec![x(","), r(P::StepArgument)])),
                    x(")"),
                ])),
            ]),
            s(vec![
                r(P::OperationName),
                x("("),
                r(P::Expression),
                star(s(vec![x(","), r(P::StepArgument)])),
                x(")"),
            ]),
        ]),
    );
    g.insert(
        P::Finish,
        s(vec![
            x("finish"),
            ident(),
            x("as"),
            bound_parameter(),
            r(P::Block),
            x(";"),
        ]),
    );
    g.insert(
        P::ProtocolClause,
        s(vec![
            x("protocol"),
            ident(),
            x("using"),
            ident(),
            x("over"),
            bound_parameter(),
            r(P::Activation),
            x("{"),
            star(r(P::Capture)),
            plus(r(P::Role)),
            star(r(P::Relationship)),
            star(r(P::Channel)),
            star(c(vec![r(P::ProtocolRequirement), r(P::Compensation)])),
            star(c(vec![r(P::ProtocolTerminal), r(P::ProtocolScheduling)])),
            x("run"),
            r(P::Control),
            r(P::Finish),
            x("}"),
        ]),
    );
}

fn analysis(g: &mut Grammar) {
    abstraction(g);
    g.insert(
        P::ExecutionBinding,
        s(vec![ident(), x(":"), r(P::QualifiedName)]),
    );
    g.insert(
        P::RelationClause,
        s(vec![
            x("relation"),
            ident(),
            x("using"),
            ident(),
            x("over"),
            x("("),
            r(P::ExecutionBinding),
            x(","),
            r(P::ExecutionBinding),
            star(s(vec![x(","), r(P::ExecutionBinding)])),
            x(")"),
            r(P::Block),
        ]),
    );
    g.insert(
        P::TraceDomain,
        s(vec![
            ident(),
            x("in"),
            r(P::QualifiedName),
            x("bounded"),
            uint(),
        ]),
    );
    g.insert(
        P::BehavioursDomain,
        s(vec![
            literal("behaviours"),
            opt(s(vec![
                x("("),
                opt(s(vec![
                    r(P::Parameter),
                    star(s(vec![x(","), r(P::Parameter)])),
                ])),
                x(")"),
            ])),
        ]),
    );
    g.insert(
        P::Quantifier,
        s(vec![
            c(vec![x("forall"), x("exists")]),
            x("trace"),
            ident(),
            opt(s(vec![x("of"), ident(), star(r(P::Fairness))])),
        ]),
    );
    g.insert(
        P::AlignSkip,
        s(vec![
            literal("align"),
            literal("skip"),
            x("{"),
            opt(list(|| r(P::QualifiedName))),
            x("}"),
        ]),
    );
    g.insert(
        P::MatchBlock,
        s(vec![x("match"), x("{"), r(P::HyperExpression), x("}")]),
    );
    g.insert(
        P::StepLabel,
        s(vec![
            ident(),
            x("."),
            literal("step"),
            x("."),
            c(vec![
                literal("op"),
                literal("receiver"),
                s(vec![r(P::QualifiedName), x("."), member()]),
            ]),
        ]),
    );
    g.insert(P::IndexedRead, s(vec![r(P::HyperPostfix), x("@"), ident()]));
    g.insert(
        P::HyperClause,
        s(vec![
            x("hyper"),
            ident(),
            x("using"),
            ident(),
            x("over"),
            c(vec![
                s(vec![
                    r(P::BehavioursDomain),
                    plus(r(P::Quantifier)),
                    opt(r(P::AlignSkip)),
                    opt(r(P::MatchBlock)),
                    x("{"),
                    r(P::TemporalExpression),
                    x("}"),
                ]),
                s(vec![r(P::TraceDomain), plus(r(P::Quantifier)), r(P::Block)]),
            ]),
        ]),
    );
    g.insert(
        P::Equation,
        s(vec![
            r(P::QualifiedName),
            x("'"),
            x("="),
            r(P::Expression),
            x(";"),
        ]),
    );
    g.insert(
        P::HybridMode,
        s(vec![
            x("mode"),
            ident(),
            x("invariant"),
            r(P::Block),
            x("flow"),
            x("{"),
            plus(r(P::Equation)),
            x("}"),
            star(s(vec![
                x("transition"),
                x("to"),
                ident(),
                x("when"),
                r(P::Block),
                x("reset"),
                r(P::Block),
                x(";"),
            ])),
        ]),
    );
    g.insert(
        P::HybridDeclaration,
        s(vec![
            x("hybrid"),
            ident(),
            x("using"),
            ident(),
            x("{"),
            opt(r(P::HybridInitial)),
            plus(r(P::HybridMode)),
            x("}"),
        ]),
    );
    // `hybrid-initial = 'initial', '{', initial-entry, { initial-entry }, '}'`:
    // `initial` is a keyword spelling only as the first word of this clause.
    g.insert(
        P::HybridInitial,
        s(vec![
            literal("initial"),
            x("{"),
            plus(r(P::InitialEntry)),
            x("}"),
        ]),
    );
    g.insert(
        P::InitialEntry,
        s(vec![x("mode"), ident(), x("when"), r(P::Block), x(";")]),
    );
    g.insert(
        P::SynthesisDeclaration,
        s(vec![
            x("synthesis"),
            ident(),
            x("using"),
            ident(),
            x("grammar"),
            c(vec![r(P::QualifiedName), x("Integer")]),
            x("domain"),
            c(vec![r(P::QualifiedName), x("Integer")]),
            opt(c(vec![
                s(vec![
                    contextual("minimize"),
                    c(vec![r(P::StepSumObjective), r(P::Expression)]),
                ]),
                s(vec![
                    contextual("maximize"),
                    c(vec![r(P::StepSumObjective), r(P::Expression)]),
                ]),
            ])),
            x("satisfies"),
            r(P::Block),
            x(";"),
        ]),
    );
    g.insert(
        P::StepSumObjective,
        s(vec![
            ident(),
            x("."),
            literal("steps"),
            x("."),
            x("sum"),
            x("("),
            ident(),
            x("=>"),
            r(P::Expression),
            x(")"),
            opt(s(vec![
                x("+"),
                opt(x("-")),
                c(vec![
                    r(P::QuantityLiteral),
                    r(P::FloatValue),
                    r(P::ExactValue),
                ]),
            ])),
        ]),
    );
    g.insert(
        P::VerificationStep,
        s(vec![
            x("check"),
            ident(),
            x("claim"),
            r(P::QualifiedName),
            x("method"),
            r(P::QualifiedName),
            x("domain"),
            r(P::QualifiedName),
            opt(s(vec![x("depends"), x("["), list(ident), x("]")])),
            opt(s(vec![x("bound"), uint()])),
            x(";"),
        ]),
    );
    g.insert(
        P::VerificationPlan,
        s(vec![
            x("verify"),
            ident(),
            x("using"),
            ident(),
            x("{"),
            plus(r(P::VerificationStep)),
            x("}"),
        ]),
    );
}

/// The probabilistic family: random parameters, workloads, rewards and
/// the `probabilistic` claim (FSpec `random-decl`, `reward-decl`,
/// `workload-decl` and `probabilistic-clause`). Every word they introduce
/// is contextual, so no new keyword is reserved.
#[implements("FR-186-AC-3")]
fn probabilistic(g: &mut Grammar) {
    let bound_op = || c(vec![x("<="), x(">=")]);
    g.insert(
        P::ExactValue,
        c(vec![r(P::ExactNumber), decimal_literal(), uint()]),
    );
    g.insert(
        P::QuantityLiteral,
        s(vec![r(P::ExactValue), r(P::QualifiedName)]),
    );
    g.insert(
        P::RandomDeclaration,
        s(vec![
            literal("random"),
            r(P::QualifiedName),
            x("("),
            ident(),
            x(")"),
            x("~"),
            x("{"),
            list(|| r(P::WeightedValue)),
            opt(x(",")),
            x("}"),
            x(";"),
        ]),
    );
    g.insert(
        P::WeightedValue,
        s(vec![r(P::Expression), x(":"), r(P::ExactValue)]),
    );
    g.insert(
        P::RewardDeclaration,
        s(vec![
            literal("reward"),
            ident(),
            x("on"),
            r(P::QualifiedName),
            x("="),
            r(P::Expression),
            x(";"),
        ]),
    );
    g.insert(
        P::DelayDeclaration,
        s(vec![
            literal("delay"),
            r(P::QualifiedName),
            x("~"),
            r(P::DelayDistribution),
            x(";"),
        ]),
    );
    g.insert(
        P::DelayDistribution,
        c(vec![
            s(vec![
                literal("uniform"),
                opt(s(vec![
                    x("["),
                    r(P::QuantityLiteral),
                    x(","),
                    r(P::QuantityLiteral),
                    x("]"),
                ])),
            ]),
            s(vec![
                literal("exponential"),
                x("("),
                r(P::ExactValue),
                x(")"),
            ]),
            s(vec![
                literal("discrete"),
                x("{"),
                list(|| r(P::WeightedDelay)),
                opt(x(",")),
                x("}"),
            ]),
        ]),
    );
    g.insert(
        P::WeightedDelay,
        s(vec![r(P::QuantityLiteral), x(":"), r(P::ExactValue)]),
    );
    g.insert(
        P::WorkloadDeclaration,
        s(vec![
            literal("workload"),
            ident(),
            x("on"),
            ident(),
            x("{"),
            plus(r(P::WorkloadWeight)),
            x("}"),
        ]),
    );
    g.insert(
        P::WorkloadWeight,
        s(vec![
            literal("weight"),
            r(P::QualifiedName),
            x("="),
            r(P::ExactValue),
            x(";"),
        ]),
    );
    g.insert(
        P::ProbabilisticClause,
        s(vec![
            literal("probabilistic"),
            ident(),
            x("using"),
            ident(),
            x("on"),
            ident(),
            opt(s(vec![x("over"), bound_parameter()])),
            r(P::SchedulerClause),
            r(P::Activation),
            opt(r(P::Confidence)),
            x("{"),
            r(P::ProbabilisticForm),
            x("}"),
        ]),
    );
    g.insert(
        P::SchedulerClause,
        c(vec![
            s(vec![
                literal("under"),
                literal("every"),
                literal("scheduler"),
                star(r(P::FairnessItem)),
            ]),
            s(vec![literal("under"), ident()]),
        ]),
    );
    g.insert(
        P::FairnessItem,
        s(vec![
            x("fair"),
            c(vec![x("weak"), x("strong")]),
            opt(x("each")),
            r(P::QualifiedName),
        ]),
    );
    g.insert(
        P::Confidence,
        s(vec![literal("with"), list(|| r(P::ConfidenceItem))]),
    );
    g.insert(
        P::ConfidenceItem,
        s(vec![
            c(vec![
                literal("alpha"),
                literal("beta"),
                literal("indifference"),
            ]),
            r(P::ExactValue),
        ]),
    );
    g.insert(
        P::ProbabilisticForm,
        c(vec![
            s(vec![
                literal("probability"),
                bound_op(),
                r(P::ExactValue),
                x("["),
                r(P::Event),
                x("]"),
            ]),
            s(vec![
                literal("quantile"),
                r(P::ExactValue),
                x("of"),
                x("("),
                r(P::Measure),
                x(")"),
                bound_op(),
                r(P::Expression),
            ]),
            s(vec![
                literal("mean"),
                x("of"),
                x("("),
                r(P::Fraction),
                x(")"),
                bound_op(),
                r(P::ExactValue),
            ]),
            s(vec![
                literal("long_run_fraction"),
                x("holds"),
                x("("),
                r(P::Expression),
                x(")"),
                opt(r(P::Weighting)),
                bound_op(),
                r(P::ExactValue),
            ]),
            s(vec![
                literal("expected"),
                c(vec![
                    s(vec![literal("accumulate"), ident()]),
                    literal("elapsed"),
                ]),
                x("until"),
                x("holds"),
                x("("),
                r(P::Expression),
                x(")"),
                bound_op(),
                // Parse a full expression first: an exact-value prefix such
                // as `5` must not steal a quantity expression such as `5 ms`.
                c(vec![r(P::Expression), r(P::ExactValue)]),
            ]),
        ]),
    );
    g.insert(
        P::Event,
        c(vec![
            s(vec![r(P::Measure), bound_op(), r(P::Expression)]),
            r(P::TemporalExpression),
        ]),
    );
    g.insert(
        P::Measure,
        c(vec![
            s(vec![
                c(vec![
                    s(vec![literal("accumulate"), ident()]),
                    literal("steps"),
                    literal("elapsed"),
                ]),
                x("from"),
                x("holds"),
                x("("),
                r(P::Expression),
                x(")"),
                x("until"),
                x("holds"),
                x("("),
                r(P::Expression),
                x(")"),
                x("within"),
                r(P::Horizon),
            ]),
            r(P::Fraction),
        ]),
    );
    g.insert(
        P::Fraction,
        s(vec![
            literal("fraction"),
            x("holds"),
            x("("),
            r(P::Expression),
            x(")"),
            x("over"),
            x("["),
            literal("0"),
            x(","),
            r(P::Horizon),
            x("]"),
            opt(r(P::Weighting)),
        ]),
    );
    g.insert(P::Weighting, s(vec![literal("weighted"), x("by"), ident()]));
    g.insert(P::Horizon, c(vec![r(P::QuantityLiteral), bound()]));
}

/// FSpec FR-450's `abstraction-decl`. The four Rust positions are quoted
/// strings, so a Rust spelling never meets this edition's lexical contract;
/// `population`, `operation`, `receiver`, `field`, `source`, `target`,
/// `source_position` and `target_position` are contextual words.
#[implements("FSpec-FR-450-AC-8", "FSpec-FR-450-AC-13")]
fn abstraction(g: &mut Grammar) {
    g.insert(
        P::AbstractionDeclaration,
        s(vec![
            x("abstraction"),
            ident(),
            x("using"),
            ident(),
            x("{"),
            plus(c(vec![
                r(P::ObjectBinding),
                r(P::PopulationBinding),
                r(P::RelationshipBinding),
                r(P::FrameBinding),
            ])),
            x("}"),
        ]),
    );
    g.insert(
        P::ObjectBinding,
        s(vec![
            x("type"),
            r(P::TypeName),
            x("to"),
            text(),
            opt(s(vec![x("identity"), contextual("field"), text()])),
            opt(r(P::BindingConstructor)),
            opt(s(vec![x("{"), plus(r(P::FieldBinding)), x("}")])),
            x(";"),
        ]),
    );
    g.insert(
        P::BindingConstructor,
        s(vec![
            contextual("construct"),
            text(),
            x("("),
            list(member),
            x(")"),
        ]),
    );
    g.insert(
        P::FieldBinding,
        s(vec![
            member(),
            x("to"),
            c(vec![text(), r(P::BindingGetter)]),
            opt(r(P::BindingConversion)),
            opt(r(P::ValueView)),
            x(";"),
        ]),
    );
    g.insert(P::BindingGetter, s(vec![contextual("get"), text()]));
    g.insert(
        P::BindingConversion,
        s(vec![
            contextual("via"),
            text(),
            contextual("inverse"),
            text(),
        ]),
    );
    g.insert(
        P::PopulationBinding,
        s(vec![
            literal("population"),
            r(P::ModelName),
            x("to"),
            text(),
            x(";"),
        ]),
    );
    g.insert(
        P::RelationshipBinding,
        s(vec![
            literal("relationship"),
            r(P::ModelName),
            x("to"),
            text(),
            opt(s(vec![x("{"), star(r(P::RelationshipSelector)), x("}")])),
            x(";"),
        ]),
    );
    g.insert(
        P::RelationshipSelector,
        s(vec![
            c(vec![
                contextual("source"),
                contextual("target"),
                contextual("source_position"),
                contextual("target_position"),
            ]),
            contextual("field"),
            text(),
            x(";"),
        ]),
    );
    g.insert(
        P::FrameBinding,
        s(vec![
            literal("operation"),
            r(P::OperationName),
            x("to"),
            text(),
            literal("receiver"),
            text(),
            x("("),
            opt(list(|| r(P::ParameterBinding))),
            x(")"),
            opt(r(P::ResultView)),
            opt(r(P::BindingOutcomes)),
            opt(r(P::BindingTypeArguments)),
            opt(r(P::BindingEffects)),
            opt(r(P::BindingExecutor)),
            x(";"),
        ]),
    );
    g.insert(
        P::BindingOutcomes,
        s(vec![
            contextual("cases"),
            x("{"),
            plus(r(P::BindingOutcome)),
            x("}"),
        ]),
    );
    g.insert(
        P::BindingOutcome,
        s(vec![text(), contextual("as"), member(), x(";")]),
    );
    g.insert(
        P::BindingTypeArguments,
        s(vec![contextual("types"), x("("), list(text), x(")")]),
    );
    g.insert(
        P::BindingEffects,
        s(vec![
            contextual("effects"),
            x("("),
            opt(list(member)),
            x(")"),
        ]),
    );
    g.insert(P::BindingExecutor, s(vec![contextual("executor"), text()]));
    g.insert(
        P::ParameterBinding,
        s(vec![member(), x("to"), text(), opt(r(P::ValueView))]),
    );
    g.insert(
        P::ValueView,
        s(vec![
            x("means"),
            r(P::TypeReference),
            opt(s(vec![x("{"), plus(r(P::ValueViewMember)), x("}")])),
        ]),
    );
    g.insert(
        P::ValueViewMember,
        s(vec![
            c(vec![member(), uint()]),
            x("to"),
            text(),
            opt(r(P::ValueView)),
            x(";"),
        ]),
    );
    g.insert(P::ResultView, s(vec![x("result"), r(P::ValueView)]));
    guarantee(g);
    induction(g);
    composition(g);
}

/// FSpec FR-490's `guarantee-decl`. Every word it introduces is a contextual
/// word spelled only in its position; the two Rust positions are quoted
/// strings, so an unquoted path is a syntax defect at its token.
fn guarantee(g: &mut Grammar) {
    g.insert(
        P::GuaranteeDeclaration,
        s(vec![
            literal("guarantee"),
            ident(),
            x("of"),
            ident(),
            x("using"),
            ident(),
            x("{"),
            r(P::GuaranteeInitial),
            star(c(vec![r(P::GuaranteeProgress), r(P::GuaranteeEnvironment)])),
            x("}"),
        ]),
    );
    g.insert(
        P::GuaranteeInitial,
        s(vec![literal("initial"), x("to"), text(), x(";")]),
    );
    g.insert(
        P::GuaranteeProgress,
        s(vec![
            literal("progress"),
            r(P::OperationName),
            c(vec![
                s(vec![literal("decreases"), text()]),
                s(vec![literal("bound"), uint()]),
            ]),
            x(";"),
        ]),
    );
    g.insert(
        P::GuaranteeEnvironment,
        s(vec![
            literal("environment"),
            ident(),
            x("by"),
            text(),
            c(vec![
                r(P::Fairness),
                s(vec![literal("assumes"), r(P::QualifiedName), x(";")]),
            ]),
        ]),
    );
}

/// FR-1064's `induction-decl`. Every word it introduces is a contextual word
/// spelled only in its position. The grammar admits each member any number of
/// times, so S3 refuses a missing or repeated member by name.
#[implements("FR-1064-AC-1")]
fn induction(g: &mut Grammar) {
    g.insert(
        P::InductionDeclaration,
        s(vec![
            literal("induction"),
            ident(),
            x("of"),
            ident(),
            x("{"),
            star(r(P::InductionMember)),
            x("}"),
        ]),
    );
    g.insert(
        P::InductionMember,
        s(vec![
            c(vec![literal("base"), literal("step"), literal("order")]),
            ident(),
            x(";"),
        ]),
    );
}

/// FSpec FR-491's `composition-decl`. Every word it introduces is a
/// contextual word spelled only in its position; the four rule spellings are
/// hyphenated single spellings. At least two `component` members are grammar,
/// so a declaration with one is a syntax defect at the token that should have
/// begun the second.
#[implements("FR-530-AC-11")]
fn composition(g: &mut Grammar) {
    g.insert(
        P::CompositionDeclaration,
        s(vec![
            literal("compose"),
            ident(),
            literal("rule"),
            c(vec![
                literal("assume-guarantee"),
                literal("protocol-refinement"),
                literal("refinement-transfer"),
                literal("interface"),
            ]),
            opt(s(vec![literal("using"), ident()])),
            x("{"),
            r(P::CompositionComponent),
            r(P::CompositionComponent),
            star(r(P::CompositionComponent)),
            star(c(vec![
                r(P::CompositionGuarantee),
                r(P::CompositionRely),
                r(P::CompositionDepends),
                r(P::CompositionSupplies),
                r(P::GuaranteeEnvironment),
            ])),
            x("}"),
        ]),
    );
    g.insert(
        P::CompositionComponent,
        s(vec![
            literal("component"),
            ident(),
            x("from"),
            ident(),
            x("using"),
            ident(),
            x(";"),
        ]),
    );
    g.insert(
        P::CompositionGuarantee,
        s(vec![literal("guarantee"), r(P::ModelName), x(";")]),
    );
    g.insert(
        P::CompositionRely,
        s(vec![
            literal("rely"),
            r(P::ModelName),
            x("on"),
            r(P::ModelName),
            x(";"),
        ]),
    );
    g.insert(
        P::CompositionDepends,
        s(vec![
            literal("depends"),
            r(P::ModelName),
            x("on"),
            r(P::ModelName),
            x(";"),
        ]),
    );
    g.insert(
        P::CompositionSupplies,
        s(vec![literal("supplies"), r(P::Fairness)]),
    );
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::{complete_compound_spellings, complete_reserved_words, complete_v1};
    use crate::{parse, ExtensionForms, ExtensionProduction, ParserContext, SyntaxLimits};
    use fsl_foundation::SourceIdentity;

    #[trace("NFR-141-AC-10")]
    #[test]
    fn caller_owned_grammar_context_reuses_default_tables_and_builds_custom_forms() {
        let context = ParserContext::new();
        let grammar_address = std::ptr::addr_of!(context.grammar);
        assert!(!context
            .grammar
            .contains_key(&super::P::ExtensionDeclaration));
        let first = context
            .parse(
                SourceIdentity {
                    authority: "test".into(),
                    identity: "test:parser-context-one".into(),
                },
                "one.native",
                b"",
                SyntaxLimits::default(),
            )
            .unwrap();
        let second = context
            .parse(
                SourceIdentity {
                    authority: "test".into(),
                    identity: "test:parser-context-two".into(),
                },
                "two.native",
                b"",
                SyntaxLimits::default(),
            )
            .unwrap();
        assert_eq!(
            first.cst().root().production(),
            second.cst().root().production()
        );
        assert_eq!(grammar_address, std::ptr::addr_of!(context.grammar));

        let forms = ExtensionForms::new([ExtensionProduction::new("deploy", ["by"])]);
        let custom = super::complete_v1_with(&forms);
        assert!(custom.contains_key(&super::P::ExtensionDeclaration));
    }

    #[trace("FSpec-TC-180", "FSpec-FR-339-AC-1", "FSpec-FR-302-AC-1")]
    #[test]
    fn every_declarative_compound_is_one_budgeted_cst_leaf() {
        let compounds = complete_compound_spellings(&complete_v1());
        let context = ParserContext::new();
        assert!(!compounds.is_empty());
        for compound in compounds {
            let parsed = parse(
                &context,
                SourceIdentity {
                    authority: "test".into(),
                    identity: "test:compound-authority".into(),
                },
                "compound.native",
                compound.as_bytes(),
                SyntaxLimits {
                    tokens: 1,
                    ..SyntaxLimits::default()
                },
            )
            .unwrap();
            assert_eq!(parsed.cst().tokens().len(), 1, "`{compound}`");
            assert_eq!(parsed.cst().tokens()[0].spelling(), compound.as_bytes());

            let refusal = parse(
                &context,
                SourceIdentity {
                    authority: "test".into(),
                    identity: "test:compound-authority".into(),
                },
                "compound.native",
                compound.as_bytes(),
                SyntaxLimits {
                    tokens: 0,
                    ..SyntaxLimits::default()
                },
            )
            .unwrap_err();
            assert_eq!(refusal.code, fsl_foundation::Code::StageLimitExceeded);
            assert_eq!(refusal.byte_span().unwrap().start, 0);
            assert_eq!(refusal.byte_span().unwrap().end, compound.len());
        }
    }

    #[trace("FSpec-TC-180", "FSpec-FR-339-AC-1")]
    #[test]
    fn every_declarative_reserved_word_is_refused_as_an_identifier() {
        let context = ParserContext::new();
        let prefix = concat!(
            "language \"ix:native\" edition \"1-draft\";\n",
            "profile Complete = \"filament.value.complete/v1\";\n",
            "record "
        );
        for word in complete_reserved_words(&complete_v1()) {
            let text = format!("{prefix}{word} {{ datum: Integer; }}");
            let parsed = parse(
                &context,
                SourceIdentity {
                    authority: "test".into(),
                    identity: "test:reserved-word-authority".into(),
                },
                "reserved.native",
                text.as_bytes(),
                SyntaxLimits::default(),
            )
            .unwrap();
            assert!(
                !parsed.is_admissible(),
                "reserved word `{word}` was admitted"
            );
            assert_eq!(
                parsed.diagnostics()[0].byte_span().unwrap().start,
                prefix.len(),
                "reserved word `{word}` refused at the wrong token"
            );
        }
    }
}

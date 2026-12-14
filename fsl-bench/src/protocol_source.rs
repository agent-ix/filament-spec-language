// SPDX-License-Identifier: AGPL-3.0-or-later
//! Generated protocols and the saved FR-218 refusal-class corpus.
//!
//! The oracle uses public S1/S2/S3, package emission and strict I2 admission.
//! It never repairs an emitted package or turns an unexpected refusal into a
//! successful fuzz input. Sources stay small; only the deliberate valuation
//! explosion uses a smaller caller work budget to reach its typed stop quickly.
//!
//! Oracle (the block outcome of QSL-2119): every input ends in a typed refusal
//! with the code/cause its mutation targets, or in a package the strict I2
//! reader admits and that compares equal. An internal-failure refusal
//! (`Category::InternalFailure`, the CLI's exit 30), a cancellation or fault,
//! an emission failure of an accepted source, and a strict-reader refusal of an
//! emitted package are all violations and fail the input.
//!
//! Known producer gaps, excluded by name rather than rediscovered:
//! - QSL-4631: grouped quantified guard families (a quantified timed guard
//!   whose body is a disjunction) have no Contract IR encoding yet. The
//!   generator never writes a quantifier (`forall`/`exists`) or a timed guard.
//! - QSL-4642: state clauses on operations with `Clock` parameters or results
//!   are refused by the strict reader. The generator's model has no operations
//!   and its source declares no `Clock` parameter or result.
//!
//! [`check_generated_protocols`] asserts both exclusions hold for the
//! generated sources.

use std::collections::BTreeMap;
use std::fmt::Write as _;

use filament_exact::Cancel;
use filament_semantic_value::catalog::Category;
use fsl_cst::ParserContext;
use fsl_foundation::diagnostic::Stopped;
use fsl_foundation::{Code, Setting, SourceIdentity};
use fsl_package::{
    admit_checked_package_with_catalog, checked_package_evidence, read_evaluation_package,
    V2ReadLimits,
};
use fsl_replay::spine::{
    check, package, parse_with_context, select, CheckedUnit, CompileRefusal, DependencyInput,
    FrontEndFailure, PackageEmissionLimits, ParseRequest, SpineLimits,
};
use fsl_semantics::library::bundle::DefinitionCatalog;
use fsl_semantics::library::LibraryName;
use fsl_semantics::model::intake::ModelPackageInput;
use serde_json::Value;

const PROFILE: &str = "profile p = \"filament.protocol.finite-global/v1\";\n";
const RECORD: &str = "record Msg { ready: Boolean; n: Integer; }\n";
const SEND: &str = "send Tx0 via C as (tx0: Msg) { true };\n";
const RECEIVE: &str = "receive Rx0 via C of Tx0 as (rx0: Msg) { true };\n";

struct Mutation {
    name: &'static str,
    code: Code,
    cause: &'static str,
    seed: &'static [u8],
}

// One saved seed per distinct required refusal pair, plus the work stop.
// The anti-regression assertion that accepted protocols never produce
// not-yet-implemented is not a refusal a source mutation should induce.
const MUTATIONS: [Mutation; 15] = [
    Mutation {
        name: "missing-endpoint",
        code: Code::MissingDeclaration,
        cause: "missing-name",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/01-missing-endpoint"),
    },
    Mutation {
        name: "duplicate-role",
        code: Code::AmbiguousDeclaration,
        cause: "ambiguous-name",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/02-duplicate-role"),
    },
    Mutation {
        name: "message-type",
        code: Code::IllTyped,
        cause: "type-mismatch",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/03-message-type"),
    },
    Mutation {
        name: "model-state-read",
        code: Code::IllTyped,
        cause: "operator-ineligible",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/04-model-state-read"),
    },
    Mutation {
        name: "message-cycle",
        code: Code::InvalidPackage,
        cause: "definition-cycle",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/05-message-cycle"),
    },
    Mutation {
        name: "incomplete-join",
        code: Code::InvalidPackage,
        cause: "invalid-value",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/06-incomplete-join"),
    },
    Mutation {
        name: "record-role",
        code: Code::InvalidModelBinding,
        cause: "malformed-declaration",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/07-record-role"),
    },
    Mutation {
        name: "relationship-export",
        code: Code::InvalidModelBinding,
        cause: "wrong-export",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/08-relationship-export"),
    },
    Mutation {
        name: "choice-coverage",
        code: Code::UndefinedExpression,
        cause: "unproved-exhaustiveness",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/09-choice-coverage"),
    },
    Mutation {
        name: "non-progress-loop",
        code: Code::UnsupportedConstruct,
        cause: "declaration-form",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/10-non-progress-loop"),
    },
    Mutation {
        name: "other-role-read",
        code: Code::WrongSnapshot,
        cause: "wrong-observation",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/11-other-role-read"),
    },
    Mutation {
        name: "temporal-profile",
        code: Code::MissingDeclaration,
        cause: "missing-selection",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/12-temporal-profile"),
    },
    Mutation {
        name: "recursive-join",
        code: Code::UndefinedExpression,
        cause: "unproved-decrease",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/13-recursive-join"),
    },
    Mutation {
        name: "empty-join",
        code: Code::InvalidSyntax,
        cause: "unexpected-token",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/14-empty-join"),
    },
    Mutation {
        name: "valuation-work",
        code: Code::StageLimitExceeded,
        cause: "work-budget-exceeded",
        seed: include_bytes!("../../fuzz/corpus/protocol_source/15-valuation-work"),
    },
];

/// Delivery policies (FR-218-AC-13 delivery premises), varied on the round-trip input.
const DELIVERY: [&str; 5] = [
    "at-most-once",
    "at-least-once",
    "exactly-once-premise",
    "unknown",
    "[1, 3]",
];

/// Channel orderings: unordered, or FIFO keyed by a message field.
const ORDERING: [&str; 2] = ["unordered", "fifo by (m: Msg) { m.n }"];

/// Message guards on every send and receive: constant, Boolean field read,
/// Integer comparison.
const GUARD: [(&str, &str); 3] = [
    ("true", "true"),
    ("tx{i}.ready or not tx{i}.ready", "rx{i}.n = rx{i}.n"),
    ("tx{i}.n >= 0 or tx{i}.n < 0", "rx{i}.ready or true"),
];

/// Source fragments that would reach a known producer gap; no generated
/// source may contain them (see the module documentation).
const EXCLUDED_PRODUCER_GAPS: [(&str, &str); 3] = [
    ("QSL-4631", "forall("),
    ("QSL-4631", "exists("),
    ("QSL-4642", "Clock"),
];

const OVERFLOW: [(&str, &str, Option<&str>); 5] = [
    ("reject", "reject", None),
    ("block", "block", None),
    ("loss head", "loss", Some("head")),
    ("loss tail", "loss", Some("tail")),
    ("loss new", "loss", Some("new")),
];

struct Input {
    source: String,
    mutation: usize,
    overflow: usize,
    roles: usize,
}

impl Input {
    fn from_bytes(data: &[u8]) -> Self {
        let mutation = usize::from(data.first().copied().unwrap_or(0)) % (MUTATIONS.len() + 1);
        let messages = 1 + usize::from(data.get(1).copied().unwrap_or(0)) % 4;
        let overflow = usize::from(data.get(2).copied().unwrap_or(0)) % OVERFLOW.len();
        let roles = 2 + usize::from(data.get(3).copied().unwrap_or(0)) % 3;
        // Channel premises and message guards vary on the round-trip input only:
        // each mutation edits the fixed base text to reach its one refusal.
        let vary = |at: usize, len: usize| {
            if mutation == 0 {
                usize::from(data.get(at).copied().unwrap_or(0)) % len
            } else {
                0
            }
        };
        let delivery = DELIVERY[vary(5, DELIVERY.len())];
        let ordering = ORDERING[vary(6, ORDERING.len())];
        let (send_guard, receive_guard) = GUARD[vary(7, GUARD.len())];
        let mut source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n{PROFILE}\
             model M = \"bench/protocol-source\";\n{RECORD}\
             protocol Flow using p over (input: M::Item) on origin {{\n\
             role R on M::Item;\nrole S on M::Item;\n"
        );
        for index in 2..roles {
            writeln!(source, "role Extra{index} on M::Item;").expect("write to a String");
        }
        writeln!(source, "channel C from R to S carries Msg ordering {ordering} delivery {delivery} capacity {} overflow {};", 1 + overflow, OVERFLOW[overflow].0).expect("write to a String");
        source.push_str("run sequence Main {\n");
        for index in 0..messages {
            let i = index.to_string();
            let send = send_guard.replace("{i}", &i);
            let receive = receive_guard.replace("{i}", &i);
            writeln!(source, "send Tx{index} via C as (tx{index}: Msg) {{ {send} }};\nreceive Rx{index} via C of Tx{index} as (rx{index}: Msg) {{ {receive} }};").expect("write to a String");
        }
        source.push_str("choice Pick by S visible (rx0.ready) {\ncase yes when { rx0.ready } sequence Yes { }\ncase no when { not rx0.ready } sequence No { }\n}\n}\nfinish End as (outcome: Boolean) { true };\n}\n");
        match mutation {
            0 => {},
            1 => source = source.replace("from R to S", "from R to Absent"),
            2 => source = source.replace("role R on M::Item;", "role R on M::Item; role R on M::Item;"),
            3 => source = source.replace("as (tx0: Msg)", "as (tx0: Boolean)"),
            4 => source = source.replace("rx0.ready", "input.ready"),
            5 => source = source.replace(&format!("{SEND}{RECEIVE}"), &format!("{RECEIVE}{SEND}")),
            6 => source = add_control(&source, "parallel Both { branch a sequence A { } branch b sequence B { } } join all [a];"),
            7 => source = source.replace("role R on M::Item;", "role R on Msg;"),
            8 => source = source.replace("channel C from", "relationship Pipe = M::Item;\nchannel C from"),
            9 => source = source.replace("not rx0.ready", "rx0.ready"),
            10 => source = add_control(&source, "repeat Loop by S visible () while { false } sequence Body { }"),
            11 => source = source.replace("choice Pick by S", "choice Pick by R"),
            12 => source = add_control(&source, "event Start by S as (started: Boolean) { true }; await Wait after Start using missing_time clock \"wall\" within [2,5] match event Seen by S as (seen: Boolean) { true }; then sequence Then { } timeout sequence Late { }"),
            13 => {
                source = source.replace("protocol Flow using", "function rec using v(x: Boolean, y: Boolean): Boolean pure { rec(x, y) }\nprotocol Flow using");
                source = add_control(&source, "parallel Both { branch a sequence A { } branch b sequence B { } } join predicate(rec) [a, b] outstanding cancel;");
            },
            14 => source = add_control(&source, "parallel Both { branch a sequence A { } branch b sequence B { } } join any [] outstanding cancel;"),
            15 => {
                let fields = (0..24).map(|n| format!("f{n}: Boolean;")).collect::<Vec<_>>().join(" ");
                source = source.replace(RECORD, &format!("record Msg {{ ready: Boolean; n: Integer; {fields} }}\n"));
                let atoms = (0..24).map(|n| format!("rx0.f{n}")).collect::<Vec<_>>();
                source = source.replace("visible (rx0.ready)", &format!("visible ({})", atoms.join(", ")));
                source = source.replace("not rx0.ready", &format!("not ({})", atoms.join(" and ")));
                source = source.replace("when { rx0.ready }", &format!("when {{ {} }}", atoms.join(" and ")));
            },
            _ => unreachable!("the selector is reduced modulo the corpus size"),
        }
        // Identifier variation does not alter the selected refusal or the program.
        let suffix = data.get(4).copied().unwrap_or(0);
        source = source.replace("Flow", &format!("Flow{suffix}"));
        Self {
            source,
            mutation,
            overflow,
            roles,
        }
    }

    fn check(
        &self,
        inputs: &ModelPackageInput,
        parser: &ParserContext,
    ) -> Result<CheckedUnit, FrontEndFailure> {
        let cancel = Cancel::new();
        let mut limits = SpineLimits::default();
        if self.mutation == 15 {
            limits.checking = limits.checking.with_work_budget(4096);
        }
        let identity = SourceIdentity::new("fsl-bench", "protocol-source");
        let parsed = parse_with_context(
            &ParseRequest {
                source: &identity,
                path: "protocol-source.native",
                bytes: self.source.as_bytes(),
            },
            limits.source,
            &cancel,
            parser,
        )?
        .into_value();
        let models = select(&parsed, inputs, limits.model, &cancel)?.into_value();
        Ok(check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "protocol-source".to_owned(),
                &models,
                &DependencyInput::default(),
                limits,
                &cancel,
            ),
        )?
        .into_value())
    }

    fn exercise(&self, parser: &ParserContext) {
        let document = model();
        let inputs =
            fsl_model_intake::package_input([document.as_slice()]).expect("the fixed model reads");
        match self.check(&inputs, parser) {
            Ok(checked) => {
                let refusals = checked
                    .package()
                    .checker_record()
                    .protocol_refusals()
                    .iter()
                    .flat_map(|p| p.refusals.iter())
                    .map(|r| (r.cause.code(), r.cause.cause()))
                    .collect::<Vec<_>>();
                if !refusals.is_empty() {
                    self.assert_pairs(
                        &refusals,
                        &checked.package().checker_record().protocol_refusals(),
                    );
                    return;
                }
                assert_eq!(
                    self.mutation,
                    0,
                    "{} unexpectedly checked:\n{}",
                    self.name(),
                    self.source
                );
                self.round_trip(&checked, &inputs);
            }
            Err(failure) => match failure.into_refused() {
                Ok(refusal) => {
                    let pairs = match refusal.as_ref() {
                        CompileRefusal::Check { refusals } => refusals
                            .iter()
                            .map(|r| (r.cause.code(), r.cause.cause()))
                            .collect(),
                        other => vec![(other.code(), other.cause())],
                    };
                    self.assert_pairs(&pairs, &refusal);
                }
                Err(Stopped::Limit(limit)) => {
                    assert_eq!(
                        self.mutation,
                        15,
                        "{} unexpectedly reached {limit:?}",
                        self.name()
                    );
                    assert_eq!(limit.setting(), Setting::S3WorkUnits, "{limit:?}");
                    assert_eq!(limit.configured_bound(), 4096);
                    assert!(limit.actual() > u128::from(limit.configured_bound()));
                }
                Err(other) => panic!("{}: {other:?}\n{}", self.name(), self.source),
            },
        }
    }

    fn name(&self) -> &str {
        self.mutation
            .checked_sub(1)
            .map_or("round-trip", |n| MUTATIONS[n].name)
    }

    fn assert_pairs(&self, pairs: &[(Code, Option<&str>)], detail: &dyn std::fmt::Debug) {
        let index = self
            .mutation
            .checked_sub(1)
            .unwrap_or_else(|| panic!("valid source refused: {pairs:?}\n{}", self.source));
        let expected = &MUTATIONS[index];
        // FR-275: an internal failure (`RuntimeInvariant`, `OutputFailure`;
        // the CLI's exit 30) is never a refusal of the input.
        assert!(
            pairs
                .iter()
                .all(|(code, _)| code.category() != Category::InternalFailure),
            "{}: internal failure reported as a refusal: {pairs:?}",
            self.name()
        );
        assert!(
            pairs.contains(&(expected.code, Some(expected.cause))),
            "{} expected {}/{}; got {pairs:?}; {detail:?}\n{}",
            self.name(),
            expected.code.as_str(),
            expected.cause,
            self.source
        );
    }

    fn round_trip(&self, checked: &CheckedUnit, inputs: &ModelPackageInput) {
        let emitted = package(checked, PackageEmissionLimits::default(), &Cancel::new())
            .unwrap_or_else(|e| panic!("accepted source did not emit: {e:?}\n{}", self.source))
            .into_value();
        let bytes = emitted.package().bytes();
        let limits = V2ReadLimits::bounded(16_777_216);
        let mut budget = limits.native_join_budget();
        let evidence =
            checked_package_evidence(inputs, &BTreeMap::new()).expect("selected model evidence");
        let read = admit_checked_package_with_catalog(
            bytes,
            &evidence,
            &DefinitionCatalog::default(),
            limits,
            &mut budget,
        )
        .unwrap_or_else(|e| panic!("emitted protocol did not read: {e:?}\n{}", self.source));
        let reference = read_evaluation_package(
            checked.package(),
            LibraryName::new(emitted.package().name()).expect("emitted name"),
            inputs,
            limits,
            PackageEmissionLimits::default().emit(),
        )
        .unwrap_or_else(|e| panic!("source package did not admit: {e:?}"));
        assert_eq!(
            &read,
            reference.admitted(),
            "complete package equality after independent emission/read"
        );
        let wire: Value = serde_json::from_slice(bytes).expect("emitter JSON");
        let graph = serde_json::to_value(read.graph()).expect("typed graph encodes");
        assert_eq!(
            graph, wire["semantic_graph"],
            "I2 retains every emitted graph field"
        );
        assert_eq!(
            serde_json::to_value(read.lock()).expect("lock encodes"),
            wire["lock"]
        );
        assert_eq!(
            serde_json::to_value(read.source_map()).expect("source map encodes"),
            wire["source_map"]
        );
        let nodes = graph["nodes"].as_array().expect("graph nodes");
        let is = |node: &&Value, operator: &str| {
            node["body"]["operation"]["member"]["operator"] == operator
        };
        assert_eq!(nodes.iter().filter(|n| is(n, "role")).count(), self.roles);
        assert_eq!(nodes.iter().filter(|n| is(n, "channel")).count(), 1);
        let queues = nodes.iter().filter(|n| is(n, "queue")).collect::<Vec<_>>();
        let [queue] = queues.as_slice() else {
            panic!("one queue: {queues:?}");
        };
        let arguments = queue["body"]["arguments"]
            .as_array()
            .expect("queue arguments");
        let argument = |name| {
            &arguments
                .iter()
                .find(|a| a["name"] == name)
                .expect("required queue argument")["value"]
        };
        assert_eq!(argument("overflow")["value"], OVERFLOW[self.overflow].1);
        let loss = argument("loss")["members"]
            .as_array()
            .expect("optional loss selector");
        assert_eq!(
            loss.iter()
                .map(|s| s["value"].as_str().expect("loss literal"))
                .collect::<Vec<_>>(),
            OVERFLOW[self.overflow].2.into_iter().collect::<Vec<_>>()
        );
    }
}

fn add_control(source: &str, control: &str) -> String {
    source.replace(
        "run sequence Main {",
        &format!("run sequence Main {{ {control}"),
    )
}

fn model() -> Vec<u8> {
    crate::world::Model {
        package: "bench/protocol-source".to_owned(),
        object: "Item".to_owned(),
        population: "items".to_owned(),
        symmetric: false,
        integers: Vec::new(),
        fields: vec![("ready".to_owned(), crate::world::BOOLEAN.to_owned())],
        operations: Vec::new(),
        profiles: String::new(),
        body: String::new(),
        objects: Vec::new(),
        unrelated: 0,
    }
    .document()
}

/// Exercise one generated source and its selected refusal or round-trip oracle.
///
/// # Panics
/// Propagates compiler/reader panics and fails any unexpected refusal, admitted
/// mutation, internal failure, work stop or content mismatch.
pub fn fuzz_protocol_source(data: &[u8]) {
    Input::from_bytes(data).exercise(&ParserContext::new());
}

/// Check generated sources with every overflow/loss policy, varying widths, and
/// every delivery, ordering and guard combination.
///
/// # Panics
/// Fails when checking, emission, strict reading or equality disagrees.
pub fn check_generated_protocols() {
    let parser = ParserContext::new();
    // Seeds 0..30 map one-to-one onto delivery x ordering x guard; widths,
    // overflow policies and role counts cycle alongside them.
    for seed in 0..30 {
        let input = Input::from_bytes(&[0, seed, seed / 2, seed, seed, seed, seed / 5, seed / 10]);
        for (ticket, fragment) in EXCLUDED_PRODUCER_GAPS {
            assert!(
                !input.source.contains(fragment),
                "generated source reaches excluded producer gap {ticket} ({fragment}):\n{}",
                input.source
            );
        }
        input.exercise(&parser);
    }
    // The full-width fuzz seed: interval delivery, FIFO ordering, Integer guards.
    Input::from_bytes(include_bytes!(
        "../../fuzz/corpus/protocol_source/16-round-trip-premises"
    ))
    .exercise(&parser);
}

/// Replay the committed mutation corpus, requiring each designated typed stop.
///
/// # Panics
/// Fails on a missing/misrouted saved seed or any incorrect production outcome.
pub fn check_saved_mutations() {
    let mut seen = Vec::new();
    let mut failed = Vec::new();
    for (index, mutation) in MUTATIONS.iter().enumerate() {
        let input = Input::from_bytes(mutation.seed);
        assert_eq!(input.mutation, index + 1, "saved seed {}", mutation.name);
        assert!(
            !seen.contains(&(mutation.code, mutation.cause)),
            "distinct refusal pair"
        );
        seen.push((mutation.code, mutation.cause));
        if std::panic::catch_unwind(|| input.exercise(&ParserContext::new())).is_err() {
            failed.push(mutation.name);
        }
    }
    assert!(
        failed.is_empty(),
        "incorrect saved mutation outcomes: {failed:?}"
    );
}

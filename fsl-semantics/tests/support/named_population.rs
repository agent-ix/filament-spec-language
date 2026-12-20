// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1076's fixture (FR-391): the `Counter` unit of FR-155-AC-1, a
//! `test/counter` domain package with `Counter` (`v: Int[0, 2]`, an
//! optional reference `link` to an `Other`, `bump()`)
//! in `counters`, `Widget` (`grow()`) in `widgets`, the field-less `Watch` in
//! `watchers` and `Other` in `others`, and, when asked for, a second
//! population `archive` of `Counter`. A unit over it selects the package as
//! `M`; each test adds its own declarations.

#![allow(
    dead_code,
    reason = "each including test module uses a different part of the fixture"
)]

use filament_checked::key::DeclarationKey;
use filament_checked::model::probabilistic::CheckedReward;
use filament_exact::{Bounds, Integer, StorageBudget, Value};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::checking::CheckingLimits;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{PackageDeclarations, SemanticCheckRefusal};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::intake::{admit_unit, meaning, ModelPackageDocument, ModelPackageInput};
use fsl_semantics::model::reward::{RewardEvaluationFailure, RewardEvaluator};
use serde_json::{json, Value as Json};

struct PopulationFixtureRewardEvaluator;

impl RewardEvaluator for PopulationFixtureRewardEvaluator {
    fn evaluate(
        &self,
        _graph: &filament_checked::CheckedGraph,
        _reward: &CheckedReward,
        _arguments: Vec<Value>,
        _bounds: &Bounds,
        _storage: &StorageBudget,
    ) -> Result<Result<Value, RewardEvaluationFailure>, filament_exact::Stop> {
        Ok(Ok(Value::Integer(Integer::zero())))
    }
}

/// The package's identity.
pub(crate) const PACKAGE: &str = "test/counter";

/// `ix://test/counter/<suffix>`.
pub(crate) fn ident(suffix: &str) -> String {
    format!("ix://{PACKAGE}/{suffix}")
}

/// The declaration key of `suffix` in the package.
pub(crate) fn key(suffix: &str) -> DeclarationKey {
    DeclarationKey {
        package: PACKAGE.to_owned(),
        node: ident(suffix),
    }
}

fn origin(identity: &str) -> Json {
    json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
        "inputIdentities": [identity]}})
}

fn one() -> Json {
    json!({"lower": 1, "upper": 1, "ordered": false, "unique": true})
}

fn object_type(name: &str, fields: Vec<Json>, operations: Vec<Json>) -> Json {
    let identity = ident(name);
    json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": PACKAGE, "name": "object_type"}, "roles": [],
        "origin": origin(&identity), "constraints": [], "extensions": [],
        "unknownPolicy": "reject",
        "supertypes": [], "fields": fields, "operations": operations, "relationships": [],
    })
}

fn operation(owner: &str, name: &str, modifies: &[&str]) -> Json {
    let identity = ident(&format!("{owner}/{name}"));
    let modifies: Vec<String> = modifies
        .iter()
        .map(|field| ident(&format!("{owner}/{field}")))
        .collect();
    json!({
        "identity": identity, "name": name, "params": [], "pre": [], "post": [],
        "origin": {"source": {"sourceIdentity": ident("spec"), "path": "spec.fspec",
            "startLine": 1, "startColumn": 1}},
        "frame": {"modifies": [], "creates": [], "deletes": [],
            "modifies_receiver": modifies},
    })
}

fn level() -> Json {
    let identity = ident("Level");
    let constraint = |keyword: &str, value: &str| {
        json!({
            "identity": format!("{identity}/constraints/{keyword}"), "keyword": keyword,
            "operands": {"value": value}, "appliesTo": "ix://filament/native/Integer",
            "diagnosticCode": format!("bound.{keyword}"), "origin": origin(&identity),
        })
    };
    json!({
        "identity": identity, "displayName": identity,
        "kind": {"module": PACKAGE, "name": "value_type"}, "roles": [],
        "origin": origin(&identity), "extensions": [], "unknownPolicy": "reject",
        "scalar": "integer",
        "constraints": [constraint("min", "0"), constraint("max", "2")],
    })
}

/// The domain package, with the second population `archive` of `Counter`
/// when `archive`.
pub(crate) fn document(archive: bool) -> Vec<u8> {
    let field = {
        let identity = ident("Counter/v");
        json!({
            "identity": identity, "name": "v", "typeRef": ident("Level"),
            "presence": "required", "nullable": false, "defaultKind": "none",
            "multiplicity": one(), "origin": origin(&identity),
        })
    };
    let link = {
        let identity = ident("Counter/link");
        json!({
            "identity": identity, "name": "link", "typeRef": ident("Other"),
            "presence": "optional", "nullable": false, "defaultKind": "none",
            "multiplicity": one(), "origin": origin(&identity),
        })
    };
    let types = vec![
        level(),
        object_type(
            "Counter",
            vec![field, link],
            vec![operation("Counter", "bump", &["v"])],
        ),
        object_type("Widget", vec![], vec![operation("Widget", "grow", &[])]),
        object_type("Watch", vec![], vec![]),
        object_type("Other", vec![], vec![]),
    ];
    let mut populations = vec![
        ("counters", "Counter"),
        ("widgets", "Widget"),
        ("watchers", "Watch"),
        ("others", "Other"),
    ];
    if archive {
        populations.push(("archive", "Counter"));
    }
    let populations: Vec<Json> = populations
        .iter()
        .map(|(name, member)| {
            let identity = ident(name);
            json!({
                "identity": identity, "displayName": identity,
                "kind": {"module": PACKAGE, "name": "population"},
                "members": [ident(member)], "extent": "closed", "origin": origin(&identity),
            })
        })
        .collect();
    let constructs: Vec<Json> = [
        ("object_type", meaning::OBJECT_TYPE),
        ("population", meaning::POPULATION),
        ("value_type", meaning::VALUE_TYPE),
    ]
    .into_iter()
    .map(|(name, meaning)| {
        json!({"kind": {"module": PACKAGE, "name": name}, "moduleVersion": "1.0.0",
            "construct": {"identity": "none", "shape": "record", "members": {},
                "meaning": meaning}})
    })
    .collect();
    json!({
        "contractVersion": "2.0.0",
        "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": ident("spec"), "version": "1.0.0", "dialect": "spec-bundle"},
        "package": {"identity": PACKAGE, "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": constructs, "types": types, "populations": populations,
    })
    .to_string()
    .into_bytes()
}

/// A refusal: its catalog code and cause, the text of the unit at its
/// region, and the check refusal when S3 made it.
#[derive(Debug)]
pub(crate) struct Refused {
    /// The catalog code.
    pub code: String,
    /// The catalog cause.
    pub cause: String,
    /// The text at its region.
    pub at: String,
    /// The refusal, when S3 made it.
    pub refusal: Option<SemanticCheckRefusal>,
}

/// The checked unit and the packages it was checked against.
pub(crate) struct Checked {
    /// The checked graph.
    pub graph: SourceCheckedGraph,
    /// The domain package, by declared identity.
    pub packages: fsl_semantics::model::intake::ModelPackageInput,
}

/// The unit over the package (with `archive` when asked) holding
/// `declarations`, checked, or its refusals each with its text.
pub(crate) fn check(archive: bool, declarations: &str) -> Result<Checked, Vec<Refused>> {
    check_with_profiles(archive, "", declarations)
}

/// [`check`] with additional profile selections placed before the model.
pub(crate) fn check_with_profiles(
    archive: bool,
    profiles: &str,
    declarations: &str,
) -> Result<Checked, Vec<Refused>> {
    check_with_checker(
        archive,
        profiles,
        declarations,
        |declarations, evaluator| {
            declarations.check(CheckMode::Linked, CheckingLimits::default(), evaluator)
        },
    )
}

/// [`check_with_profiles`] where the caller runs the semantic check, with this
/// fixture's reward evaluator, over the assembled declarations (for a check
/// that also keeps the original source-use owner).
pub(crate) fn check_with_checker(
    archive: bool,
    profiles: &str,
    declarations: &str,
    check: impl FnOnce(
        PackageDeclarations,
        &dyn RewardEvaluator,
    ) -> Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>>,
) -> Result<Checked, Vec<Refused>> {
    let (bounds, storage) = crate::emit::tests::execution();
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let document = document(archive);
    let value: Json = serde_json::from_slice(&document).unwrap();
    let mut packages = ModelPackageInput::new();
    packages
        .insert(
            PACKAGE.to_owned(),
            ModelPackageDocument::from_value(value),
            document.len() as u64,
        )
        .unwrap();
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile t = \"filament.temporal.infinite-trace/v1\";\n\
         profile m = \"filament.model.complete/v1\";\n\
         {profiles}\n\
         model M = \"{PACKAGE}\";\n\
         {declarations}\n",
    );
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        fsl_foundation::SourceIdentity::new("test", "tc-1076"),
        "tc-1076.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 parses the unit");
    assert!(parsed.is_admissible(), "S1: {:?}", parsed.diagnostics());
    let built = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let models = crate::kernel::admit_unit(
        &built.selections().models,
        &packages,
        ModelNormalizationLimits::default(),
     &bounds, &storage)
    .expect("the model selection admits");
    let assembled = crate::kernel::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        built,
        models,
        vec![],
     &bounds, &storage);
    let declarations = match assembled {
        Ok(declarations) => declarations,
        Err(refusal) => {
            return Err(refusal
                .errors()
                .iter()
                .map(|error| Refused {
                    code: error.cause.code().as_str().to_owned(),
                    cause: error.cause.catalog_code().cause().to_owned(),
                    at: text[error.span.start..error.span.end].to_owned(),
                    refusal: None,
                })
                .collect());
        }
    };
    let regions = declarations.regions();
    match check(declarations, &PopulationFixtureRewardEvaluator) {
        Ok(graph) => Ok(Checked { graph, packages }),
        Err(refusals) => Err(refusals
            .into_iter()
            .map(|refusal| {
                let at = regions
                    .refusal_region(&refusal)
                    .map_or_else(String::new, |region| {
                        let start = usize::try_from(region.start()).expect("a start");
                        let end = usize::try_from(region.end()).expect("an end");
                        text[start..end].to_owned()
                    });
                Refused {
                    code: refusal.cause.code().as_str().to_owned(),
                    cause: refusal.cause.cause().unwrap_or_default().to_owned(),
                    at,
                    refusal: Some(refusal),
                }
            })
            .collect()),
    }
}

/// [`check`], which must succeed.
pub(crate) fn checked(archive: bool, declarations: &str) -> Checked {
    check(archive, declarations).unwrap_or_else(|refusals| panic!("{declarations}: {refusals:?}"))
}

/// The one refusal of [`check`]: its catalog code, its cause and its text.
pub(crate) fn refused(archive: bool, declarations: &str) -> (String, String, String) {
    let refusals = match check(archive, declarations) {
        Ok(_) => panic!("{declarations}: expected a refusal"),
        Err(refusals) => refusals,
    };
    let [refused] = &refusals[..] else {
        panic!("{declarations}: one refusal: {refusals:?}");
    };
    (
        refused.code.clone(),
        refused.cause.clone(),
        refused.at.clone(),
    )
}

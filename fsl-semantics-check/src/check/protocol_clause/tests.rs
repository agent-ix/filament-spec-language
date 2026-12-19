// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tests for the `ProtocolClause` S3 check, split by what they exercise.
//! The helpers below are shared by every submodule.

use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::protocol::ProtocolNodeKind;
use fsl_forms::{build_unit, AnchorSite, ProtocolDeclarationForm};
use fsl_foundation::SourceIdentity;

use super::super::{
    CheckCause, SourceCheckedGraph, PackageDeclarations, Scope, SemanticCheckRefusal, Signatures,
};
use crate::check::refusal::ProtocolAnchorCause;
use filament_checked::model::protocol::ProtocolNodeId;
use filament_semantic_value::checking::CheckingLimits;
use filament_semantic_value::declaration::TypeEnvironment;

mod attempt_fixture {
    use crate as semantics;
    include!("../../../tests/fixtures/protocol_attempt.rs");
}
use attempt_fixture::{m_actor_model, HEADER};

mod anchors;
mod attempts;
mod binders;
mod controls;
mod coverage;
mod declaration;
mod graph;
mod observe_only;
mod refusal_corpus;
mod rules;
mod source_contracts;

fn take_protocol_refusals(
    graph: SourceCheckedGraph,
) -> Vec<crate::check::refusal::ProtocolCheckRefusal> {
    std::sync::Arc::try_unwrap(graph.protocol_refusals)
        .unwrap_or_else(|_| panic!("fresh protocol fixture graph must have one refusal owner"))
}

/// S1, S2 and the assembler over `declarations`, against
/// [`m_actor_model`]'s own `M::Actor::op`: FR-113's checker
/// itself resolves protocol node references only, never a model type,
/// but FR-114's own assembler resolution now runs for every attempt
/// regardless, so this module's fixtures need a real admitted model
/// even though FR-113's own checks do not read it.
fn assemble(declarations: &str) -> (String, PackageDeclarations) {
    assemble_with(HEADER, declarations)
}

/// [`assemble`] under `header` in place of [`HEADER`].
fn assemble_with(header: &str, declarations: &str) -> (String, PackageDeclarations) {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!("{header}{declarations}\n");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    let assembled = PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![m_actor_model()],
        Vec::new(),
        &crate::check::TestRoute::new().exec(),
    )
    .unwrap_or_else(|refusal| panic!("{declarations}: the assembler refuses: {refusal:?}"));
    (text, assembled)
}

/// An empty `Scope` and `Signatures`: no alias, type or function names
/// for a binder to shadow, so [`resolve_protocol`]'s fixtures (which
/// carry no shadowing binder) resolve exactly as the anchor-resolution
/// algorithm alone would.
fn empty_scope_and_signatures() -> (Scope, Signatures) {
    (
        Scope::new(
            TypeEnvironment::default(),
            filament_checked::model::operation::OperationTable::default(),
            Vec::new(),
            Vec::new(),
            Vec::new(),
            None,
            Vec::new(),
        ),
        Signatures::new(Vec::new()),
    )
}

/// `super::check` called directly on the one protocol `declarations`
/// holds, bypassing `PackageDeclarations::check`'s whole-package pass:
/// this is the anchor-resolution algorithm's own oracle, not the whole
/// pipeline's. FR-114's own binding is bypassed too (empty `attempts`
/// and `state_clauses`), since this helper isolates FR-113 alone.
/// [`super::check`]'s own result, for [`resolve_protocol`]'s return type
/// (clippy's `type_complexity`: three levels of nesting is easier read
/// as one name than inline).
type CheckResult =
    Result<(super::ProtocolDraft, Vec<super::BoundAttempt>), Vec<SemanticCheckRefusal>>;

fn resolve_protocol(declarations: &str) -> (String, ProtocolDeclarationForm, CheckResult) {
    let (text, assembled) = assemble(declarations);
    let protocol = assembled.protocols[0].clone();
    let (scope, signatures) = empty_scope_and_signatures();
    let result = super::check(
        &protocol,
        &std::collections::BTreeMap::new(),
        &std::collections::BTreeSet::new(),
        &scope,
        &signatures,
        &super::super::protocol_requirement::UnitDeclarations::new(&[], &[], std::iter::empty()),
        &[],
        &[],
        // The anchor-resolution oracle: an `await` here reads a selected
        // temporal profile, as the fixtures' units would select one.
        super::Selections {
            protocol: None,
            temporal: &[(
                "t",
                filament_checked::model::temporal::TemporalProfile::InfiniteTrace,
            )],
            profiles: &[],
        },
    );
    (text, protocol, result)
}

/// The S3 refusals of the full check over `declarations`: every refusal
/// except an emission refusal (`NotEmitted`), which belongs to the lowering
/// stage. These tests read the protocol check under the selected protocol
/// profile, whose lowering is not their subject.
fn check_refusals(
    declarations: &str,
) -> (String, Result<SourceCheckedGraph, Vec<SemanticCheckRefusal>>) {
    let (text, assembled) = assemble(declarations);
    let not_emission = |refusal: &SemanticCheckRefusal| {
        !matches!(
            refusal.cause.as_ref(),
            CheckCause::ProtocolReference(cause)
                if matches!(**cause, crate::check::refusal::ProtocolReferenceCause::NotEmitted { .. })
        )
    };
    let result = match assembled.check_with_protocol_results(
        CheckMode::Linked,
        CheckingLimits::default(),
        &crate::check::test_support::ZeroRewardEvaluator,
        &crate::check::TestRoute::new().exec(),
    ) {
        Ok(graph) => {
            let has_refusal = graph
                .protocol_refusals()
                .iter()
                .flat_map(|result| &result.refusals)
                .any(not_emission);
            if has_refusal {
                Err(take_protocol_refusals(graph)
                    .into_iter()
                    .flat_map(|result| result.refusals)
                    .filter(not_emission)
                    .collect())
            } else {
                Ok(graph)
            }
        }
        Err(refusals) => Err(refusals.into_iter().filter(not_emission).collect()),
    };
    (text, result)
}

/// The full `PackageDeclarations::check` pipeline over `declarations`,
/// expecting it to refuse.
fn refusals(declarations: &str) -> (String, Vec<SemanticCheckRefusal>) {
    match check_refusals(declarations) {
        (text, Err(refusals)) => (text, refusals),
        (_, Ok(_)) => panic!("{declarations}: checking refuses"),
    }
}

/// The full `PackageDeclarations::check` pipeline over `declarations`,
/// expecting it to succeed.
fn checks(declarations: &str) -> SourceCheckedGraph {
    check_refusals(declarations)
        .1
        .unwrap_or_else(|refusals| panic!("{declarations}: {refusals:?}"))
}

/// The one owned refusal of `declarations`.
fn only_cause(declarations: &str) -> SemanticCheckRefusal {
    let (_, mut found) = refusals(declarations);
    assert_eq!(found.len(), 1, "{declarations}: {found:?}");
    found.pop().expect("one refusal")
}

/// S1, S2 and the assembler over `declarations` (against
/// [`m_actor_model`]), expecting the assembler to refuse.
fn assembly_errors(declarations: &str) -> Vec<crate::check::AssemblyError> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    let text = format!("{HEADER}{declarations}\n");
    let parsed = fsl_cst::parse(
        &qsl3309_parser_context,
        SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    let unit = build_unit(&parsed).expect("S2 builds the unit");
    PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        vec![m_actor_model()],
        Vec::new(),
        &crate::check::TestRoute::new().exec(),
    )
    .map(|_| ())
    .expect_err("the assembler refuses")
    .errors()
    .to_vec()
}

/// The one refusal `declarations` checks to, expecting exactly one.
fn protocol_causes(refusals: &[SemanticCheckRefusal]) -> Vec<&ProtocolAnchorCause> {
    refusals
        .iter()
        .map(|refusal| match refusal.cause.as_ref() {
            CheckCause::ProtocolAnchor(cause) => cause.as_ref(),
            other => panic!("a ProtocolAnchor cause, got {other:?}"),
        })
        .collect()
}

/// The one declaration named `name` of kind `kind`, in scope `scope`
/// (outermost first): the algorithm-level oracle `resolved_anchors`
/// assertions read against, so a test names the expected *target*, not
/// just "no refusal".
fn declaration_id(
    protocol: &ProtocolDeclarationForm,
    name: &str,
    kind: ProtocolNodeKind,
    scope: &[&str],
) -> ProtocolNodeId {
    let index = protocol
        .declarations
        .iter()
        .position(|declaration| {
            declaration.name.name == name
                && declaration.kind == kind
                && protocol
                    .scope_names(declaration.scope)
                    .into_iter()
                    .map(|name| name.name.as_str())
                    .eq(scope.iter().copied())
        })
        .unwrap_or_else(|| {
            panic!(
                "no {kind:?} named {name} in scope {scope:?}: {:?}",
                protocol.declarations
            )
        });
    ProtocolNodeId::new(index)
}

/// The indices of every scoped anchor at `site`, in source order.
fn anchors_at(protocol: &ProtocolDeclarationForm, site: AnchorSite) -> Vec<usize> {
    protocol
        .scoped_anchors
        .iter()
        .enumerate()
        .filter(|(_, anchor)| anchor.site == site)
        .map(|(index, _)| index)
        .collect()
}

/// The `RecoveryFlow` shape TC-510/511's own fixture uses (matching
/// `fsl-forms`'s `recovery_flow`), with `Main::Applied`/`Main::Committed`
/// resolved through the `compensate` template and `Tried`/`Undo`
/// resolved from inside `Main`. Declares channel `C` (FR-113-AC-7's
/// `receive-of` cases route a `receive` through it).
fn recovery_flow(commit: &str, main_extra: &str) -> String {
    format!(
        "protocol RecoveryFlow using pp over (input: M::Actor) on origin {{\n\
         role R on M::Actor;\n\
         channel C from R to R carries Boolean ordering unordered delivery at-most-once \
         capacity 1 overflow reject;\n\
         compensate Undo for Main::Applied as (failure: Boolean) by R \
         on M::Actor::op using e clock \"ticks\" {{\n\
         activate first (trigger: Boolean) when {{ true }} {{ }}\n\
         within [0,10]; attempts 2 of M::Try;\n\
         retry (current_attempt: M::Try, prior: M::Try) {{ true }};\n\
         commit {commit}; recover (recovery: Boolean) {{ true }}; }}\n\
         run sequence Main {{\n\
         attempt Tried by R on M::Actor::op contracts [] as (tried: Boolean) {{ true }};\n\
         {main_extra}\
         effect Applied of Tried as (applied: Boolean) {{ true }};\n\
         event Recovered by R for Undo as (notice: Boolean) {{ true }};\n\
         commit Committed by R as (committed: Boolean) {{ true }};\n\
         }}\n\
         finish End as (outcome: Boolean) {{ true }};\n\
         }}"
    )
}

/// A minimal `send`/`receive` protocol, its `receive` routed via
/// `channel`, with both `C` and `D` declared (FR-113-AC-7's channel
/// cases).
fn handoff_protocol(channel: &str) -> String {
    format!(
        "protocol Handoff using pp over (input: Boolean) on origin {{\n\
         role R on M::Actor;\n\
         channel C from R to R carries Boolean ordering unordered delivery at-most-once \
         capacity 1 overflow reject;\n\
         channel D from R to R carries Boolean ordering unordered delivery at-most-once \
         capacity 1 overflow reject;\n\
         run sequence Main {{\n\
         send Ping via C as (ping: Boolean) {{ true }};\n\
         receive Got via {channel} of Ping as (got: Boolean) {{ true }};\n\
         }}\n\
         finish End as (outcome: Boolean) {{ true }};\n\
         }}"
    )
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker authenticates clock choices against emitted and admitted packages.

mod modes;

use super::refinement_fixture::World;
use filament_exact::{Origin, Role};
use filament_semantic_value::identity_limits::IdentityLimits;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::simulation::model::{PackageModelInput, ReferenceExecution};
use fsl_package::{emit, temporal_clock_selection, EmitRequest};
use fsl_package_base::{EmitLimits, V2ReadLimits};
use fsl_package_read::analysis_view::AnalysisView;
use fsl_package_read::bare::{BarePackage, BareSupply};
use fsl_replay::{
    CheckItem, CheckedSubject, ModelTraceRefusal, ReplayRefusal, SettlementClockSelection,
    SubjectBinding, SubjectPackage,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_replay_certificate_check::certificate::clock_selection::validate_settlement_clocks;
use fsl_replay_spine::route::{route_ctx, test_bounds};
use ix_trace_rs::trace;
use serde_json::json;
use std::sync::Arc;

#[test]
#[trace("FR-1051-AC-43")]
fn package_clock_preflight_binds_distinct_authorities_of_the_same_profile_kind() {
    let world = World::new(
        "profile boundary = \"filament.temporal.event-position.false-extension/v1\";\n\
         temporal ClockA using boundary over (c: Impl::Counter) clock \"model-steps\" on origin {\n\
           always[0, 1] (holds(c.value >= 0) and holds(c.value >= 0))\n\
         }\n\
         temporal ClockB using boundary over (c: Impl::Counter) clock \"model-steps\" on origin {\n\
           always[0, 1] holds(c.value >= -1)\n\
         }",
    );
    let source_rows: Vec<_> = world
        .package()
        .checked()
        .temporal_clauses()
        .iter()
        .map(|node| {
            let facts = world
                .package()
                .checker_record()
                .temporal_clause_facts_of(node)
                .expect("the source declaration span");
            temporal_clock_selection(
                world.package().checker_record().source().clone(),
                facts.span(),
                filament_contract_model::ClockConfiguration::EventPosition {
                    sequence_authority: "events".into(),
                },
            )
        })
        .collect();
    assert_eq!(source_rows.len(), 2);
    let mut request = EmitRequest::new(EmitLimits::fixture()).through_original_operation();
    request.temporal_selections = Some(&source_rows);
    let emission = emit(world.package(), &request).expect("the configured source");
    let original: serde_json::Value =
        serde_json::from_slice(emission.package().bytes()).expect("the emitted package");
    let original_admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        world.package_provision(),
        V2ReadLimits::fixture(),
    )
    .expect("the original package's node-held and document-held identities");
    let positions = ["ClockA", "ClockB"].map(|name| {
        let named = original_admitted
            .temporal_clause_names()
            .unwrap()
            .iter()
            .find(|row| row.name.as_ref() == name)
            .unwrap();
        let key = original_admitted
            .structural_key(&named.declaration)
            .expect("the declared document-held identity resolves");
        (0..original_admitted.graph().node_count())
            .find(|at| original_admitted.structural_key_at(*at) == Some(key))
            .expect("the exact graph position of that structural identity")
    });
    let authorities = ["clock-owner-a", "clock-owner-b"];
    for reversed in [false, true] {
        let mut wire = original.clone();
        let selections = wire["lock"]["profile_selections"]
            .as_array_mut()
            .expect("the selected definitions");
        let at = selections
            .iter()
            .position(|row| {
                row["role"] == "temporal_profile"
                    && row["definition"]["identity"].as_str()
                        == Some(source_rows[0].definition.identity.as_ref())
            })
            .expect("the original bounded profile");
        selections[at]["definition"]["authority"] = json!(authorities[0]);
        let mut second = selections[at].clone();
        second["definition"]["authority"] = json!(authorities[1]);
        selections.insert(at + 1, second);
        if reversed {
            selections.swap(at, at + 1);
        }
        for (index, position) in positions.into_iter().enumerate() {
            let node = &mut wire["semantic_graph"]["nodes"][position];
            assert_eq!(node["semantic_form"], "temporal_clause");
            assert_eq!(
                node["body"]["operation"]["laws"][0]["role"],
                "temporal_profile"
            );
            node["body"]["operation"]["laws"][0]["definition"]["authority"] =
                json!(authorities[index]);
        }
        let bytes = serde_json::to_vec(&wire).unwrap();
        let limits = V2ReadLimits::fixture();
        let admitted =
            fsl_package::admit_checked_package(&bytes, world.package_provision(), limits)
                .expect("both exact same-kind selections are legitimate package input");
        let bounds = test_bounds();
        let ctx = route_ctx(&bounds, filament_eval::StorageLimits::default());
        // These unchanged model/object/field identities come from the
        // shared owner; no source-body equality is asserted for the wire variant.
        let identities =
            fsl_package_read::identity_rows(&emission, &admitted, ctx.bounds(), ctx.builder())
                .expect("the unchanged model identities");
        let bare = BarePackage::new(&admitted)
            .with_supply(
                BareSupply {
                    identities: &identities,
                    equality: None,
                },
                ctx.bounds(),
                ctx.builder(),
            )
            .expect("the original identity supply");
        let input = PackageModelInput::of_bounded(
            &bare,
            world.package_provision(),
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("the package's native model forms")
        .with_reference_budget(
            Arc::new(ReferenceExecution::new(ctx.bounds(), ctx.builder())),
            IdentityLimits {
                input_bytes: 1_000_000,
            },
        );
        for (index, name) in ["ClockA", "ClockB"].into_iter().enumerate() {
            let named = admitted
                .temporal_clause_names()
                .unwrap()
                .iter()
                .find(|row| row.name.as_ref() == name)
                .unwrap();
            let claim = OccurrenceKey::new(
                bare.node_key(&named.declaration, ctx.bounds(), ctx.builder())
                    .expect("bounded key read")
                    .expect("the clock clause is present"),
                Origin::construct(
                    Role::construct("claim".to_owned(), fixture_bounds(), fixture_storage())
                        .unwrap(),
                    named.occurrence,
                    fixture_bounds(),
                    fixture_storage(),
                )
                .unwrap(),
            );
            let clause = input
                .temporal_run_clause(&claim, 100_000, fixture_bounds(), fixture_storage())
                .expect("the actual package clause and profile");
            if name == "ClockA" {
                let view = bare
                    .temporal_subject(&named.declaration, ctx.bounds(), ctx.builder())
                    .expect("the live route can read the temporal subject")
                    .expect("the named declaration is a temporal subject");
                let uses = view.formula_graph();
                assert!(
                    uses.iter().enumerate().any(|(at, node)| {
                        uses[..at].iter().any(|prior| prior.node == node.node)
                    }),
                    "the admitted formula genuinely shares one native node"
                );
                // The native formula reader retains its own typed stop;
                // the binding below needs only admitted metadata rows.
                assert!(matches!(
                    fsl_package_read::checked_views::temporal_subject_within(
                        &admitted,
                        &named.declaration,
                        1,
                        ctx.bounds(),
                        ctx.builder(),
                    ),
                    Ok(Err(
                        fsl_package_read::checked_views::ViewRefusal::FormulaTooLarge
                    ))
                ));
            }
            let mut selected = source_rows[index].clone();
            selected.definition.authority = authorities[index].into();
            let simulation = world.concrete_request();
            let subject = CheckedSubject {
                package: SubjectPackage::Package(&input),
                binding: SubjectBinding {
                    packages: simulation.packages,
                    snapshots: simulation.snapshots,
                    initial: simulation.initial,
                    universe_selectors: Vec::new(),
                    universes: simulation.universes,
                },
                limits: simulation.limits,
                proof_bounds: Vec::new(),
                expansions: Default::default(),
                reference_budget: None,
            };
            validate_settlement_clocks(&subject, CheckItem::Clause { claim: &claim }, &[],
                &SettlementClockSelection::RetainedNative, &ctx)
                .expect("the top-level gate authenticates the actual retained bounded clock without a formula read");
            assert!(
                validate_settlement_clocks(
                    &subject,
                    CheckItem::Clause { claim: &claim },
                    &[],
                    &SettlementClockSelection::Configured(Vec::new()),
                    &ctx,
                )
                .is_err(),
                "an explicitly empty configured clock is not the retained-native selector"
            );
            assert!(
                validate_settlement_clocks(
                    &subject,
                    CheckItem::Clause { claim: &claim },
                    std::slice::from_ref(&selected),
                    &SettlementClockSelection::RetainedNative,
                    &ctx,
                )
                .is_err(),
                "retained-native cannot accept repeated external clock rows"
            );
            validate_settlement_clocks(
                &subject,
                CheckItem::Clause { claim: &claim },
                std::slice::from_ref(&selected),
                &SettlementClockSelection::Configured(vec![selected.clone()]),
                &ctx,
            )
            .expect(
                "the top-level configured gate retains the exact full profile authority and region",
            );
            assert_eq!(
                clause.profile().identity(),
                selected.definition.identity.as_ref(),
                "the reconstructed clause has the profile authenticated by the clock gate"
            );
            let foreign_rows = [authorities[1 - index], "not-selected"].map(|wrong| {
                let mut different = selected.clone();
                different.definition.authority = wrong.into();
                different
            });
            let mut wrong_region = selected;
            wrong_region.declaration_span.start += 1;
            for wrong in foreign_rows.into_iter().chain([wrong_region]) {
                let refusal = validate_settlement_clocks(
                    &subject,
                    CheckItem::Clause { claim: &claim },
                    std::slice::from_ref(&wrong),
                    &SettlementClockSelection::Configured(vec![wrong.clone()]),
                    &ctx,
                )
                .expect_err("another full authority or declaration region cannot supply the clock");
                let ReplayRefusal::ModelTrace(error) = refusal else {
                    panic!("expected a clock refusal, got {refusal:?}");
                };
                let ModelTraceRefusal::ClockSelection(unresolved) = *error else {
                    panic!("expected an unresolved clause root, got {error:?}");
                };
                assert_eq!(unresolved.root, claim);
            }
        }
    }
}

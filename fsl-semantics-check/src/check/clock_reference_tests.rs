// SPDX-License-Identifier: AGPL-3.0-or-later
//! Integration tests for check-owned clock declaration publication.

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use crate::check::SourceCheckedGraph;
    use crate::check::{test_support::ZeroRewardEvaluator, PackageDeclarations};
    use crate::model::intake::SelectedModels;
    use filament_exact::Identifier;
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_semantics_model::model::clock_reference::identity::DeclarationScope;
    use fsl_semantics_model::model::clock_reference::normalization::*;
    use fsl_semantics_value::value::identity::SourceOwner;
    use ix_trace_rs::trace;

    fn source_graph() -> SourceCheckedGraph {
        let qsl3309_parser_context = fsl_cst::ParserContext::new();
        let text = "language \"ix:native\" edition \"1-draft\";
            profile t = \"filament.temporal.complete/v1\";
            dimension Time; unit ms : Time = rational(1, 1);
            record W { c: Clock; }
            object O { w: W; d: Clock; }
            time O dense unit ms;";
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            fsl_foundation::SourceIdentity::new("test", "clock-table"),
            "clocks.native",
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .expect("source clock fixture parses");
        assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
        let forms = fsl_forms::build_unit(&parsed).expect("source clock forms");
        let mut declarations = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            "clock-table-test".to_owned(),
            forms,
            SelectedModels::fixture_entries(Vec::new()),
            Vec::new(),
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
        .expect("source clock declarations");
        let exec = crate::check::stage_exec::StageExec::roomy();
        let pending = declarations
            .link_dispatch(
                crate::model::accounting::ModelNormalizationLimits::default(),
                exec.bounds(),
                exec.storage(),
            )
            .expect("source dispatch links");
        declarations
            .check(
                CheckMode::Linked,
                CheckingLimits::default(),
                &ZeroRewardEvaluator,
            )
            .map_err(|refusals| pending.report(refusals))
            .expect("source clocks check and publish their table")
    }

    #[trace("FR-1040-AC-9", "TC-3084")]
    #[test]
    fn checked_source_publishes_full_original_member_chains() {
        let graph = source_graph();
        let table = graph.clock_declaration_table();
        assert_eq!(table.entries().count(), 2);
        let nested = table
            .entries()
            .find(|(_, origin)| origin.0.len() == 2)
            .expect("nested record clock retains two original fields");
        let names: Vec<_> = nested
            .1
             .0
            .iter()
            .map(|member| match member {
                OriginalClockMemberOrigin::Source { qualified_name, .. } => qualified_name
                    .iter()
                    .map(Identifier::as_str)
                    .collect::<Vec<_>>(),
                other => panic!("source provenance was lost: {other:?}"),
            })
            .collect();
        assert_eq!(names, [vec!["O", "w"], vec!["W", "c"]]);
        let alias_view = ClockDeclarationTable::from_entries(
            table
                .entries()
                .chain(table.entries())
                .map(|(template, origin)| (template.clone(), origin.clone())),
        )
        .expect("repeated authenticated aliases are one view");
        assert_eq!(alias_view.entries().count(), 2);
        let shared = table.clone();
        assert!(table.shares_storage_for_test(&shared));
    }

    #[trace("FR-1040-AC-9", "TC-3084")]
    #[test]
    fn collision_names_both_checked_origins_and_returns_no_table() {
        let graph = source_graph();
        let entries: Vec<_> = graph.clock_declaration_table().entries().collect();
        let (template, first) = entries[0];
        let (_, second) = entries[1];
        assert_ne!(first, second, "fixture has distinct original declarations");
        let error = ClockDeclarationTable::from_entries([
            (template.clone(), first.clone()),
            (template.clone(), second.clone()),
        ])
        .expect_err("distinct original chains cannot share a normalized identity");
        assert_eq!(&error.first, first);
        assert_eq!(&error.second, second);
        let cause = crate::check::CheckCause::DuplicateClockDeclaration(Box::new(error));
        assert_eq!(
            cause.code(),
            fsl_foundation::diagnostic::Code::ConflictingDeclaration
        );
        assert_eq!(cause.cause(), Some("duplicate-declaration"));
        let mut other = template.clone();
        let DeclarationScope::Source { identity, .. } = &mut other.scope else {
            panic!("source fixture");
        };
        *identity = "independent-unit".to_owned();
        let distinct = ClockDeclarationTable::from_entries([
            (template.clone(), first.clone()),
            (other, second.clone()),
        ])
        .expect("identical paths in different authenticated scopes coexist");
        assert_eq!(distinct.entries().count(), 2);
    }

    #[trace("FR-1040-AC-9", "TC-3084")]
    #[test]
    fn complete_ownership_ambiguity_retains_both_original_source_units() {
        let facts: Vec<_> = ["first", "second"]
            .into_iter()
            .map(|authority| SourceDeclarationFact {
                owner: SourceOwner::new(authority, "shared-identity").expect("source owner"),
                node: crate::check::test_exact::node_key_of(
                    "checked",
                    vec![filament_exact::PathSegment::Text(authority.to_owned())],
                    0,
                )
                .expect("transient typed join key"),
                name: vec![crate::check::test_exact::identifier("W")],
                original: None,
            })
            .collect();
        let declarations = SourceDeclarations::from_facts(
            facts,
            crate::check::test_exact::bounds(),
            crate::check::test_exact::storage(),
        )
        .expect("within the fixture limits")
        .expect("two authenticated units");
        assert_eq!(
            declarations
                .row_scope(
                    "W",
                    crate::check::test_exact::bounds(),
                    crate::check::test_exact::storage()
                )
                .expect("no global short-name lookup"),
            None
        );
        let error = declarations
            .row_scope(
                "ix://shared-identity/W",
                crate::check::test_exact::bounds(),
                crate::check::test_exact::storage(),
            )
            .expect_err("one full rendering cannot select either authenticated source unit");
        let ClockDeclarationResolutionError::Ambiguous(ambiguity) = error else {
            panic!("ownership ambiguity must retain its typed refusal");
        };
        let authorities: Vec<_> = [&ambiguity.first, &ambiguity.second]
            .into_iter()
            .map(|origin| match origin {
                OriginalClockMemberOrigin::Source { owner, .. } => owner.authority(),
                other => panic!("source provenance was lost: {other:?}"),
            })
            .collect();
        assert_eq!(authorities, ["first", "second"]);
        let cause = crate::check::CheckCause::AmbiguousClockDeclaration(ambiguity);
        assert_eq!(
            cause.code(),
            fsl_foundation::diagnostic::Code::AmbiguousDeclaration
        );
        assert_eq!(cause.cause(), Some("ambiguous-name"));
    }
}

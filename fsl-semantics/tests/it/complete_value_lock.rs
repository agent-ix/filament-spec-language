// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `Value` family's definition selection and layer admission.

use std::collections::BTreeSet;

use filament_exact::DivisionProfile;
use filament_semantic_value::definition::SelectionRefusalCode;
use fsl_semantics::value::{
    admit_selection, always_roles, qualification_roles, DefinitionRole, HeaderLayer, LayerForm,
    Trigger,
};
use ix_trace_rs::trace;

/// The role enum is the single closed mapping from role names to identities.
#[test]
fn the_closed_roles_resolve_to_distinct_identity_references() {
    let roles = DefinitionRole::ALL;
    let identities: BTreeSet<_> = roles.iter().map(|role| role.identity()).collect();
    assert_eq!(identities.len(), DefinitionRole::ALL.len());
    for role in roles {
        assert_eq!(DefinitionRole::from_code(role.as_str()), Some(role));
        assert!(!role.identity().is_empty(), "{role:?}");
        assert_eq!(
            serde_json::to_value(role.reference()).unwrap(),
            serde_json::json!({"authority": "agent-ix", "identity": role.identity()})
        );
    }
}

/// The always roles named by FSpec's complete-value package selection.
const REQUIRED: [DefinitionRole; 14] = [
    DefinitionRole::Edition,
    DefinitionRole::Root,
    DefinitionRole::CompoundUnit,
    DefinitionRole::CompoundUnitSchema,
    DefinitionRole::CompoundUnitVectors,
    DefinitionRole::RulePackageContract,
    DefinitionRole::RuleSharedGrammar,
    DefinitionRole::RuleAd005,
    DefinitionRole::RuleFr140,
    DefinitionRole::RuleFr141,
    DefinitionRole::RuleFr142,
    DefinitionRole::RuleFr147,
    DefinitionRole::RuleFr148,
    DefinitionRole::RuleFr149,
];

/// Each trigger binds its exact profile without admitting additional roles.
#[trace("FSpec-FR-001-AC-5", "FSpec-FR-001-AC-7")]
#[test]
fn complete_value_selection_admits_the_required_and_triggered_roles() {
    use DefinitionRole::{
        IeeeProfile, IntegerDivisionEuclidean, IntegerDivisionFloor, IntegerDivisionTruncating,
        TextProfile,
    };
    use Trigger::{IeeeOperation, IntegerDivRem, TextBearing};

    let cases: [(&[Trigger], &[DefinitionRole], Option<DivisionProfile>); 7] = [
        (&[], &[], None),
        (&[TextBearing], &[TextProfile], None),
        (&[IeeeOperation], &[IeeeProfile], None),
        (
            &[IntegerDivRem],
            &[IntegerDivisionEuclidean],
            Some(DivisionProfile::Euclidean),
        ),
        (
            &[IntegerDivRem],
            &[IntegerDivisionFloor],
            Some(DivisionProfile::Floor),
        ),
        (
            &[IntegerDivRem],
            &[IntegerDivisionTruncating],
            Some(DivisionProfile::Truncating),
        ),
        (
            &[TextBearing, IeeeOperation, IntegerDivRem],
            &[TextProfile, IeeeProfile, IntegerDivisionFloor],
            Some(DivisionProfile::Floor),
        ),
    ];

    for (triggers, profiles, law) in cases {
        let roles = REQUIRED.into_iter().chain(profiles.iter().copied());
        let trigger_codes: Vec<_> = triggers.iter().map(|trigger| trigger.as_str()).collect();
        let role_codes: Vec<_> = roles.clone().map(DefinitionRole::as_str).collect();
        let admitted = admit_selection(&trigger_codes, &role_codes).unwrap();
        assert_eq!(
            admitted.triggers(),
            &triggers.iter().copied().collect::<BTreeSet<_>>()
        );
        assert_eq!(admitted.roles(), &roles.collect::<BTreeSet<_>>());
        assert_eq!(admitted.division_profile(), law);
    }
}

/// The package-selection rules own the exact refusal codes and their order.
#[trace("FSpec-FR-001-AC-5", "FSpec-FR-001-AC-7")]
#[test]
fn complete_value_selection_reports_the_first_refusal() {
    use SelectionRefusalCode::*;

    let cases: [(&[&str], &[&str], SelectionRefusalCode); 11] = [
        (&["host_float"], &[], SelectionUnknownTrigger),
        (
            &["text_bearing", "text_bearing"],
            &["text_profile"],
            SelectionDuplicateTrigger,
        ),
        (
            &["text_bearing", "text_bearing", "host_float"],
            &["text_profile"],
            SelectionUnknownTrigger,
        ),
        (
            &["ieee_operation", "ieee_operation"],
            &["ieee_profile", "installed_unicode"],
            SelectionDuplicateTrigger,
        ),
        (&[], &["installed_unicode"], SelectionUnknownRole),
        (
            &["text_bearing"],
            &["text_profile", "text_profile"],
            SelectionDuplicateRole,
        ),
        (
            &["integer_div_rem"],
            &["integer_division_euclidean", "integer_division_truncating"],
            SelectionAlternativeConflict,
        ),
        (&["integer_div_rem"], &[], SelectionTriggerUnsatisfied),
        (&["text_bearing"], &[], SelectionTriggerUnsatisfied),
        (
            &[],
            &["integer_division_floor"],
            SelectionUntriggeredProfile,
        ),
        (&[], &["ieee_profile"], SelectionUntriggeredProfile),
    ];
    let required: Vec<_> = REQUIRED.into_iter().map(DefinitionRole::as_str).collect();
    let mut seen = BTreeSet::new();
    for (triggers, extra_roles, expected) in cases {
        let roles: Vec<_> = required.iter().chain(extra_roles).copied().collect();
        let actual = admit_selection(triggers, &roles).unwrap_err();
        assert_eq!(actual, expected, "triggers {triggers:?}, roles {roles:?}");
        seen.insert(actual);
    }
    for omitted in REQUIRED {
        let roles: Vec<_> = REQUIRED
            .into_iter()
            .filter(|role| *role != omitted)
            .map(DefinitionRole::as_str)
            .collect();
        let actual = admit_selection(&[], &roles).unwrap_err();
        assert_eq!(actual, SelectionRequiredMissing, "omitted {omitted:?}");
        seen.insert(actual);
    }
    assert_eq!(seen, SelectionRefusalCode::ALL.into_iter().collect());
}

/// FR-110-AC-7: a selected layer's closure holds the layer and every layer
/// its `requires` edges name, transitively, in the lock's row order, and no
/// layer that requires it.
#[trace("TC-490", "FR-110-AC-7")]
#[test]
fn the_requires_closure_of_each_layer_is_computed() {
    use HeaderLayer::{
        ModelComplete, StateCore, StateGraph, StateQueries, TemporalComplete, ValueComplete,
    };
    let expected: [(HeaderLayer, &[HeaderLayer]); 6] = [
        (StateCore, &[StateCore]),
        (StateQueries, &[StateCore, StateQueries]),
        (StateGraph, &[StateCore, StateQueries, StateGraph]),
        (ValueComplete, &[StateCore, ValueComplete]),
        (
            ModelComplete,
            &[
                StateCore,
                StateQueries,
                StateGraph,
                ValueComplete,
                ModelComplete,
            ],
        ),
        (
            TemporalComplete,
            &[
                StateCore,
                StateQueries,
                StateGraph,
                ValueComplete,
                ModelComplete,
                TemporalComplete,
            ],
        ),
    ];
    for (selected, closure) in expected {
        assert_eq!(HeaderLayer::closure(&[selected]), closure, "{selected:?}");
    }
    // A union of selections is the union of their closures.
    assert_eq!(
        HeaderLayer::closure(&[StateQueries, ValueComplete]),
        [StateCore, StateQueries, ValueComplete]
    );
    assert_eq!(HeaderLayer::closure(&[]), Vec::<HeaderLayer>::new());
}

/// FR-110-AC-8: the admitted-form set of a layer is the forms of its closure.
/// State core holds no named predicate, state queries do, and no layer
/// admits a form that only a wider layer adds.
#[trace("TC-490", "FR-110-AC-8")]
#[test]
fn a_layer_admits_the_forms_of_its_closure_and_no_wider_layer() {
    use HeaderLayer::{StateCore, StateGraph, StateQueries, ValueComplete};
    use LayerForm::{
        FunctionDeclaration, NamedPredicateCall, ObjectNavigation, PredicateDeclaration,
        SequenceQuery, StateClause, ValueConstruct,
    };
    assert!(StateCore.admits(StateClause));
    for form in [
        PredicateDeclaration,
        NamedPredicateCall,
        SequenceQuery,
        ObjectNavigation,
        FunctionDeclaration,
        ValueConstruct,
    ] {
        assert!(!StateCore.admits(form), "state core admits {form:?}");
    }
    for form in [
        StateClause,
        PredicateDeclaration,
        NamedPredicateCall,
        SequenceQuery,
    ] {
        assert!(StateQueries.admits(form), "queries refuses {form:?}");
    }
    for form in [ObjectNavigation, FunctionDeclaration, ValueConstruct] {
        assert!(!StateQueries.admits(form), "queries admits {form:?}");
    }
    assert!(StateGraph.admits(ObjectNavigation));
    assert!(!StateGraph.admits(FunctionDeclaration));
    assert!(ValueComplete.admits(FunctionDeclaration));
    assert!(ValueComplete.admits(ValueConstruct));
}

/// FR-110-AC-1: the qualification rows a package selects follow the lock's
/// `package_selection.layer`: the `always` rules when the layers hold
/// `filament.value.complete/v1`, and the `without_layer` rows otherwise.
#[trace("TC-490", "FR-110-AC-1")]
#[test]
fn the_qualification_rows_follow_the_value_complete_layer() {
    assert_eq!(
        qualification_roles(&HeaderLayer::closure(&[HeaderLayer::ValueComplete])),
        always_roles()
    );
    assert_eq!(
        qualification_roles(&HeaderLayer::closure(&[HeaderLayer::StateGraph])),
        [DefinitionRole::Edition]
    );
}

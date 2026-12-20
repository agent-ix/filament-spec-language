// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1022, TC-1023 and TC-195 N10/N11 (FR-081-AC-9, FR-081-AC-10): the
//! retained one-edge facts expand to the path-form facts of an independent
//! enumeration over the original declarations, and a mis-wired link is refused.

use filament_checked::key::DeclarationKey;
use filament_checked::model::domain_package::DomainPackageRef;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::domain_package::{
    DomainPackage, DomainPackageRecord, FieldMemberRecord, Multiplicity, ObjectTypeRecord,
    ValueTypeRef,
};
use fsl_semantics::model::domain_package_fixture::DomainPackageRefFixture as _;
use fsl_semantics::model::key::{
    DerivationDefect, EffectiveId, RULE_INHERIT, RULE_QUALIFY, RULE_REDEFINE, RULE_SUBSET,
};
use fsl_semantics::model::links::{ExpandError, Links};
use fsl_semantics::model::normalize::{
    EffectiveView, ModelRefusalCause, NormalizeOutcome, ViewEntry,
};
use ix_trace_rs::trace;

const PREFIX: &str = "ix://test/orders/";

/// One object type of a fixture and its direct supertypes.
#[derive(Clone)]
struct TypeDecl {
    name: &'static str,
    parents: Vec<&'static str>,
}

/// One field of a fixture.
#[derive(Clone)]
struct FieldDecl {
    name: &'static str,
    owner: &'static str,
    redefines: Option<&'static str>,
    subsets: Vec<&'static str>,
}

#[derive(Clone)]
struct Fixture {
    types: Vec<TypeDecl>,
    fields: Vec<FieldDecl>,
}

fn key(name: &str) -> DeclarationKey {
    DeclarationKey::fixture(format!("{PREFIX}{name}"))
}

fn ty(name: &'static str, parents: &[&'static str]) -> TypeDecl {
    TypeDecl {
        name,
        parents: parents.to_vec(),
    }
}

fn fld(
    name: &'static str,
    owner: &'static str,
    redefines: Option<&'static str>,
    subsets: &[&'static str],
) -> FieldDecl {
    FieldDecl {
        name,
        owner,
        redefines,
        subsets: subsets.to_vec(),
    }
}

impl Fixture {
    fn package(&self) -> DomainPackage {
        let mut records: Vec<DomainPackageRecord> = self
            .types
            .iter()
            .map(|decl| {
                DomainPackageRecord::ObjectType(ObjectTypeRecord {
                    key: key(decl.name),
                    interface_features: None,
                    abstract_type: false,
                    supertypes: decl.parents.iter().map(|parent| key(parent)).collect(),
                })
            })
            .collect();
        records.extend(self.fields.iter().map(|decl| {
            DomainPackageRecord::FieldMember(FieldMemberRecord {
                key: key(decl.name),
                owner: key(decl.owner),
                value_type: ValueTypeRef::Package(key(self.types[0].name)),
                multiplicity: Multiplicity {
                    lower: 0,
                    upper: Some(1),
                    ordered: false,
                    unique: true,
                },
                presence: filament_exact::Presence::Required,
                subsets: decl.subsets.iter().map(|target| key(target)).collect(),
                redefines: decl.redefines.map(key),
                position: 0,
            })
        }));
        DomainPackage::new(DomainPackageRef::fixture("n01"), records)
    }

    fn view(&self) -> EffectiveView {
        match crate::kernel::normalize(&self.package(), ModelNormalizationLimits::default()) {
            NormalizeOutcome::Completed(view) => view,
            other => panic!("the fixture normalizes, got {other:?}"),
        }
    }

    fn parents_of(&self, name: &str) -> Vec<String> {
        let mut parents: Vec<String> = self
            .types
            .iter()
            .find(|decl| decl.name == name)
            .map(|decl| decl.parents.iter().map(|parent| full(parent)).collect())
            .unwrap_or_default();
        parents.sort();
        parents
    }
}

fn full(name: &str) -> String {
    format!("{PREFIX}{name}")
}

fn four_type_chain() -> Fixture {
    Fixture {
        types: vec![
            ty("T0", &[]),
            ty("T1", &["T0"]),
            ty("T2", &["T1"]),
            ty("T3", &["T2"]),
        ],
        fields: vec![fld("T0/f", "T0", None, &[])],
    }
}

fn five_type_chain_with_phase_four_facts() -> Fixture {
    Fixture {
        types: vec![
            ty("T0", &[]),
            ty("T1", &["T0"]),
            ty("T2", &["T1"]),
            ty("T3", &["T2"]),
            ty("T4", &["T3"]),
        ],
        fields: vec![
            fld("T0/f", "T0", None, &[]),
            fld("T0/k", "T0", None, &[]),
            fld("T1/s", "T1", None, &["T0/k"]),
            fld("T4/g", "T4", Some("T0/f"), &[]),
        ],
    }
}

fn diamond() -> Fixture {
    Fixture {
        types: vec![
            ty("A", &[]),
            ty("B", &["A"]),
            ty("C", &["A"]),
            ty("D", &["B", "C"]),
        ],
        fields: vec![fld("A/f", "A", None, &[])],
    }
}

/// A diamond whose descendant `D/g` redefines `A/f`, a second redefiner
/// `C/h` on another branch, and a subsetting field `B/s`.
fn hidden_redefinition() -> Fixture {
    Fixture {
        types: vec![
            ty("A", &[]),
            ty("B", &["A"]),
            ty("C", &["A"]),
            ty("D", &["B", "C"]),
        ],
        fields: vec![
            fld("A/f", "A", None, &[]),
            fld("A/k", "A", None, &[]),
            fld("B/s", "B", None, &["A/k"]),
            fld("C/h", "C", Some("A/f"), &[]),
            fld("D/g", "D", Some("A/f"), &[]),
        ],
    }
}

// ---- the independent enumeration over the original declarations ----------

type Path = Vec<String>;

/// Every supertype path from `from`, in ascending-key depth-first order,
/// each as the list of types after `from`.
fn paths_from(fixture: &Fixture, from: &str) -> Vec<Path> {
    let mut out = Vec::new();
    for parent in fixture.parents_of(from) {
        let bare = parent.trim_start_matches(PREFIX).to_owned();
        out.push(vec![parent.clone()]);
        for rest in paths_from(fixture, &bare) {
            let mut path = vec![parent.clone()];
            path.extend(rest);
            out.push(path);
        }
    }
    out
}

/// The least path from `from` to `owner`: empty when they are the same type.
fn least_path(fixture: &Fixture, from: &str, owner: &str) -> Option<Path> {
    if from == owner {
        return Some(Vec::new());
    }
    paths_from(fixture, from)
        .into_iter()
        .find(|path| path.last().map(String::as_str) == Some(&full(owner)))
}

fn reaches(fixture: &Fixture, from: &str, owner: &str) -> bool {
    least_path(fixture, from, owner).is_some()
}

/// One path-form fact: `(phase, rule rank, rule name, inputs)`.
type Expected = (u8, u8, &'static str, Vec<String>);

fn sorted(mut facts: Vec<Expected>) -> Vec<(&'static str, Vec<String>)> {
    facts.sort_by(|a, b| (a.0, &a.3, a.1).cmp(&(b.0, &b.3, b.1)));
    facts
        .into_iter()
        .map(|(_, _, rule, inputs)| (rule, inputs))
        .collect()
}

fn expected_type(fixture: &Fixture, name: &str) -> Vec<(&'static str, Vec<String>)> {
    let mut facts: Vec<Expected> = vec![(2, 2, "qualify", vec![full(name)])];
    facts.extend(
        paths_from(fixture, name)
            .into_iter()
            .map(|path| (3, 2, "inherit", path)),
    );
    sorted(facts)
}

fn expected_member(
    fixture: &Fixture,
    at: &str,
    member: &FieldDecl,
) -> Vec<(&'static str, Vec<String>)> {
    let mut facts: Vec<Expected> = Vec::new();
    if member.owner == at {
        facts.push((2, 2, "qualify", vec![full(member.name)]));
    } else {
        for path in paths_from(fixture, at) {
            if path.last().map(String::as_str) == Some(&full(member.owner)) {
                let mut inputs = path;
                inputs.push(full(member.name));
                facts.push((3, 2, "inherit", inputs));
            }
        }
    }
    let path_to = |owner: &str| -> Path {
        least_path(fixture, at, owner).expect("the owner reaches the type")
    };
    // This member's own `subsets` and `redefines`.
    for target in &member.subsets {
        let mut inputs = path_to(member.owner);
        inputs.extend([full(member.name), full(target)]);
        facts.push((4, 1, "subset", inputs));
    }
    if let Some(target) = member.redefines {
        let mut inputs = path_to(member.owner);
        inputs.extend([full(member.name), full(target)]);
        facts.push((4, 0, "redefine", inputs));
    }
    // Every redefiner of this member whose owner reaches the type.
    for redefiner in &fixture.fields {
        if redefiner.redefines == Some(member.name) && reaches(fixture, at, redefiner.owner) {
            let mut inputs = path_to(redefiner.owner);
            inputs.extend([full(redefiner.name), full(member.name)]);
            facts.push((4, 0, "redefine", inputs));
        }
    }
    sorted(facts)
}

fn rule_name(fact: &fsl_semantics::model::links::PathFact) -> &'static str {
    if fact.rule == RULE_QUALIFY {
        "qualify"
    } else if fact.rule == RULE_INHERIT {
        "inherit"
    } else if fact.rule == RULE_SUBSET {
        "subset"
    } else if fact.rule == RULE_REDEFINE {
        "redefine"
    } else {
        panic!("a fact cites a rule outside the four")
    }
}

// ---- the test oracle's own expansion through the parent identities --------

fn entry_by_id(view: &EffectiveView, id: &EffectiveId) -> ViewEntry {
    view.declarations()
        .iter()
        .find(|entry| {
            entry
                .effective_id(&crate::kernel::bounds(), &crate::kernel::storage())
                .expect("the roomy test limits stop nothing")
                == *id
        })
        .expect("a linked parent is in the view")
        .to_entry(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the roomy test limits stop nothing")
}

/// The inherit paths of `entry` read straight off the links.
fn oracle_inherit(view: &EffectiveView, entry: &ViewEntry) -> Vec<Path> {
    let is_member = entry.preimage.owner_effective_type.is_some();
    let mut out = Vec::new();
    for fact in &entry.preimage.derivation {
        if fact.rule != RULE_INHERIT {
            continue;
        }
        let parent = entry_by_id(view, fact.parent.as_ref().expect("an inherit fact links"));
        let head = full_name(&fact.inputs[0]);
        let below = oracle_inherit(view, &parent);
        if !is_member {
            out.push(vec![head.clone()]);
            for rest in below {
                let mut path = vec![head.clone()];
                path.extend(rest);
                out.push(path);
            }
        } else if below.is_empty() {
            out.push(vec![head]);
        } else {
            for rest in below {
                let mut path = vec![head.clone()];
                path.extend(rest);
                out.push(path);
            }
        }
    }
    out
}

fn full_name(key: &DeclarationKey) -> String {
    key.node.clone()
}

// ---- tests ----------------------------------------------------------------

fn check_against_enumeration(fixture: &Fixture) {
    let view = fixture.view();
    let links = view.links().expect("a normalized view's links are exact");
    for entry in view.declarations() {
        let original = entry.original().node.trim_start_matches(PREFIX).to_owned();
        let expected = match entry.owner_effective_type().as_ref() {
            None => expected_type(fixture, &original),
            Some(owner) => {
                let owner_entry = entry_by_id(&view, owner);
                let at = owner_entry
                    .preimage
                    .original
                    .node
                    .trim_start_matches(PREFIX);
                let member = fixture
                    .fields
                    .iter()
                    .find(|decl| decl.name == original)
                    .expect("a member is a fixture field");
                expected_member(fixture, at, member)
            }
        };
        let expanded = links
            .expand(
                &entry
                    .effective_id(&crate::kernel::bounds(), &crate::kernel::storage())
                    .expect("the roomy test limits stop nothing"),
                1_000_000,
            )
            .expect("the expansion fits");
        let actual: Vec<(&str, Vec<String>)> = expanded
            .iter()
            .map(|fact| {
                (
                    rule_name(fact),
                    fact.inputs.iter().map(|input| input.node.clone()).collect(),
                )
            })
            .collect();
        assert_eq!(actual, expected, "expansion of {original}");
        assert!(
            expanded
                .iter()
                .enumerate()
                .all(|(position, fact)| fact.ordinal == position),
            "zero-based ordinals of {original}"
        );

        // The inherit facts also equal the paths read off the links by this
        // test, without the production expansion.
        let read: Vec<Path> = oracle_inherit(
            &view,
            &entry
                .to_entry(&crate::kernel::bounds(), &crate::kernel::storage())
                .expect("the roomy test limits stop nothing"),
        );
        let enumerated: Vec<Path> = expected
            .iter()
            .filter(|(rule, _)| *rule == "inherit")
            .map(|(_, inputs)| match entry.owner_effective_type() {
                None => inputs.clone(),
                Some(_) => inputs[..inputs.len() - 1].to_vec(),
            })
            .collect();
        assert_eq!(
            read, enumerated,
            "inherit paths of {original} through the links"
        );
    }
}

#[trace("TC-1022", "FR-081-AC-9", "FSpec-TC-195", "FSpec-FR-150-AC-12")]
#[test]
fn links_expand_to_independent_enumeration() {
    check_against_enumeration(&four_type_chain());
    check_against_enumeration(&diamond());
    check_against_enumeration(&hidden_redefinition());
}

/// TC-1022 step 4: the diamond stores one inherit fact per direct edge.
#[trace("TC-1022", "FR-081-AC-9", "FSpec-TC-195")]
#[test]
fn the_diamond_holds_two_inherit_facts_not_three() {
    let view = diamond().view();
    let facts = |owner: Option<&str>, name: &str| -> Vec<&'static str> {
        view.declarations()
            .iter()
            .find(|entry| {
                *entry.original() == key(name)
                    && match owner {
                        None => entry.owner_effective_type().is_none(),
                        Some(owner) => entry.owner_effective_type().as_ref().is_some_and(|id| {
                            entry_by_id(&view, id).preimage.original == key(owner)
                        }),
                    }
            })
            .expect("the declaration")
            .derivation(&crate::kernel::bounds(), &crate::kernel::storage())
            .expect("the roomy test limits stop nothing")
            .iter()
            .map(|fact| {
                if fact.rule == RULE_QUALIFY {
                    "qualify"
                } else {
                    "inherit"
                }
            })
            .collect()
    };
    assert_eq!(facts(None, "D"), ["qualify", "inherit", "inherit"]);
    assert_eq!(facts(Some("D"), "A/f"), ["inherit", "inherit"]);
    assert_eq!(facts(Some("A"), "A/f"), ["qualify"]);
}

/// The reader's own ceiling: an expansion past `max_facts` is refused.
#[trace("TC-1022", "FR-081-AC-9", "FSpec-TC-195")]
#[test]
fn an_expansion_past_the_readers_ceiling_is_refused() {
    let view = diamond().view();
    let links = view.links().expect("exact links");
    let d = view
        .declarations()
        .iter()
        .find(|entry| *entry.original() == key("D"))
        .expect("D");
    assert!(links
        .expand(
            &d.effective_id(&crate::kernel::bounds(), &crate::kernel::storage())
                .expect("the roomy test limits stop nothing"),
            5
        )
        .is_ok());
    assert_eq!(
        links.expand(
            &d.effective_id(&crate::kernel::bounds(), &crate::kernel::storage())
                .expect("the roomy test limits stop nothing"),
            4
        ),
        Err(ExpandError::Exceeds { max_facts: 4 })
    );
}

fn entries(view: &EffectiveView) -> Vec<ViewEntry> {
    view.declarations()
        .to_vec(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the roomy test limits stop nothing")
}

fn position(entries: &[ViewEntry], owner: Option<&str>, name: &str) -> usize {
    entries
        .iter()
        .position(|entry| {
            entry.preimage.original == key(name)
                && match owner {
                    None => entry.preimage.owner_effective_type.is_none(),
                    Some(owner) => entry
                        .preimage
                        .owner_effective_type
                        .as_ref()
                        .is_some_and(|id| {
                            entries
                                .iter()
                                .find(|candidate| candidate.effective_id == *id)
                                .is_some_and(|candidate| candidate.preimage.original == key(owner))
                        }),
                }
        })
        .unwrap_or_else(|| panic!("declaration {name}"))
}

fn type_entry(view: &EffectiveView, name: &str) -> ViewEntry {
    view.declarations()
        .iter()
        .find(|entry| entry.owner_effective_type().is_none() && *entry.original() == key(name))
        .unwrap_or_else(|| panic!("type {name} is present"))
        .to_entry(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the roomy test limits stop nothing")
}

fn member_entry(view: &EffectiveView, owner: &str, name: &str) -> ViewEntry {
    let entries = view
        .declarations()
        .to_vec(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the roomy test limits stop nothing");
    let at = position(&entries, Some(owner), name);
    entries[at].clone()
}

fn assert_unique_effective_ids(view: &EffectiveView) {
    let declarations = view
        .declarations()
        .to_vec(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the roomy test limits stop nothing");
    for (position, entry) in declarations.iter().enumerate() {
        for other in &declarations[position + 1..] {
            assert_ne!(
                entry.effective_id, other.effective_id,
                "distinct effective declarations have distinct structural identities"
            );
        }
    }
}

fn refusal_cause(entries: &[ViewEntry]) -> ModelRefusalCause {
    match Links::new(entries) {
        Ok(_) => panic!("the mutation is accepted"),
        Err(refusal) => refusal.cause,
    }
}

/// TC-1022 step 5 and TC-195 N10: every mutation of a link is refused by the
/// strict reader.
#[trace("TC-1022", "FR-081-AC-9", "FSpec-TC-195", "FSpec-FR-150-AC-12")]
#[test]
fn the_strict_reader_refuses_every_mis_wired_link() {
    let view = diamond().view();
    assert!(Links::new(view.declarations()).is_ok());
    let base = entries(&view);
    let id =
        |owner: Option<&str>, name: &str| base[position(&base, owner, name)].effective_id.clone();

    // A parent that names a member where a type is required.
    let mut mutated = base.clone();
    let at = position(&mutated, None, "B");
    mutated[at].preimage.derivation[1].parent = Some(id(Some("A"), "A/f"));
    assert!(matches!(
        refusal_cause(&mutated),
        ModelRefusalCause::MisWiredLink { .. }
    ));

    // A parent whose original differs from the fact's input key.
    let mut mutated = base.clone();
    let at = position(&mutated, None, "D");
    mutated[at].preimage.derivation[1].parent = Some(id(None, "C"));
    assert!(matches!(
        refusal_cause(&mutated),
        ModelRefusalCause::MisWiredLink { .. }
    ));

    // A parent whose owner is not the named supertype.
    let mut mutated = base.clone();
    let at = position(&mutated, Some("D"), "A/f");
    mutated[at].preimage.derivation[0].parent = Some(id(Some("C"), "A/f"));
    assert!(matches!(
        refusal_cause(&mutated),
        ModelRefusalCause::MisWiredLink { position: 0, .. }
    ));

    // A repeated parent on one declaration.
    let mut mutated = base.clone();
    let at = position(&mutated, Some("D"), "A/f");
    mutated[at].preimage.derivation[1].parent = mutated[at].preimage.derivation[0].parent.clone();
    assert!(matches!(
        refusal_cause(&mutated),
        ModelRefusalCause::DuplicateParent {
            earlier: 0,
            later: 1,
            ..
        }
    ));

    // A missing parent preimage.
    let mut mutated = base.clone();
    let missing = position(&mutated, Some("B"), "A/f");
    mutated.remove(missing);
    assert!(matches!(
        refusal_cause(&mutated),
        ModelRefusalCause::MisWiredLink { .. }
    ));

    // A link on a qualify fact, and an inherit fact with no link.
    let mut mutated = base.clone();
    let at = position(&mutated, None, "A");
    mutated[at].preimage.derivation[0].parent = Some(id(None, "A"));
    assert!(matches!(
        refusal_cause(&mutated),
        ModelRefusalCause::MisWiredLink { position: 0, .. }
    ));
    let mut mutated = base.clone();
    let at = position(&mutated, None, "B");
    mutated[at].preimage.derivation[1].parent = None;
    assert!(matches!(
        refusal_cause(&mutated),
        ModelRefusalCause::MisWiredLink { .. }
    ));
}

/// N10: facts out of order, and a repeated rule over equal inputs.
#[trace("TC-1022", "FR-081-AC-9", "FSpec-TC-195")]
#[test]
fn n10_unsorted_derivation_is_refused() {
    let view = diamond().view();
    let mut entry = view
        .declarations()
        .iter()
        .find(|entry| *entry.original() == key("B") && entry.owner_effective_type().is_none())
        .expect("B")
        .to_entry(&crate::kernel::bounds(), &crate::kernel::storage())
        .expect("the roomy test limits stop nothing");
    entry.preimage.derivation.swap(0, 1);
    let DerivationDefect { cause, .. } = entry
        .preimage
        .validate_derivation_detail()
        .expect_err("a moved fact breaks the ordinals");
    assert!(matches!(
        cause.as_ref(),
        ModelRefusalCause::UnsortedDerivation { .. }
    ));
}

#[trace("TC-1023", "FR-081-AC-10", "FSpec-FR-150-AC-13")]
#[test]
fn identity_uses_owner_and_original_while_facts_retain_ancestry() {
    let baseline_fixture = five_type_chain_with_phase_four_facts();
    let baseline = baseline_fixture.view();
    baseline.links().expect("baseline parent links are valid");
    assert_unique_effective_ids(&baseline);

    let mut source_key_changed = baseline_fixture.clone();
    source_key_changed.types[0].name = "T0-renamed";
    for declaration in &mut source_key_changed.types {
        for parent in &mut declaration.parents {
            if *parent == "T0" {
                *parent = "T0-renamed";
            }
        }
    }
    for field in &mut source_key_changed.fields {
        if field.owner == "T0" {
            field.owner = "T0-renamed";
        }
    }
    let source_key_view = source_key_changed.view();
    source_key_view
        .links()
        .expect("source-key change preserves valid parent links");
    assert_ne!(
        type_entry(&baseline, "T0").effective_id,
        type_entry(&source_key_view, "T0-renamed").effective_id,
        "a changed original type key changes its declaration identity"
    );
    assert_ne!(
        member_entry(&baseline, "T0", "T0/f").effective_id,
        member_entry(&source_key_view, "T0-renamed", "T0/f").effective_id,
        "a changed original member key changes its declaration identity"
    );
    assert_unique_effective_ids(&source_key_view);

    let mut parent_edge_changed = baseline_fixture.clone();
    parent_edge_changed.types[2].parents = vec!["T0"];
    let parent_edge_view = parent_edge_changed.view();
    parent_edge_view
        .links()
        .expect("changed parent edge has valid retained links");
    assert_eq!(
        type_entry(&baseline, "T2").effective_id,
        type_entry(&parent_edge_view, "T2").effective_id,
        "an unchanged type key keeps the structural identity"
    );
    let baseline_t2_field = member_entry(&baseline, "T2", "T0/f");
    let parent_edge_t2_field = member_entry(&parent_edge_view, "T2", "T0/f");
    assert_eq!(
        baseline_t2_field.effective_id, parent_edge_t2_field.effective_id,
        "the same owner and original member key keep the structural identity"
    );
    assert_ne!(
        type_entry(&baseline, "T2").preimage.derivation,
        type_entry(&parent_edge_view, "T2").preimage.derivation,
        "the changed edge is retained in the type derivation facts"
    );
    assert_ne!(
        baseline_t2_field.preimage.derivation, parent_edge_t2_field.preimage.derivation,
        "the changed edge is retained in inherited member facts"
    );
    assert_ne!(baseline.declarations(), parent_edge_view.declarations());
    assert_unique_effective_ids(&parent_edge_view);

    let mut phase_four_changed = baseline_fixture;
    phase_four_changed
        .fields
        .iter_mut()
        .find(|field| field.name == "T1/s")
        .expect("T1/s is present")
        .subsets = vec!["T0/f"];
    let phase_four_view = phase_four_changed.view();
    phase_four_view
        .links()
        .expect("changed phase-four fact preserves valid parent links");
    let baseline_subset = member_entry(&baseline, "T1", "T1/s");
    let changed_subset = member_entry(&phase_four_view, "T1", "T1/s");
    assert_eq!(
        baseline_subset.effective_id, changed_subset.effective_id,
        "the same owner and original member key keep the structural identity"
    );
    assert_ne!(
        baseline_subset.preimage.derivation, changed_subset.preimage.derivation,
        "the changed subset target is retained in phase-four derivation facts"
    );
    assert_ne!(baseline.declarations(), phase_four_view.declarations());
    assert_unique_effective_ids(&phase_four_view);
}

/// FR-150-AC-13: changing one phase-4 fact changes the facts of the
/// declaration that holds it and of no other declaration, and the changed
/// view keeps no two distinct effective declarations on one identity.
#[trace("TC-1023", "FSpec-TC-195", "FSpec-FR-150-AC-13")]
#[test]
fn one_changed_phase_four_fact_changes_only_the_declaration_that_holds_it() {
    let baseline_fixture = five_type_chain_with_phase_four_facts();
    let baseline = baseline_fixture.view();
    let mut changed_fixture = baseline_fixture;
    changed_fixture
        .fields
        .iter_mut()
        .find(|field| field.name == "T1/s")
        .expect("T1/s is present")
        .subsets = vec!["T0/f"];
    let changed = changed_fixture.view();
    assert_unique_effective_ids(&changed);
    assert_eq!(baseline.declarations().len(), changed.declarations().len());
    let differing: Vec<ViewEntry> = changed
        .declarations()
        .iter()
        .filter(|entry| {
            baseline.declarations().iter().find(|before| {
                before
                    .effective_id(&crate::kernel::bounds(), &crate::kernel::storage())
                    .expect("the roomy test limits stop nothing")
                    == entry
                        .effective_id(&crate::kernel::bounds(), &crate::kernel::storage())
                        .expect("the roomy test limits stop nothing")
            }) != Some(*entry)
        })
        .map(|entry| {
            entry
                .to_entry(&crate::kernel::bounds(), &crate::kernel::storage())
                .expect("the roomy test limits stop nothing")
        })
        .collect();
    assert!(!differing.is_empty(), "the changed fact changes its holder");
    // Every declaration that differs holds the changed phase-4 fact: the
    // member `T1/s` itself and its inherited copies, never a type, never
    // another member.
    for entry in &differing {
        assert_eq!(
            entry.preimage.original,
            key("T1/s"),
            "only a holder of the changed fact differs"
        );
    }
    assert!(
        differing
            .iter()
            .any(|entry| entry.effective_id == member_entry(&changed, "T1", "T1/s").effective_id),
        "the declaring member itself differs"
    );
}

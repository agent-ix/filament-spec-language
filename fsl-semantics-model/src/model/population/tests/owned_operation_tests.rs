// SPDX-License-Identifier: AGPL-3.0-or-later

use core::fmt::{self, Write};

use super::*;

fn binding() -> PopulationBinding {
    let (bounds, storage) = fsl_semantics_value::test_context::context();
    let package = domain_package();
    let NormalizeOutcome::Completed(view) = normalize(
        &package,
        ModelNormalizationLimits::UNLIMITED,
        &bounds,
        &storage,
    ) else {
        panic!("fixture normalizes");
    };
    let AdmissionOutcome::Admitted(binding) = admit_binding(
        &view,
        &document(),
        &DeclarationKey::fixture("model.pop"),
        GeneralizationClosure::Closed,
        None,
        &mut AdmissionSteps::new(PopulationAdmissionLimits::UNLIMITED),
        &bounds,
        &storage,
    ) else {
        panic!("fixture binding admits");
    };
    binding
}

#[derive(Debug)]
#[allow(
    dead_code,
    reason = "independent oracle for the unchanged derived binding formatter"
)]
struct Prior<'a> {
    population_key: &'a DeclarationKey,
    universe: &'a UniverseId,
    members: &'a BTreeMap<ReferenceKey, DeclarationKey>,
    declared_member_types: &'a BTreeSet<DeclarationKey>,
    declared_maximum: &'a Option<u64>,
    index: &'a Arc<ModelIndex>,
    ancestor_steps: u64,
    type_catalog: &'a Arc<TypeCatalog>,
    pre_anchor: Option<Box<Prior<'a>>>,
    population_id: &'a PopulationId,
}

fn prior(binding: &PopulationBinding) -> Prior<'_> {
    Prior {
        population_key: &binding.population_key,
        universe: &binding.universe,
        members: &binding.members,
        declared_member_types: &binding.declared_member_types,
        declared_maximum: &binding.declared_maximum,
        index: &binding.index,
        ancestor_steps: binding.ancestor_steps,
        type_catalog: &binding.type_catalog,
        pre_anchor: binding
            .pre_anchor
            .as_deref()
            .map(|pre| Box::new(prior(pre))),
        population_id: &binding.population_id,
    }
}

#[test]
#[trace("FR-356-AC-14")]
fn binding_owned_operations_preserve_the_one_anchor_contract_and_formatting() {
    let plain = binding();
    let anchored = binding().with_pre_anchor(binding());
    assert!(plain.pre_anchor().is_none());
    assert!(anchored
        .pre_anchor()
        .expect("invocation pre")
        .pre_anchor()
        .is_none());
    for original in [plain, anchored] {
        let copy = original.clone();
        assert_eq!(original, copy);
        assert!(Arc::ptr_eq(&original.index, &copy.index));
        let expected = prior(&original);
        for (actual, expected) in [
            (format!("{original:?}"), format!("{expected:?}")),
            (format!("{original:#?}"), format!("{expected:#?}")),
            (format!("{original:x?}"), format!("{expected:x?}")),
            (format!("{original:X?}"), format!("{expected:X?}")),
            (format!("{original:#x?}"), format!("{expected:#x?}")),
            (format!("{original:#X?}"), format!("{expected:#X?}")),
        ] {
            assert_eq!(actual, expected.replace("Prior {", "PopulationBinding {"));
        }
        let mut different = copy;
        different.ancestor_steps = different.ancestor_steps.wrapping_add(1);
        assert_ne!(original, different);
    }
}

fn index(depth: usize, leaf: &str) -> Arc<ModelIndex> {
    let mut index = ModelIndex::build(DomainPackage::new(
        DomainPackageRef {
            identity: leaf.to_owned(),
        },
        vec![],
    ));
    for _ in 0..depth {
        index = ModelIndex::build(DomainPackage::new(
            DomainPackageRef::fixture("bundle.qsl204"),
            vec![],
        ))
        .with_reference_models(vec![Arc::new(index)]);
    }
    Arc::new(index)
}

struct Count(usize);

impl Write for Count {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0 += text.matches("ModelIndex").count();
        Ok(())
    }
}

#[test]
#[trace("FR-356-AC-14")]
fn binding_operations_delegate_through_deep_models_without_chaining_pre_anchors() {
    let mut left = binding().with_pre_anchor(binding());
    let mut right = binding().with_pre_anchor(binding());
    crate::small_stack::on_small_stack(move || {
        const DEPTH: usize = 100_000;
        left.index = index(DEPTH, "bundle.qsl204");
        right.index = index(DEPTH, "bundle.qsl204");
        assert!(!Arc::ptr_eq(&left.index, &right.index));
        assert!(
            left == right,
            "independent deep models retain equal payloads"
        );
        let clone = left.clone();
        assert!(Arc::ptr_eq(&clone.index, &left.index));
        assert!(
            clone == right,
            "the shallow owner clone retains deep equality"
        );
        let mut count = Count(0);
        write!(count, "{left:?}").expect("counting sink");
        assert_eq!(count.0, DEPTH + 2); // The root chain and the one pre binding's model.
        right.index = index(DEPTH, "bundle.other");
        assert!(
            left != right,
            "the different deepest model identity remains unequal"
        );
        let survivor = left.index.clone();
        drop(left);
        drop(clone);
        assert_eq!(Arc::strong_count(&survivor), 1);
    });
}

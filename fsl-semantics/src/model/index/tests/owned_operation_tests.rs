// SPDX-License-Identifier: AGPL-3.0-or-later

use core::fmt::{self, Write};

use super::*;

#[derive(Debug)]
#[allow(
    dead_code,
    reason = "independent oracle for the previous derived Debug shape"
)]
struct Derived<'a> {
    package: &'a Arc<DomainPackage>,
    records: &'a RecordIndex,
    type_fact_counts: &'a BTreeMap<DeclarationKey, u64>,
    reference_models: Vec<Derived<'a>>,
    source_spellings: &'a Arc<crate::model::spelling::SourceSpellings>,
}

fn derived(index: &ModelIndex) -> Derived<'_> {
    Derived {
        package: &index.package,
        records: &index.records,
        type_fact_counts: &index.type_fact_counts,
        reference_models: index
            .reference_models
            .iter()
            .map(|child| derived(child))
            .collect(),
        source_spellings: &index.source_spellings,
    }
}

fn prior_eq(left: &ModelIndex, right: &ModelIndex) -> bool {
    left.package == right.package
        && left.records == right.records
        && left.type_fact_counts == right.type_fact_counts
        && left.reference_models.len() == right.reference_models.len()
        && left
            .reference_models
            .iter()
            .zip(&right.reference_models)
            .all(|(left, right)| Arc::ptr_eq(left, right) || prior_eq(left, right))
}

#[test]
#[trace("FR-356-AC-14")]
fn model_reference_pairs_and_all_debug_modes_preserve_the_prior_contract() {
    let shared = Arc::new(chain(2, &[("Shared", &[])]));
    for depth in 0..8 {
        let mut left = chain(depth, &[("Deep", &[])]);
        left.reference_models.push(shared.clone());
        let mut right = chain(depth, &[("Deep", &[])]);
        right.reference_models.push(shared.clone());
        assert!(prior_eq(&left, &right));
        assert_eq!(left, right);
        let oracle = derived(&left);
        for (actual, expected) in [
            (format!("{left:?}"), format!("{oracle:?}")),
            (format!("{left:#?}"), format!("{oracle:#?}")),
            (format!("{left:x?}"), format!("{oracle:x?}")),
            (format!("{left:X?}"), format!("{oracle:X?}")),
            (format!("{left:#x?}"), format!("{oracle:#x?}")),
            (format!("{left:#X?}"), format!("{oracle:#X?}")),
        ] {
            assert_eq!(actual, expected.replace("Derived {", "ModelIndex {"));
        }
        right.type_fact_counts.insert(key("Different"), 1);
        assert_eq!(left == right, prior_eq(&left, &right));
        assert_ne!(left, right);
        right.type_fact_counts.clear();
        right.reference_models.pop();
        assert_eq!(left == right, prior_eq(&left, &right));
        assert_ne!(left, right);
    }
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
fn model_reference_owned_operations_reach_the_actual_deep_leaf_on_a_small_stack() {
    crate::small_stack::on_small_stack(|| {
        const DEPTH: usize = 100_000;
        let left = chain(DEPTH, &[("Deep", &[])]);
        let equal = chain(DEPTH, &[("Deep", &[])]);
        let different = chain(DEPTH, &[("Other", &[])]);
        assert_eq!(left, equal);
        assert_ne!(left, different);
        let mut count = Count(0);
        write!(count, "{left:?}").expect("counting sink");
        assert_eq!(count.0, DEPTH + 1);
        let survivor = Arc::new(left);
        let parent = ModelIndex::build(package(&[])).with_reference_models(vec![survivor.clone()]);
        drop(parent);
        assert_eq!(Arc::strong_count(&survivor), 1);
        assert_eq!(survivor.as_ref(), &equal);
    });
}

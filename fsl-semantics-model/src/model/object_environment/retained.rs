// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow the original origin storage through the caller's admission policy.

use std::mem::size_of;
use std::sync::Arc;

use filament_exact::{EffectiveId, NodeKey};
use filament_semantic_value::admission::PathStep;
use filament_semantic_value::declaration::FieldRef;
use ix_trace_rs::implements;

use super::{OriginPrefix, ReferenceOriginBuilder, ReferenceOriginLocus, ReferenceOrigins};

mod proof;
pub use proof::ReferenceOriginComparison;

/// Caller-owned admission for the immutable storage a reference-origin view
/// retains. This interface supplies no budget, normalization or provenance.
/// Every callback refusal propagates unchanged, before further inspection.
pub trait ReferenceOriginStorageSink {
    /// The caller's original admission or storage refusal.
    type Error;

    /// Admit this view's backing reference. Return false only when the caller
    /// already retains and has funded this same Arc allocation. A fresh true
    /// result pins the original allocation before its children are inspected.
    fn enter_backing(&mut self, backing: &Arc<ReferenceOriginBuilder>)
        -> Result<bool, Self::Error>;

    /// Admit this view's original locus reference, with the same once-payload,
    /// each-reference rule as the backing. Equality of content is insufficient.
    fn enter_locus(&mut self, locus: &Arc<ReferenceOriginLocus>) -> Result<bool, Self::Error>;

    /// Admit actual owned entries before walking them. A sequence supplies its
    /// native element size; a tree entry supplies the fixed logical overhead
    /// 256 from this traversal's documented entry-kind policy. The caller also
    /// funds the bounded walk of these entries before this method returns.
    fn entries(&mut self, len: usize, entry_bytes: usize) -> Result<(), Self::Error>;

    /// Admit the exact length of an original owned UTF-8 buffer.
    fn text(&mut self, value: &str) -> Result<(), Self::Error>;

    /// Optional physical-cache companion for an actual FSL-owned String.
    /// The logical retention owner keeps its original byte-length policy.
    #[allow(clippy::ptr_arg)] // The physical companion needs this actual String capacity.
    #[implements("FR-226-AC-13", "FR-277-AC-1")]
    fn owned_text(&mut self, value: &String) -> Result<(), Self::Error> {
        self.text(value)
    }

    /// The SAME actual Vec's initialized length, capacity and element size.
    /// Logical owners immediately retain only initialized entries as before.
    #[implements("FR-226-AC-13", "FR-277-AC-1")]
    fn sequence(
        &mut self,
        len: usize,
        _capacity: usize,
        entry_bytes: usize,
    ) -> Result<(), Self::Error> {
        self.entries(len, entry_bytes)
    }

    /// The SAME actual tree's entry layout, without exposing private contents
    /// or replacing the logical traversal's documented entry-kind policy.
    #[implements("FR-226-AC-13", "FR-277-AC-1")]
    fn tree_entries(
        &mut self,
        len: usize,
        logical_entry_bytes: usize,
        _entry_layout: std::alloc::Layout,
    ) -> Result<(), Self::Error> {
        self.entries(len, logical_entry_bytes)
    }

    /// Retain the original native key through the caller's shared native ledger.
    fn node(&mut self, key: &NodeKey) -> Result<(), Self::Error>;

    /// Retain an original effective declaration identity, without materializing
    /// an owner prefix or replacing its native strings with rendered text.
    fn effective(&mut self, identity: &EffectiveId) -> Result<(), Self::Error>;

    /// Admit one inspection event before it runs, including cancellation.
    fn visit(&mut self) -> Result<(), Self::Error>;
}

#[implements("FR-226-AC-13", "FR-277-AC-1")]
pub(super) fn tree_entries<K, V, S: ReferenceOriginStorageSink>(
    tree: &std::collections::BTreeMap<K, V>,
    sink: &mut S,
) -> Result<(), S::Error> {
    sink.tree_entries(tree.len(), 256, std::alloc::Layout::new::<(K, V)>())
}

impl ReferenceOrigins {
    /// Visit all original storage retained by this selected view. A selection
    /// still retains its entire immutable backing, including unrelated paths;
    /// this does not reconstruct paths or claim that those paths were selected.
    ///
    /// Logical entries use lengths only: the flat prefix sequence uses its
    /// native element size, each outer/inner tree entry costs a fixed 256 bytes,
    /// and every separately owned field/locus string is visited separately.
    /// Population keys and locus identities remain native borrowed objects.
    ///
    /// # Errors
    /// The first original sink refusal; nothing after that refusal is visited.
    #[implements("FR-226-AC-13")]
    pub fn visit_retained_storage<S: ReferenceOriginStorageSink>(
        &self,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        sink.visit()?;
        if let Some(backing) = &self.backing {
            if sink.enter_backing(backing)? {
                backing.visit_retained_storage(sink)?;
            }
        }
        // A missing child selection may still retain its original locus even
        // when it has no backing. is_empty() is not a storage inspection test.
        if let Some(locus) = &self.locus {
            if sink.enter_locus(locus)? {
                visit_locus(locus, sink)?;
            }
        }
        Ok(())
    }
}

impl ReferenceOriginBuilder {
    #[implements("FR-226-AC-13")]
    fn visit_retained_storage<S: ReferenceOriginStorageSink>(
        &self,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        sink.sequence(
            self.prefixes.len(),
            self.prefixes.capacity(),
            size_of::<OriginPrefix>(),
        )?;
        for prefix in &self.prefixes {
            sink.visit()?;
            match &prefix.step {
                PathStep::Field(name) => sink.owned_text(name)?,
                PathStep::OptionValue | PathStep::Index(_) => {}
            }
        }

        tree_entries(&self.fields, sink)?;
        for fields in self.fields.values() {
            sink.visit()?;
            tree_entries(fields, sink)?;
            for name in fields.keys() {
                sink.visit()?;
                // The index owns a second String, distinct from prefix.step.
                sink.owned_text(name)?;
            }
        }
        tree_entries(&self.options, sink)?;
        tree_entries(&self.indices, sink)?;
        for indices in self.indices.values() {
            sink.visit()?;
            tree_entries(indices, sink)?;
        }
        tree_entries(&self.references, sink)?;
        for population in self.references.values() {
            sink.visit()?;
            sink.node(population)?;
        }
        tree_entries(&self.unavailable, sink)?;
        Ok(())
    }
}

#[implements("FR-226-AC-13")]
fn visit_locus<S: ReferenceOriginStorageSink>(
    locus: &ReferenceOriginLocus,
    sink: &mut S,
) -> Result<(), S::Error> {
    sink.visit()?;
    match locus {
        ReferenceOriginLocus::Receiver | ReferenceOriginLocus::Result => {}
        ReferenceOriginLocus::Parameter(name) => sink.owned_text(name)?,
        ReferenceOriginLocus::ObjectField {
            population,
            owner,
            field,
        } => {
            sink.node(population)?;
            sink.owned_text(owner)?;
            visit_field(field, sink)?;
        }
        ReferenceOriginLocus::ContextField { owner, field } => {
            sink.node(owner.universe().root_type())?;
            sink.effective(owner.object_type())?;
            sink.text(owner.object().as_str())?;
            visit_field(field, sink)?;
        }
    }
    Ok(())
}

#[implements("FR-226-AC-13")]
#[implements("FR-226-AC-9", "FR-226-AC-13")]
pub(super) fn visit_field<S: ReferenceOriginStorageSink>(
    field: &FieldRef,
    sink: &mut S,
) -> Result<(), S::Error> {
    sink.visit()?;
    sink.effective(&field.owner)?;
    sink.owned_text(&field.name)
}

#[cfg(test)]
mod capacity_tests {
    use super::super::{ReferenceOccurrence, ReferenceOriginLocus};
    use super::*;
    use ix_trace_rs::trace;

    #[derive(Default)]
    struct Logical {
        events: Vec<(&'static str, usize, usize)>,
        backings: Vec<Arc<ReferenceOriginBuilder>>,
        loci: Vec<Arc<ReferenceOriginLocus>>,
    }
    impl ReferenceOriginStorageSink for Logical {
        type Error = core::convert::Infallible;
        fn enter_backing(
            &mut self,
            value: &Arc<ReferenceOriginBuilder>,
        ) -> Result<bool, Self::Error> {
            self.backings.push(Arc::clone(value));
            self.events.push(("backing", 1, 0));
            Ok(true)
        }
        fn enter_locus(&mut self, value: &Arc<ReferenceOriginLocus>) -> Result<bool, Self::Error> {
            self.loci.push(Arc::clone(value));
            self.events.push(("locus", 1, 0));
            Ok(true)
        }
        fn entries(&mut self, len: usize, bytes: usize) -> Result<(), Self::Error> {
            self.events.push(("entries", len, bytes));
            Ok(())
        }
        fn text(&mut self, value: &str) -> Result<(), Self::Error> {
            self.events.push(("text", value.len(), 0));
            Ok(())
        }
        fn node(&mut self, _: &NodeKey) -> Result<(), Self::Error> {
            self.events.push(("node", 1, 0));
            Ok(())
        }
        fn effective(&mut self, _: &EffectiveId) -> Result<(), Self::Error> {
            self.events.push(("effective", 1, 0));
            Ok(())
        }
        fn visit(&mut self) -> Result<(), Self::Error> {
            self.events.push(("visit", 1, 0));
            Ok(())
        }
    }
    #[derive(Default)]
    struct Physical {
        logical: Logical,
        strings: Vec<(usize, usize)>,
        sequences: Vec<(usize, usize, usize)>,
        layouts: Vec<(usize, std::alloc::Layout)>,
    }
    impl ReferenceOriginStorageSink for Physical {
        type Error = core::convert::Infallible;
        fn enter_backing(
            &mut self,
            value: &Arc<ReferenceOriginBuilder>,
        ) -> Result<bool, Self::Error> {
            self.logical.enter_backing(value)
        }
        fn enter_locus(&mut self, value: &Arc<ReferenceOriginLocus>) -> Result<bool, Self::Error> {
            self.logical.enter_locus(value)
        }
        fn entries(&mut self, len: usize, bytes: usize) -> Result<(), Self::Error> {
            self.logical.entries(len, bytes)
        }
        fn text(&mut self, value: &str) -> Result<(), Self::Error> {
            self.logical.text(value)
        }
        fn node(&mut self, value: &NodeKey) -> Result<(), Self::Error> {
            self.logical.node(value)
        }
        fn effective(&mut self, value: &EffectiveId) -> Result<(), Self::Error> {
            self.logical.effective(value)
        }
        fn visit(&mut self) -> Result<(), Self::Error> {
            self.logical.visit()
        }
        fn owned_text(&mut self, value: &String) -> Result<(), Self::Error> {
            self.strings.push((value.len(), value.capacity()));
            self.text(value)
        }
        fn sequence(
            &mut self,
            len: usize,
            capacity: usize,
            bytes: usize,
        ) -> Result<(), Self::Error> {
            self.sequences.push((len, capacity, bytes));
            self.entries(len, bytes)
        }
        fn tree_entries(
            &mut self,
            len: usize,
            logical: usize,
            layout: std::alloc::Layout,
        ) -> Result<(), Self::Error> {
            self.layouts.push((len, layout));
            self.entries(len, logical)
        }
    }

    #[trace("FR-226-AC-13", "FR-277-AC-1")]
    #[test]
    fn original_origin_storage_exposes_actual_capacity_without_changing_logical_walk() {
        let population = NodeKey::new(
            "original/model",
            vec![filament_exact::PathSegment::Text("P".into())],
            0,
        )
        .expect("actual native population key");
        let mut field = String::with_capacity(4096);
        field.push_str("target");
        let mut parameter = String::with_capacity(8192);
        parameter.push_str("input");
        let mut original = ReferenceOrigins::from_parts(
            vec![ReferenceOccurrence {
                path: vec![PathStep::Field(field)],
                population,
            }],
            Vec::new(),
        )
        .with_locus(ReferenceOriginLocus::Parameter(parameter));
        // Original owner's private test data creates genuine spare capacity;
        // no new production mutator or capacity claim is introduced.
        Arc::get_mut(original.backing.as_mut().expect("actual backing"))
            .expect("fixture is initially unique")
            .prefixes
            .reserve_exact(64);
        let mut logical = Logical::default();
        original
            .visit_retained_storage(&mut logical)
            .expect("original default logical callbacks");
        let mut physical = Physical::default();
        original
            .visit_retained_storage(&mut physical)
            .expect("same original borrowed traversal");
        assert_eq!(
            logical.events, physical.logical.events,
            "same original order, initialized lengths, fixed tree policy and native child visits"
        );
        assert!(physical
            .strings
            .iter()
            .any(|&(len, capacity)| len == 6 && capacity >= 4096));
        assert!(physical
            .strings
            .iter()
            .any(|&(len, capacity)| len == 5 && capacity >= 8192));
        assert!(physical
            .sequences
            .iter()
            .any(|&(len, capacity, bytes)| len == 1
                && capacity >= 65
                && bytes == size_of::<OriginPrefix>()));
        assert!(physical
            .layouts
            .iter()
            .all(|&(_, layout)| layout.align().is_power_of_two() && layout.size() > 0));
        assert!(physical.layouts.iter().any(|&(len, _)| len == 1));
    }
}

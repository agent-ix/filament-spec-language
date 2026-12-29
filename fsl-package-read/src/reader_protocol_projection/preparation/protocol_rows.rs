// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original protocol-row grouping and visit pairing under either caller.

use ix_trace_rs::implements;

use super::super::{
    fault, first_refusal, walk_using, BuildError, Location, MissingLocation, Origin,
    PackageRefusal, ReaderProtocolProjection, UnsupportedReason, UnsupportedView, ViewLocus,
    WireIndex, ROWS_POINTER,
};
use super::caller::ReaderProvision;
use super::list_room::list_room;
use super::map_funding::MapFunding;
use super::node_map::NodeMap;
use super::LocationAdmission;
use filament_contract_model::{
    CheckedNodeId, CheckedPackageV2, CheckedProtocolLocation, CheckedProtocolLocationOrigin,
    CheckedProtocolSemanticLocation,
};

type ApplicationRows<'a> = Vec<(usize, &'a CheckedProtocolSemanticLocation)>;

pub(in crate::reader_protocol_projection) struct OriginRows<'a> {
    rows: Vec<(&'a str, NodeMap<ApplicationRows<'a>>)>,
    plain_caches: std::collections::BTreeMap<&'a str, LocationPathCache<'a>>,
    #[cfg(test)]
    legacy: bool,
}

/// The previous row's admitted parent chain is the last-path stack. A wire
/// prefix is reused only after each of its ordinals passes original admission.
/// Paths popped from the stack can enter the bounded nonadjacent index.
struct LocationPathCache<'a> {
    name: &'a str,
    #[cfg(test)]
    legacy: bool,
    last: Option<(&'a CheckedProtocolLocation, Location)>,
    links: ParentOrdinalIndex,
    /// Link payloads already admitted for shared ordinals with no
    /// corresponding allocation. This funds only the index's metadata.
    index_credit: usize,
}

struct CachedLocation {
    parent: Option<usize>,
    ordinal: usize,
    location: Location,
}

struct ParentOrdinalIndex {
    inline: [Option<CachedLocation>; PATH_INDEX_INITIAL_BUCKETS],
    slots: Vec<Option<CachedLocation>>,
    len: usize,
}

const PATH_INDEX_MAX_ENTRIES: usize = 4_096;
const PATH_INDEX_INITIAL_BUCKETS: usize = 4;
const PATH_INDEX_MAX_BUCKETS: usize = PATH_INDEX_MAX_ENTRIES * 2;

#[cfg(test)]
thread_local! {
    static CREATED_LINKS: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

fn new_child(parent: &Location, ordinal: usize) -> Location {
    #[cfg(test)]
    CREATED_LINKS.update(|links| links + 1);
    parent.child(ordinal)
}

impl<'a> LocationPathCache<'a> {
    fn new(name: &'a str) -> Self {
        Self {
            name,
            #[cfg(test)]
            legacy: false,
            last: None,
            links: ParentOrdinalIndex {
                inline: std::array::from_fn(|_| None),
                slots: Vec::new(),
                len: 0,
            },
            index_credit: 0,
        }
    }

    #[cfg(test)]
    fn legacy(name: &'a str) -> Self {
        let mut cache = Self::new(name);
        cache.legacy = true;
        cache
    }

    fn reuse_link(&mut self) {
        self.index_credit = self
            .index_credit
            .saturating_add(LocationAdmission::CHILD_LINK_BYTES);
    }

    fn pop_to(
        &mut self,
        mut last: Location,
        depth: usize,
        admission: &Admission<'_>,
    ) -> Result<Location, BuildError> {
        let credit = admission.0.is_some().then_some(self.index_credit);
        while last.depth() > depth {
            if last.depth() % 64 == 0 {
                admission.work(0)?;
            }
            let parent = last.parent().expect("each link has its original parent");
            self.links.remember(
                parent.chain_address(),
                last.last_index().expect("a nonroot link has an index"),
                last,
                credit,
                admission,
            )?;
            last = parent;
        }
        Ok(last)
    }
}

impl ParentOrdinalIndex {
    fn slots(&self) -> &[Option<CachedLocation>] {
        if self.slots.is_empty() {
            &self.inline
        } else {
            &self.slots
        }
    }

    fn slots_mut(&mut self) -> &mut [Option<CachedLocation>] {
        if self.slots.is_empty() {
            &mut self.inline
        } else {
            &mut self.slots
        }
    }

    fn hash(parent: Option<usize>, ordinal: usize) -> u64 {
        let mut value = parent.map_or(0x9e37_79b9_7f4a_7c15_u64, |address| address as u64);
        value ^= (ordinal as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value ^= value >> 30;
        value = value.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value ^= value >> 27;
        value = value.wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^ (value >> 31)
    }

    fn probe(&self, parent: Option<usize>, ordinal: usize) -> (usize, bool) {
        let slots = self.slots();
        let mask = slots.len() - 1;
        let mut slot = Self::hash(parent, ordinal) as usize & mask;
        loop {
            match &slots[slot] {
                None => return (slot, false),
                Some(entry) if entry.parent == parent && entry.ordinal == ordinal => {
                    return (slot, true);
                }
                Some(_) => slot = (slot + 1) & mask,
            }
        }
    }

    fn get(&self, parent: Option<usize>, ordinal: usize) -> Option<&Location> {
        let (slot, _) = self.probe(parent, ordinal);
        self.slots()[slot].as_ref().map(|entry| &entry.location)
    }

    fn grow(
        &mut self,
        credit: Option<usize>,
        admission: &Admission<'_>,
    ) -> Result<bool, BuildError> {
        let next = (self.slots().len() * 2).min(PATH_INDEX_MAX_BUCKETS);
        // The new allocation overlaps the old heap allocation during rehash.
        let bytes = (self.slots.capacity() + next) * std::mem::size_of::<Option<CachedLocation>>();
        if credit.is_some_and(|admitted| bytes > admitted) {
            return Ok(false);
        }
        admission.work(0)?;
        let mut slots = Vec::new();
        if slots.try_reserve_exact(next).is_err() {
            return Ok(false);
        }
        slots.resize_with(next, || None);
        let previous = std::mem::replace(&mut self.slots, slots);
        let inline = std::mem::replace(&mut self.inline, std::array::from_fn(|_| None));
        for entry in inline.into_iter().chain(previous).flatten() {
            admission.work(0)?;
            let (slot, found) = self.probe(entry.parent, entry.ordinal);
            debug_assert!(!found, "rehash retains unique parent/ordinal keys");
            self.slots[slot] = Some(entry);
        }
        Ok(true)
    }

    fn remember(
        &mut self,
        parent: Option<usize>,
        ordinal: usize,
        location: Location,
        credit: Option<usize>,
        admission: &Admission<'_>,
    ) -> Result<(), BuildError> {
        if self.len >= PATH_INDEX_MAX_ENTRIES || self.probe(parent, ordinal).1 {
            return Ok(());
        }
        if self.len + 1 > self.slots().len() / 2 && !self.grow(credit, admission)? {
            return Ok(());
        }
        let (slot, found) = self.probe(parent, ordinal);
        debug_assert!(!found, "the key was absent before insertion");
        self.slots_mut()[slot] = Some(CachedLocation {
            parent,
            ordinal,
            location,
        });
        self.len += 1;
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn protocol_location(name: &str, path: &[usize]) -> CheckedProtocolLocation {
        CheckedProtocolLocation {
            origin: CheckedProtocolLocationOrigin::TypeDeclaration { name: name.into() },
            path: path
                .iter()
                .map(|ordinal| {
                    filament_contract_model::CheckedKeyOrdinal::Safe(
                        u64::try_from(*ordinal).expect("test ordinals fit the wire integer"),
                    )
                })
                .collect(),
        }
    }

    fn admitted_location<'a>(
        cache: &mut LocationPathCache<'a>,
        row: &'a CheckedProtocolLocation,
    ) -> Location {
        match Admission(None).location(row, cache) {
            Ok(location) => location,
            Err(_) => panic!("valid test protocol location admits"),
        }
    }

    #[trace("FR-226-AC-13")]
    #[trace("FR-383-AC-35")]
    #[test]
    fn nonadjacent_protocol_paths_reuse_their_exact_parent_chain() {
        let first_row = protocol_location("Claim", &[1, 2, 3]);
        let sibling_row = protocol_location("Claim", &[1, 2, 4]);
        let mut cache = LocationPathCache::new("Claim");
        let first = admitted_location(&mut cache, &first_row);
        let sibling = admitted_location(&mut cache, &sibling_row);
        let repeated = admitted_location(&mut cache, &first_row);

        assert_eq!(first.path(), [1, 2, 3]);
        assert_eq!(sibling.path(), [1, 2, 4]);
        assert!(first.shares_chain_with(&repeated));
        assert!(!first.shares_chain_with(&sibling));
        assert_eq!(cache.links.len, 2);
    }

    #[trace("FR-226-AC-13")]
    #[trace("FR-383-AC-35")]
    #[test]
    fn shared_prefix_preserves_exact_storage_denial_and_cancellation() {
        use super::super::caller::PreparationCaller;
        use filament_exact::{Cancel, CancelCause, StorageBudget, StorageClass};

        const NAME: &str = "Claim";
        let first = protocol_location(NAME, &[1, 2, 3, 4]);
        let second = protocol_location(NAME, &[1, 2, 3, 5]);
        let third = protocol_location(NAME, &[1, 2, 3, 4]);
        // Each row admits its root text, one 256-byte link, an 8-byte output
        // reference, another 8-byte reference when the parent is not the root,
        // and the owner text for each child. Hits must follow this sequence.
        let row_bytes = (NAME.len() + 4 * (256 + 8 + NAME.len()) + 3 * 8) as u64;
        let exercise = |legacy, capacity, cancel_after_first| {
            let cancel = Cancel::new();
            let (bounds, _) =
                fsl_package_base::V2ReadLimits::bounded(1 << 30).execution_resources(&cancel);
            let storage = StorageBudget::new(StorageClass::Workspace, capacity);
            let caller = PreparationCaller::borrowing(&bounds, &storage);
            let admission = Admission(Some(&caller));
            let mut cache = if legacy {
                LocationPathCache::legacy(NAME)
            } else {
                LocationPathCache::new(NAME)
            };
            let mut accepted = 0;
            for row in [&first, &second, &third] {
                if admission.location(row, &mut cache).is_err() {
                    let stop = caller
                        .take_failure()
                        .expect("the first original denial is retained");
                    return (accepted, Some(format!("{stop:?}")));
                }
                accepted += 1;
                if cancel_after_first && accepted == 1 {
                    cancel.cancel(CancelCause::Requested);
                }
            }
            (accepted, None)
        };
        assert_eq!(exercise(false, 3 * row_bytes, false), (3, None));
        for (capacity, cancel, accepted) in [
            (row_bytes - 1, false, 0),
            (2 * row_bytes - 1, false, 1),
            (3 * row_bytes - 1, false, 2),
            (3 * row_bytes, true, 1),
        ] {
            let cached = exercise(false, capacity, cancel);
            assert_eq!(cached.0, accepted);
            assert!(cached.1.is_some());
            assert_eq!(cached, exercise(true, capacity, cancel));
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn paid_index_growth_funds_both_bucket_arrays_during_rehash() {
        let root = Location::root(Origin::Expression);
        let mut cache = LocationPathCache::new("Claim");
        let amount = std::mem::size_of::<Option<CachedLocation>>();
        let mut remember = |ordinal, credit| {
            cache
                .links
                .remember(
                    None,
                    ordinal,
                    root.child(ordinal),
                    Some(credit),
                    &Admission(None),
                )
                .unwrap_or_else(|_| panic!("a test without provision does not stop"));
            cache.links.slots().len()
        };
        assert_eq!(remember(0, 0), 4);
        assert_eq!(remember(1, 0), 4);
        assert_eq!(remember(2, 8 * amount - 1), 4);
        assert_eq!(remember(2, 8 * amount), 8);
        assert_eq!(remember(3, 8 * amount), 8);
        assert_eq!(remember(4, (8 + 16) * amount - 1), 8);
        assert_eq!(remember(4, (8 + 16) * amount), 16);
        for ordinal in 0..5 {
            assert_eq!(
                cache
                    .links
                    .get(None, ordinal)
                    .and_then(Location::last_index),
                Some(ordinal)
            );
        }
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn cache_maintenance_retains_original_cancellation() {
        use super::super::caller::PreparationCaller;
        use filament_exact::{Cancel, CancelCause};

        let cancel = Cancel::new();
        let (bounds, storage) =
            fsl_package_base::V2ReadLimits::bounded(1 << 30).execution_resources(&cancel);
        let mut cache = LocationPathCache::new("Claim");
        let stack = Location::at(Origin::Expression, &[0; 128]);
        cancel.cancel(CancelCause::Requested);
        let expected = crate::bare_slot::BareProtocolPreparationError::from(
            crate::wire_id::WireGraphPreparationError::from(
                bounds.poll().expect_err("the original caller is cancelled"),
            ),
        );
        let caller = PreparationCaller::borrowing(&bounds, &storage);
        let admission = Admission(Some(&caller));
        assert!(matches!(
            cache.pop_to(stack, 0, &admission),
            Err(BuildError::Preparation)
        ));
        assert_eq!(
            format!("{:?}", caller.take_failure()),
            format!("{:?}", Some(&expected))
        );
        let caller = PreparationCaller::borrowing(&bounds, &storage);
        let admission = Admission(Some(&caller));
        assert!(matches!(
            cache.links.grow(None, &admission),
            Err(BuildError::Preparation)
        ));
        assert_eq!(
            format!("{:?}", caller.take_failure()),
            format!("{:?}", Some(&expected))
        );
        assert!(cache.links.slots.is_empty());
    }

    #[trace("FR-226-AC-13")]
    #[trace("FR-383-AC-39")]
    #[test]
    fn path_cache_roots_remain_separate_for_each_exact_origin() {
        let row = protocol_location("Claim", &[1, 2]);
        let mut left_cache = LocationPathCache::new("Claim");
        let mut right_cache = LocationPathCache::new("Claim");

        let left = admitted_location(&mut left_cache, &row);
        let right = admitted_location(&mut right_cache, &row);

        assert_eq!(left.path(), right.path());
        assert!(!left.shares_chain_with(&right));
    }

    #[trace("FR-226-AC-13")]
    #[trace("FR-383-AC-58")]
    #[test]
    fn swapped_path_rows_keep_their_original_path_identity() {
        let prior = protocol_location("Claim", &[1, 2, 4]);
        let next = protocol_location("Claim", &[1, 2, 3]);
        let mut cache = LocationPathCache::new("Claim");
        let later = admitted_location(&mut cache, &prior);
        let earlier = admitted_location(&mut cache, &next);

        assert_eq!(later.path(), [1, 2, 4]);
        assert_eq!(earlier.path(), [1, 2, 3]);
        assert!(!later.shares_chain_with(&earlier));
    }

    #[trace("FR-226-AC-13")]
    #[test]
    fn deep_protocol_paths_are_built_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let path = vec![1; 20_000];
                let row = protocol_location("Claim", &path);
                let mut cache = LocationPathCache::new("Claim");
                let location = admitted_location(&mut cache, &row);
                assert_eq!(location.depth(), path.len());
            })
            .expect("small-stack test thread starts")
            .join()
            .expect("protocol path construction stays iterative");
    }

    #[trace("FR-226-AC-13")]
    #[trace("FR-383-AC-32")]
    #[trace("FR-383-AC-33")]
    #[test]
    fn protocol_path_scale_records_prefixes_links_peak_decode_and_total_time() {
        use std::time::Instant;

        for count in [1_000, 2_000, 4_000] {
            let rows: Vec<_> = (0..count)
                .map(|ordinal| protocol_location("Claim", &[1, ordinal]))
                .collect();
            let bytes = serde_json::to_vec(&rows).expect("path rows serialize");
            let started = Instant::now();
            let mut result = None;
            let measured = allocation_counter::measure(|| {
                let decode_started = Instant::now();
                let decoded: Vec<CheckedProtocolLocation> =
                    serde_json::from_slice(&bytes).expect("path rows decode");
                let decode = decode_started.elapsed();

                let mut cache = LocationPathCache::new("Claim");
                for row in &decoded {
                    let location = Admission(None)
                        .location(row, &mut cache)
                        .unwrap_or_else(|_| panic!("valid protocol path admits"));
                    drop(location);
                }
                let links = cache.links.len + cache.last.as_ref().unwrap().1.depth();
                result = Some((count + 1, links, decode));
            });
            let total = started.elapsed();
            let (distinct_prefixes, links, decode) =
                result.expect("the measurement records its counters");
            assert_eq!(links, distinct_prefixes);
            assert!(links <= PATH_INDEX_MAX_ENTRIES + 2);
            eprintln!(
                "protocol_path_scale rows={count} distinct_prefixes={distinct_prefixes} links={links} peak_bytes={} decode_us={} total_us={}",
                measured.bytes_max,
                decode.as_micros(),
                total.as_micros(),
            );
        }
    }

    fn model_input() -> fsl_semantics::model::intake::ModelPackageInput {
        let bytes = include_bytes!("../../../../tests/fixtures/spine-model.semantic-ir.json");
        let document: serde_json::Value =
            serde_json::from_slice(bytes).expect("the admitted model fixture is JSON");
        let mut packages = fsl_semantics::model::intake::ModelPackageInput::new();
        packages
            .insert(
                "acme/orders".to_owned(),
                fsl_semantics::model::intake::ModelPackageDocument::from_value(document),
                u64::try_from(bytes.len()).expect("fixture byte count fits"),
            )
            .expect("the fixture package identity is unique");
        packages
    }

    fn checked_protocol_package(
        source: &str,
        identity: &str,
        package_name: &str,
    ) -> fsl_package_base::CheckedPackage {
        use filament_semantic_value::checking::{CheckMode, CheckingLimits};
        use fsl_semantics::check::PackageDeclarations;

        let mut syntax_limits = fsl_cst::SyntaxLimits::default();
        syntax_limits.source_bytes = syntax_limits.source_bytes.max(source.len());
        syntax_limits.tokens = syntax_limits.tokens.max(source.len());
        syntax_limits.nodes = syntax_limits.nodes.max(source.len().saturating_mul(16));
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            fsl_foundation::SourceIdentity::new("qsl-5080", identity),
            "protocol.native",
            source.as_bytes(),
            syntax_limits,
        )
        .expect("protocol source parses");
        assert!(
            parsed.is_admissible(),
            "protocol source checks: {:?}",
            parsed.diagnostics()
        );
        let unit = fsl_forms::build_unit(&parsed).expect("protocol forms build");
        let (bounds, storage) = crate::term_scan::deep::limits();
        let packages = model_input();
        let selected_models = fsl_semantics::model::intake::admit_unit(
            &unit.selections().models,
            &packages,
            fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            &bounds,
            &storage,
        )
        .unwrap_or_else(|error| panic!("protocol model input admits: {error:?}"));
        let graph = PackageDeclarations::assemble(
            parsed.source().reference().clone(),
            package_name.to_owned(),
            unit,
            selected_models,
            Vec::new(),
            &bounds,
            &storage,
        )
        .unwrap_or_else(|error| panic!("protocol package assembles: {error:?}"))
        .check(
            CheckMode::Linked,
            CheckingLimits::new(u64::MAX).with_input_bytes(u64::MAX),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|error| panic!("protocol package checks: {error:?}"));
        fsl_package_base::CheckedPackage::link(graph)
    }

    fn package_with_deep_protocol_capture(
        count: usize,
    ) -> (
        fsl_package_base::CheckedPackage,
        std::sync::Arc<fsl_package_base::Emission>,
    ) {
        let additions = " + 1".repeat(count);
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile p = \"filament.protocol.finite-global/v1\";\n\
             profile m = \"filament.model.complete/v1\";\n\
             model M = \"acme/orders\";\n\
             protocol P using p over (input: M::Widget) on origin {{\n\
             capture chain: Integer = input.code{additions};\n\
             role R on M::Widget;\n\
             run sequence Main {{ }}\n\
             finish Done as (answer: Boolean) {{ true }};\n\
             }}\n"
        );
        let package = checked_protocol_package(&source, "scale", "scale");
        let emission = fsl_package_write::emit(
            &package,
            &fsl_package_write::EmitRequest::new(fsl_package_write::EmitLimits::new(1 << 30)),
        )
        .unwrap_or_else(|_| panic!("capture package emits"));
        (package, emission)
    }

    fn protocol_row_read_defect(
        mutate: impl FnOnce(&mut serde_json::Value),
    ) -> Result<crate::evaluation_view::ViewFailure, String> {
        let source = "language \"ix:native\" edition \"1-draft\";\n\
             profile p = \"filament.protocol.finite-global/v1\";\n\
             profile m = \"filament.model.complete/v1\";\n\
             model M = \"acme/orders\";\n\
             protocol P using p over (input: M::Widget) on origin {\n\
             capture Alpha: Integer = input.code;\n\
             capture Beta: Integer = input.code + 1;\n\
             role R on M::Widget;\n\
             run sequence Main { }\n\
             finish Done as (answer: Boolean) { true };\n\
             }\n";
        let package_for_emission = checked_protocol_package(&source, "mutations", "mutations");
        let emission = fsl_package_write::emit(
            &package_for_emission,
            &fsl_package_write::EmitRequest::new(fsl_package_write::EmitLimits::new(1 << 30)),
        )
        .unwrap_or_else(|_| panic!("mutation package emits"));
        drop(package_for_emission);
        let mut bytes: serde_json::Value =
            serde_json::from_slice(emission.package().bytes()).expect("emission is JSON");
        mutate(&mut bytes);
        let emission = match std::sync::Arc::try_unwrap(emission) {
            Ok(emission) => std::sync::Arc::new(
                emission
                    .with_package_bytes(serde_json::to_vec(&bytes).expect("mutated JSON encodes")),
            ),
            Err(_) => panic!("new emission has one owner before mutation"),
        };
        let package = checked_protocol_package(&source, "mutations", "mutations");
        let identity = fsl_semantics::library::LibraryName::new("mutations")
            .expect("the library name is valid");
        let packages = model_input();
        let read_limits = fsl_package_base::V2ReadLimits::bounded(1 << 30);
        let result = crate::source_read::read_evaluation_emission(
            &package,
            &emission,
            identity,
            &packages,
            read_limits,
            std::collections::BTreeMap::new(),
            crate::source_read::SourceWitnessSupplier::new(&emission),
            &filament_exact::Cancel::new(),
        );
        match result {
            Ok(read) => {
                let (bounds, storage) =
                    read_limits.execution_resources(&filament_exact::Cancel::new());
                let cached = read.evaluation_view(&bounds, &storage);
                let legacy = read.evaluation_view_with_legacy_paths(&bounds, &storage);
                let cached = match cached {
                    Ok(_) => panic!("the mutated package must refuse"),
                    Err(error) => error,
                };
                let legacy = match legacy {
                    Ok(_) => panic!("the mutated package must refuse under legacy paths"),
                    Err(error) => error,
                };
                assert_eq!(format!("{cached:?}"), format!("{legacy:?}"));
                Ok(cached)
            }
            Err(error) => Err(format!("{error:?}")),
        }
    }

    fn protocol_row_read_refusal(mutate: impl FnOnce(&mut serde_json::Value)) -> String {
        match protocol_row_read_defect(mutate) {
            Ok(defect) => format!("{defect:?}"),
            Err(defect) => defect,
        }
    }

    fn protocol_rows_mutated(value: &mut serde_json::Value) -> &mut Vec<serde_json::Value> {
        value["checked_term_data"]["protocol_locations"]
            .as_array_mut()
            .expect("the emitted package has protocol location rows")
    }

    #[trace("FR-383-AC-32")]
    #[trace("FR-383-AC-33")]
    #[test]
    fn full_reader_refuses_missing_and_extra_protocol_visits() {
        let missing = protocol_row_read_refusal(|value| {
            let rows = protocol_rows_mutated(value);
            assert!(rows.len() > 1, "fixture has several protocol rows");
            rows.pop();
        });
        assert!(missing.contains("MissingLocationProjection"), "{missing}");

        let extra = protocol_row_read_refusal(|value| {
            let rows = protocol_rows_mutated(value);
            assert!(!rows.is_empty(), "fixture has a protocol row");
            rows.push(rows[0].clone());
        });
        assert!(
            extra.contains("MissingLocationProjection") || extra.contains("InvalidPackage"),
            "{extra}"
        );
    }

    #[trace("FR-383-AC-32")]
    #[trace("FR-383-AC-33")]
    #[test]
    fn full_reader_refuses_swapped_protocol_application_owners() {
        let refusal = protocol_row_read_refusal(|value| {
            let rows = protocol_rows_mutated(value);
            let pair = (0..rows.len()).find_map(|left| {
                ((left + 1)..rows.len()).find_map(|right| {
                    (rows[left]["application"] != rows[right]["application"])
                        .then_some((left, right))
                })
            });
            let (left, right) = pair.expect("fixture has rows from distinct applications");
            let first = rows[left]["application"].clone();
            rows[left]["application"] = rows[right]["application"].clone();
            rows[right]["application"] = first;
        });
        assert!(
            refusal.contains("MissingLocationProjection") || refusal.contains("InvalidPackage"),
            "{refusal}"
        );
    }

    #[trace("FR-383-AC-39")]
    #[test]
    fn full_reader_keeps_protocol_owner_roots_distinct() {
        let refusal = protocol_row_read_refusal(|value| {
            for row in protocol_rows_mutated(value) {
                row["location"]["origin"]["name"] = serde_json::json!("Other");
            }
        });
        assert!(refusal.contains("MissingLocationProjection"), "{refusal}");
    }

    #[trace("FR-383-AC-32")]
    #[trace("FR-383-AC-39")]
    #[test]
    fn full_reader_reports_first_protocol_owner_refusal() {
        use crate::evaluation_view::ViewFailure;

        let read = |left, right| {
            let defect = protocol_row_read_defect(|value| {
                let rows = protocol_rows_mutated(value);
                let other = rows
                    .iter()
                    .position(|row| row["application"] != rows[0]["application"])
                    .expect("fixture provides a second independent owner refusal");
                if left {
                    rows[0]["location"]["origin"]["name"] = serde_json::json!("Other");
                }
                if right {
                    rows[other]["location"]["origin"]["name"] = serde_json::json!("Another");
                }
            });
            let Ok(ViewFailure::Unsupported(refusal)) = defect else {
                panic!(
                    "both altered owners are admitted as rows but refuse projection: {defect:?}"
                );
            };
            assert_eq!(refusal.package(), "mutations");
            assert!(matches!(
                refusal.reason(),
                UnsupportedReason::MissingLocationProjection(_)
            ));
            refusal
        };
        let left = read(true, false);
        let right = read(false, true);
        let left_key = left.locus().key().expect("the left refusal names a node");
        let right_key = right.locus().key().expect("the right refusal names a node");
        assert_ne!(
            left_key, right_key,
            "the first-key control has competing loci"
        );
        let expected = if left_key < right_key { left } else { right };
        // The typed equality includes the original node, package, origin,
        // unpaired visit index and original pointer, not just the reason kind.
        assert_eq!(read(true, true), expected);
    }

    #[trace("FR-226-AC-13")]
    #[trace("FR-383-AC-32")]
    #[trace("FR-383-AC-35")]
    #[test]
    fn full_reader_legacy_and_cached_locations_match_at_one_two_and_four_thousand_rows() {
        use std::time::Instant;

        for count in [1_000, 2_000, 4_000] {
            let (package, emission) = package_with_deep_protocol_capture(count);
            let domain_packages = model_input();
            let measure = |legacy_paths: bool| {
                let read_limits = fsl_package_base::V2ReadLimits {
                    artifact_bytes: emission.package().bytes().len(),
                    nodes: u64::MAX,
                    edges: u64::MAX,
                    occurrences: u64::MAX,
                    diagnostics: u64::MAX,
                    storage: 1 << 30,
                    read_storage_bytes: u64::MAX,
                };
                let cancel = filament_exact::Cancel::new();
                let (view_bounds, view_storage) = read_limits.execution_resources(&cancel);
                let identity = fsl_semantics::library::LibraryName::new("scale")
                    .expect("the library name is valid");
                let mut measurements = None;
                let mut slots = None;
                CREATED_LINKS.set(0);
                let measured = allocation_counter::measure(|| {
                    let started = Instant::now();
                    let read = crate::source_read::read_evaluation_emission(
                        &package,
                        &emission,
                        identity,
                        &domain_packages,
                        read_limits,
                        std::collections::BTreeMap::new(),
                        crate::source_read::SourceWitnessSupplier::new(&emission),
                        &cancel,
                    )
                    .unwrap_or_else(|_| panic!("full checked package read succeeds"));
                    let decode = started.elapsed();
                    let view = if legacy_paths {
                        read.evaluation_view_with_legacy_paths(&view_bounds, &view_storage)
                    } else {
                        read.evaluation_view(&view_bounds, &view_storage)
                    }
                    .unwrap_or_else(|_| panic!("reader view projects the deep capture"));
                    let total = started.elapsed();
                    let rows = &read
                        .admitted()
                        .checked_term_data()
                        .expect("deep capture carries checked location rows")
                        .protocol_locations;
                    let deepest = &rows
                        .iter()
                        .max_by_key(|row| row.location.path.len())
                        .expect("deep capture carries a chain")
                        .location;
                    assert!(deepest.path.len() >= count);
                    assert_eq!(
                        rows.len(),
                        count + 1,
                        "every addition and the field read emit"
                    );
                    assert!(
                        rows.iter().all(|row| {
                            row.location.origin == deepest.origin
                                && deepest.path.starts_with(&row.location.path)
                        }),
                        "the checked wire rows are one exact origin and a single prefix chain"
                    );
                    slots = view.test_reader_slots();
                    measurements = Some((rows.len(), deepest.path.len(), decode, total));
                });
                let (rows, prefixes, decode, total) =
                    measurements.expect("full read metrics are captured");
                (
                    rows,
                    prefixes,
                    CREATED_LINKS.get(),
                    measured.bytes_max,
                    decode.as_micros(),
                    total.as_micros(),
                    slots.expect("reader-backed view retains its projected slots"),
                )
            };
            let cached = measure(false);
            let legacy = measure(true);
            assert_eq!((cached.0, cached.1), (legacy.0, legacy.1));
            cached.6.assert_same_protocol_slots(&legacy.6);
            eprintln!(
                "protocol_package_read rows={} distinct_prefixes={} cached_links={} cached_peak_bytes={} cached_decode_us={} cached_total_us={} legacy_links={} legacy_peak_bytes={} legacy_decode_us={} legacy_total_us={}",
                cached.0, cached.1, cached.2, cached.3, cached.4, cached.5,
                legacy.2, legacy.3, legacy.4, legacy.5,
            );
            assert_eq!(cached.2, cached.1, "a chain needs one link per prefix");
            assert!(legacy.2 > cached.2 * 100, "legacy rebuilds each prefix");
            assert!(
                cached.3 < legacy.3,
                "peak bytes must fall in the full reader"
            );
        }
    }

    #[trace("FR-226-AC-13")]
    #[trace("FR-383-AC-39")]
    #[test]
    fn path_cache_rejects_a_row_from_another_origin() {
        let row = protocol_location("Other", &[1]);
        let mut cache = LocationPathCache::new("Claim");

        assert!(Admission(None).location(&row, &mut cache).is_err());
        assert!(cache.last.is_none());
        assert!(cache.links.slots.is_empty());
    }
}

struct Admission<'a>(Option<&'a dyn ReaderProvision>);
impl Admission<'_> {
    #[implements("FR-226-AC-13")]
    fn work(&self, units: usize) -> Result<(), BuildError> {
        if let Some(caller) = self.0 {
            caller.work(units).map_err(BuildError::from)?;
        }
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn push<T>(&self, values: &mut Vec<T>, value: T) -> Result<(), BuildError> {
        self.work(1)?;
        if let Some(caller) = self.0 {
            list_room(values, |bytes| caller.storage(bytes))
                .and_then(|grown| caller.allocation(grown))
                .map_err(BuildError::from)?;
        }
        values.push(value);
        Ok(())
    }
    #[implements("FR-226-AC-13")]
    fn text(&self, original: &str) -> Result<String, BuildError> {
        match self.0 {
            Some(caller) => caller.text(original).map_err(BuildError::from),
            None => Ok(original.to_owned()),
        }
    }
    #[implements("FR-226-AC-13")]
    fn copy_id(&self, id: &CheckedNodeId) -> Result<CheckedNodeId, BuildError> {
        match self.0 {
            Some(caller) => caller.copy_id(id).map_err(BuildError::from),
            None => Ok(id.clone()),
        }
    }
    #[implements("FR-226-AC-13")]
    fn same(&self, left: &CheckedNodeId, right: &CheckedNodeId) -> Result<bool, BuildError> {
        match self.0 {
            Some(caller) => caller
                .compare_ids(left, right)
                .map(|order| order.is_eq())
                .map_err(BuildError::from),
            None => Ok(left == right),
        }
    }
    #[implements("FR-226-AC-13")]
    fn key(
        &self,
        index: &WireIndex<'_>,
        id: &CheckedNodeId,
    ) -> Result<filament_exact::NodeKey, BuildError> {
        match self.0 {
            Some(caller) => caller.key(&index.graph, id).map_err(BuildError::from),
            None => index.key(id),
        }
    }
    #[implements("FR-226-AC-13")]
    fn increment(
        &self,
        table: &mut NodeMap<usize>,
        id: &CheckedNodeId,
    ) -> Result<usize, BuildError> {
        let previous = table
            .get(0, id, self.0.map(MapFunding::Diagnostic))?
            .copied()
            .unwrap_or(0);
        let next = previous.checked_add(1).ok_or_else(|| {
            if let Some(caller) = self.0 {
                caller.overflow();
            }
            BuildError::Preparation
        })?;
        table.insert(
            0,
            self.copy_id(id)?,
            next,
            self.0.map(MapFunding::Diagnostic),
        )?;
        Ok(previous)
    }
    #[implements("FR-226-AC-13")]
    fn format(&self, arguments: core::fmt::Arguments<'_>) -> Result<String, BuildError> {
        use core::fmt::Write;
        let Some(caller) = self.0 else {
            return Ok(arguments.to_string());
        };
        struct Output<'a> {
            caller: &'a dyn ReaderProvision,
            text: String,
            failed: bool,
        }
        impl Write for Output<'_> {
            #[implements("FR-226-AC-13")]
            fn write_str(&mut self, text: &str) -> core::fmt::Result {
                let paid = (|| {
                    self.caller.work(text.len())?;
                    self.caller.storage(text.len())?;
                    self.caller
                        .allocation(self.text.try_reserve_exact(text.len()))?;
                    self.text.push_str(text);
                    Ok::<_, super::caller::AdmissionStopped>(())
                })();
                if paid.is_err() {
                    self.failed = true;
                    return Err(core::fmt::Error);
                }
                Ok(())
            }
        }
        let mut output = Output {
            caller,
            text: String::new(),
            failed: false,
        };
        let result = output.write_fmt(arguments);
        if output.failed {
            return Err(BuildError::Preparation);
        }
        result.expect("native record formatting writes only admitted fragments");
        Ok(output.text)
    }
    #[implements("FR-226-AC-13")]
    fn admit_child(&self, owner: &Origin, depth: usize) -> Result<(), BuildError> {
        LocationAdmission {
            caller: None,
            held: None,
            provision: self.0,
            native: None,
            failure: None,
        }
        .admit_child(owner, depth != 0)
        .map_err(|original| match (self.0, original) {
            (Some(_), super::LocationError::Retained) => BuildError::Preparation,
            (Some(caller), super::LocationError::Wire(original)) => {
                caller.fail(original.into());
                BuildError::Preparation
            }
            (None, _) => BuildError::Fault(fault("reader-location-ordinal-fits")),
        })
    }

    fn ordinal(
        &self,
        ordinal: &filament_contract_model::CheckedKeyOrdinal,
    ) -> Result<usize, BuildError> {
        self.work(1)?;
        match ordinal {
            filament_contract_model::CheckedKeyOrdinal::Safe(value) => usize::try_from(*value).ok(),
            filament_contract_model::CheckedKeyOrdinal::BeyondSafe(text) => {
                self.work(text.len())?;
                text.parse().ok()
            }
        }
        .ok_or_else(|| fault("reader-location-ordinal-fits").into())
    }

    fn location<'a>(
        &self,
        original: &'a CheckedProtocolLocation,
        cache: &mut LocationPathCache<'a>,
    ) -> Result<Location, BuildError> {
        let CheckedProtocolLocationOrigin::TypeDeclaration { name } = &original.origin else {
            return Err(fault("protocol-location-cache-holds-type-origin").into());
        };
        if name.as_ref() != cache.name {
            return Err(fault("protocol-location-cache-matches-exact-origin").into());
        }
        let owner = Origin::TypeDeclaration {
            name: self.text(name)?,
        };
        #[cfg(test)]
        if cache.legacy {
            let mut location = Location::root(owner);
            for ordinal in &original.path {
                let at = self.ordinal(ordinal)?;
                self.admit_child(&location.origin, location.depth())?;
                location = new_child(&location, at);
            }
            return Ok(location);
        }

        let mut previous = cache.last.take();
        let mut location = Location::root(Origin::Expression);
        for (depth, ordinal) in original.path.iter().enumerate() {
            let at = self.ordinal(ordinal)?;
            self.admit_child(&owner, depth)?;

            if previous
                .as_ref()
                .is_some_and(|(row, _)| row.path.get(depth) == Some(ordinal))
            {
                cache.reuse_link();
                continue;
            }
            if let Some((_, last)) = previous.take() {
                location = cache.pop_to(last, depth, self)?;
            }
            location = match cache.links.get(location.chain_address(), at).cloned() {
                Some(link) => {
                    cache.reuse_link();
                    link
                }
                None => new_child(&location, at),
            };
        }
        if let Some((_, last)) = previous {
            location = cache.pop_to(last, original.path.len(), self)?;
        }

        // The cached handles never carry owner text. Only this returned
        // location receives the exact owner admitted at the start of the row.
        if location.depth() != 0 {
            cache.last = Some((original, location.clone()));
        }
        location.origin = owner;
        Ok(location)
    }

    #[implements("FR-226-AC-13")]
    #[expect(
        clippy::too_many_arguments,
        reason = "each argument is a distinct original row field needed to preserve the refusal locus"
    )]
    fn missing(
        &self,
        index: &WireIndex<'_>,
        origin: &str,
        package: &str,
        application: &CheckedNodeId,
        group: &ApplicationRows<'_>,
        at: usize,
        visits: usize,
    ) -> Result<UnsupportedView, BuildError> {
        let pointer = match group.first() {
            Some((row, _)) => self.format(format_args!("{ROWS_POINTER}/{row}/location/origin"))?,
            None => self.text(ROWS_POINTER)?,
        };
        let key = self.key(index, application)?;
        let locus = match self.0 {
            Some(caller) => caller.copy_key(&key).map_err(BuildError::from)?,
            None => key.clone(),
        };
        if let Some(caller) = self.0 {
            caller.storage(256).map_err(BuildError::from)?;
        }
        Ok(UnsupportedView {
            package: self.text(package)?,
            locus: ViewLocus::node(locus),
            reason: UnsupportedReason::MissingLocationProjection(Box::new(MissingLocation {
                origin: self.text(origin)?,
                application: key,
                index: at,
                rows: group.len(),
                visits,
                defect: ("invalid_package", "invalid-value"),
                pointer,
            })),
        })
    }
    #[implements("FR-226-AC-13")]
    fn first(
        &self,
        current: Option<UnsupportedView>,
        found: UnsupportedView,
    ) -> Result<Option<UnsupportedView>, BuildError> {
        if let (Some(caller), Some(left)) = (self.0, current.as_ref()) {
            self.work(left.package.len())?;
            self.work(found.package.len())?;
            self.work(1)?;
            if let (Some(left), Some(right)) = (left.locus.key(), found.locus.key()) {
                caller.compare_keys(left, right).map_err(BuildError::from)?;
            }
        }
        Ok(first_refusal(current, Some(found)))
    }
}

impl<'a> OriginRows<'a> {
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn new(admitted: &'a CheckedPackageV2) -> Self {
        Self::new_using(admitted, None)
            .unwrap_or_else(|_| unreachable!("ordinary protocol rows have no caller admission"))
    }
    #[cfg(test)]
    pub(in crate::reader_protocol_projection) fn new_legacy(
        admitted: &'a CheckedPackageV2,
    ) -> Self {
        let mut rows = Self::new(admitted);
        rows.legacy = true;
        rows
    }

    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn new_using(
        admitted: &'a CheckedPackageV2,
        caller: Option<&dyn ReaderProvision>,
    ) -> Result<Self, BuildError> {
        let admission = Admission(caller);
        let mut rows: Vec<(&str, NodeMap<ApplicationRows<'a>>)> = Vec::new();
        let all = admitted
            .checked_term_data()
            .map_or(&[][..], |data| data.protocol_locations.as_slice());
        for (position, row) in all.iter().enumerate() {
            admission.work(1)?;
            let CheckedProtocolLocationOrigin::TypeDeclaration { name } = &row.location.origin
            else {
                continue;
            };
            let mut at = 0;
            while at < rows.len() {
                admission.work(name.len())?;
                admission.work(rows[at].0.len())?;
                match rows[at].0.cmp(name) {
                    core::cmp::Ordering::Less => at += 1,
                    _ => break,
                }
            }
            let same = match rows.get(at) {
                Some((held, _)) => {
                    admission.work(held.len())?;
                    admission.work(name.len())?;
                    *held == name.as_ref()
                }
                None => false,
            };
            if !same {
                admission.work(rows.len() - at)?;
                admission.push(
                    &mut rows,
                    (
                        name.as_ref(),
                        NodeMap::new(caller.map(MapFunding::Diagnostic)),
                    ),
                )?;
                let last = rows.len() - 1;
                rows[at..=last].rotate_right(1);
            }
            let applications = &mut rows[at].1;
            if applications
                .get(0, &row.application, caller.map(MapFunding::Diagnostic))?
                .is_none()
            {
                applications.insert(
                    0,
                    admission.copy_id(&row.application)?,
                    Vec::new(),
                    caller.map(MapFunding::Diagnostic),
                )?;
            }
            let group = applications
                .get_mut(0, &row.application, caller.map(MapFunding::Diagnostic))?
                .expect("the same actual application was inserted above");
            // Stable insertion by the original two scalar keys; no private
            // native-ID sorting or unadmitted sort workspace is invoked.
            let mut at = group.len();
            for (position, (_, held)) in group.iter().enumerate() {
                admission.work(1)?;
                if (row.occurrence.ordinal, row.term_ordinal)
                    < (held.occurrence.ordinal, held.term_ordinal)
                {
                    at = position;
                    break;
                }
            }
            admission.work(group.len() - at)?;
            admission.push(group, (position, row))?;
            let last = group.len() - 1;
            group[at..=last].rotate_right(1);
        }
        Ok(Self {
            rows,
            plain_caches: std::collections::BTreeMap::new(),
            #[cfg(test)]
            legacy: false,
        })
    }
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn groups(
        &self,
    ) -> impl Iterator<Item = (&'a str, &NodeMap<ApplicationRows<'a>>)> {
        self.rows.iter().map(|(name, rows)| (*name, rows))
    }
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn into_groups(
        self,
    ) -> impl Iterator<Item = (&'a str, NodeMap<ApplicationRows<'a>>)> {
        self.rows.into_iter()
    }
    #[implements("FR-390-AC-31", "FR-390-AC-52", "FR-390-AC-53")]
    #[implements("FR-226-AC-16")]
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn pair(
        &mut self,
        projection: &mut ReaderProtocolProjection,
        origin: &str,
        package: &str,
        index: &WireIndex<'_>,
    ) -> Result<Option<UnsupportedView>, PackageRefusal> {
        match self.pair_using(projection, origin, package, index, None) {
            Ok(view) => Ok(view),
            Err(BuildError::Fault(original)) => Err(PackageRefusal::Fault(original)),
            Err(_) => {
                unreachable!("ordinary protocol pairing has no projection or caller admission")
            }
        }
    }
    #[implements("FR-390-AC-31", "FR-390-AC-52", "FR-390-AC-53")]
    #[implements("FR-226-AC-16")]
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn pair_using(
        &mut self,
        projection: &mut ReaderProtocolProjection,
        origin: &str,
        package: &str,
        index: &WireIndex<'_>,
        caller: Option<&dyn ReaderProvision>,
    ) -> Result<Option<UnsupportedView>, BuildError> {
        let admission = Admission(caller);
        let empty = NodeMap::new(caller.map(MapFunding::Diagnostic));
        let mut matched = None;
        for (held, applications) in &self.rows {
            admission.work(held.len())?;
            admission.work(origin.len())?;
            if *held == origin {
                matched = Some((*held, applications));
                break;
            }
        }
        let (name, applications) = matched.unwrap_or(("", &empty));
        // Paid pairings finish under a single provision. The ordinary source
        // reader keeps its caches for all slot requests using this origin.
        let mut local = LocationPathCache::new(name);
        let locations = if caller.is_some() || name.is_empty() {
            &mut local
        } else {
            self.plain_caches
                .entry(name)
                .or_insert_with(|| LocationPathCache::new(name))
        };
        #[cfg(test)]
        if self.legacy {
            locations.legacy = true;
        }
        let order = walk_using(&projection.nodes, projection.root, caller)?;
        let mut visits = NodeMap::new(caller.map(MapFunding::Diagnostic));
        for &position in &order {
            for application in projection.nodes[position].terms() {
                admission.increment(&mut visits, application)?;
            }
        }
        let mut seen = NodeMap::new(caller.map(MapFunding::Diagnostic));
        let mut refusal = None;
        for position in order {
            let mut terms = Vec::new();
            for application in projection.nodes[position].terms() {
                admission.push(&mut terms, admission.copy_id(application)?)?;
            }
            for application in terms {
                let visit = seen
                    .get(0, &application, caller.map(MapFunding::Diagnostic))?
                    .copied()
                    .unwrap_or(0);
                let group =
                    applications.get(0, &application, caller.map(MapFunding::Diagnostic))?;
                let total = visits
                    .get(0, &application, caller.map(MapFunding::Diagnostic))?
                    .copied()
                    .unwrap_or(0);
                let empty = Vec::new();
                let group = group.unwrap_or(&empty);
                let Some((_, row)) = group.get(visit) else {
                    let missing = admission.missing(
                        index,
                        origin,
                        package,
                        &application,
                        group,
                        visit,
                        total,
                    )?;
                    refusal = admission.first(refusal, missing)?;
                    continue;
                };
                let location = admission.location(&row.location, locations)?;
                admission.increment(&mut seen, &application)?;
                let own = projection.nodes[position]
                    .term
                    .as_ref()
                    .map(|held| admission.same(held, &application))
                    .transpose()?
                    .unwrap_or(false);
                if own {
                    let key = projection.nodes[position]
                        .key
                        .as_ref()
                        .ok_or_else(|| fault("protocol-application-has-admitted-key"))?;
                    let key = match caller {
                        Some(caller) => caller.copy_key(key).map_err(BuildError::from)?,
                        None => key.clone(),
                    };
                    let origin = crate::exact::origin(
                        row.occurrence.role.as_wire(),
                        row.occurrence.ordinal,
                        index.bounds,
                        index.storage,
                    )?;
                    let node = &mut projection.nodes[position];
                    node.location = Some(location);
                    node.occurrence = Some(
                        filament_semantic_value::provenance::OccurrenceKey::new(key, origin),
                    );
                }
            }
        }
        for (_, application, group) in applications.iter() {
            admission.work(1)?;
            let total = visits
                .get(0, application, caller.map(MapFunding::Diagnostic))?
                .copied()
                .unwrap_or(0);
            if group.len() > total {
                let missing =
                    admission.missing(index, origin, package, application, group, total, total)?;
                refusal = admission.first(refusal, missing)?;
            }
        }
        Ok(refusal)
    }
}

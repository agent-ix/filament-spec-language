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
    rows: Vec<OriginGroup<'a>>,
}

struct OriginGroup<'a> {
    name: &'a str,
    applications: NodeMap<ApplicationRows<'a>>,
    locations: LocationPathCache<'a>,
}

/// Shared links for one exact type-declaration origin. The previous path is
/// kept as a stack; links that leave that stack enter a bounded index so a
/// later nonadjacent repeat can reuse the same validated parent chain.
struct LocationPathCache<'a> {
    name: &'a str,
    #[cfg(test)]
    legacy: bool,
    ordinals: Vec<usize>,
    locations: Vec<Location>,
    links: ParentOrdinalIndex,
}

struct CachedLocation {
    parent: Option<usize>,
    ordinal: usize,
    location: Location,
}

struct ParentOrdinalIndex {
    slots: Vec<Option<CachedLocation>>,
    len: usize,
}

const PATH_INDEX_MAX_ENTRIES: usize = 4_096;
const PATH_INDEX_INITIAL_BUCKETS: usize = 8;
const PATH_INDEX_MAX_BUCKETS: usize = PATH_INDEX_MAX_ENTRIES * 2;

impl<'a> LocationPathCache<'a> {
    fn new(name: &'a str) -> Self {
        Self {
            name,
            #[cfg(test)]
            legacy: false,
            ordinals: Vec::new(),
            locations: Vec::new(),
            links: ParentOrdinalIndex {
                slots: Vec::new(),
                len: 0,
            },
        }
    }

    #[cfg(test)]
    fn legacy(name: &'a str) -> Self {
        Self {
            name,
            legacy: true,
            ordinals: Vec::new(),
            locations: Vec::new(),
            links: ParentOrdinalIndex {
                slots: Vec::new(),
                len: 0,
            },
        }
    }

    fn remember_suffix(
        &mut self,
        from: usize,
        admission: &Admission<'_>,
    ) -> Result<(), BuildError> {
        for depth in from..self.ordinals.len() {
            admission.work(1)?;
            self.links.remember(
                self.locations[depth].chain_address(),
                self.ordinals[depth],
                &self.locations[depth + 1],
                admission,
            )?;
        }
        Ok(())
    }
}

impl ParentOrdinalIndex {
    fn hash(parent: Option<usize>, ordinal: usize) -> u64 {
        let mut value = parent.map_or(0x9e37_79b9_7f4a_7c15_u64, |address| address as u64);
        value ^= (ordinal as u64).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value ^= value >> 30;
        value = value.wrapping_mul(0xbf58_476d_1ce4_e5b9);
        value ^= value >> 27;
        value = value.wrapping_mul(0x94d0_49bb_1331_11eb);
        value ^ (value >> 31)
    }

    fn probe(
        &self,
        parent: Option<usize>,
        ordinal: usize,
        admission: &Admission<'_>,
    ) -> Result<(usize, bool), BuildError> {
        if self.slots.is_empty() {
            return Ok((0, false));
        }
        let mask = self.slots.len() - 1;
        let mut slot = Self::hash(parent, ordinal) as usize & mask;
        loop {
            admission.work(1)?;
            match &self.slots[slot] {
                None => return Ok((slot, false)),
                Some(entry) if entry.parent == parent && entry.ordinal == ordinal => {
                    return Ok((slot, true));
                }
                Some(_) => slot = (slot + 1) & mask,
            }
        }
    }

    fn get(
        &self,
        parent: Option<usize>,
        ordinal: usize,
        admission: &Admission<'_>,
    ) -> Result<Option<&Location>, BuildError> {
        let (slot, found) = self.probe(parent, ordinal, admission)?;
        if !found {
            return Ok(None);
        }
        match self.slots.get(slot).and_then(Option::as_ref) {
            Some(entry) => Ok(Some(&entry.location)),
            None => Err(fault("reader-path-index-hit-has-entry").into()),
        }
    }

    fn grow(&mut self, admission: &Admission<'_>) -> Result<(), BuildError> {
        let old = self.slots.len();
        let next = if old == 0 {
            PATH_INDEX_INITIAL_BUCKETS
        } else {
            old.saturating_mul(2).min(PATH_INDEX_MAX_BUCKETS)
        };
        let mut slots = Vec::new();
        let bytes = next
            .checked_sub(old)
            .and_then(|added| added.checked_mul(std::mem::size_of::<Option<CachedLocation>>()))
            .unwrap_or(usize::MAX);
        if let Some(caller) = admission.0 {
            caller.work(next).map_err(BuildError::from)?;
            caller.storage(bytes).map_err(BuildError::from)?;
            caller
                .allocation(slots.try_reserve_exact(next))
                .map_err(BuildError::from)?;
        } else {
            slots
                .try_reserve_exact(next)
                .map_err(|_| BuildError::Fault(fault("reader-path-index-reserves")))?;
        }
        slots.resize_with(next, || None);
        let previous = std::mem::replace(&mut self.slots, slots);
        for entry in previous.into_iter().flatten() {
            let (slot, found) = self.probe(entry.parent, entry.ordinal, admission)?;
            debug_assert!(!found, "rehash retains unique parent/ordinal keys");
            self.slots[slot] = Some(entry);
        }
        Ok(())
    }

    fn remember(
        &mut self,
        parent: Option<usize>,
        ordinal: usize,
        location: &Location,
        admission: &Admission<'_>,
    ) -> Result<(), BuildError> {
        if self.len >= PATH_INDEX_MAX_ENTRIES {
            return Ok(());
        }
        if !self.slots.is_empty() && self.probe(parent, ordinal, admission)?.1 {
            return Ok(());
        }
        if self.slots.is_empty() || self.len + 1 > self.slots.len() / 2 {
            self.grow(admission)?;
        }
        let location = admission.copy_location(location)?;
        let (slot, found) = self.probe(parent, ordinal, admission)?;
        debug_assert!(!found, "the key was absent before insertion");
        self.slots[slot] = Some(CachedLocation {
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

    fn admitted_location(
        cache: &mut LocationPathCache<'_>,
        name: &str,
        path: &[usize],
    ) -> Location {
        match Admission(None).location(&protocol_location(name, path), cache) {
            Ok(location) => location,
            Err(_) => panic!("valid test protocol location admits"),
        }
    }

    #[trace("FR-226-AC-13")]
    #[trace("FR-383-AC-35")]
    #[test]
    fn nonadjacent_protocol_paths_reuse_their_exact_parent_chain() {
        let mut cache = LocationPathCache::new("Claim");
        let first = admitted_location(&mut cache, "Claim", &[1, 2, 3]);
        let sibling = admitted_location(&mut cache, "Claim", &[1, 2, 4]);
        let repeated = admitted_location(&mut cache, "Claim", &[1, 2, 3]);

        assert_eq!(first.path(), [1, 2, 3]);
        assert_eq!(sibling.path(), [1, 2, 4]);
        assert!(first.shares_chain_with(&repeated));
        assert!(!first.shares_chain_with(&sibling));
        assert_eq!(cache.links.len, 2);
    }

    #[trace("FR-226-AC-13")]
    #[trace("FR-383-AC-39")]
    #[test]
    fn path_cache_roots_remain_separate_for_each_exact_origin() {
        let mut left_cache = LocationPathCache::new("Claim");
        let mut right_cache = LocationPathCache::new("Claim");

        let left = admitted_location(&mut left_cache, "Claim", &[1, 2]);
        let right = admitted_location(&mut right_cache, "Claim", &[1, 2]);

        assert_eq!(left.path(), right.path());
        assert!(!left.shares_chain_with(&right));
    }

    #[trace("FR-226-AC-13")]
    #[trace("FR-383-AC-58")]
    #[test]
    fn swapped_path_rows_keep_their_original_path_identity() {
        let mut cache = LocationPathCache::new("Claim");
        let later = admitted_location(&mut cache, "Claim", &[1, 2, 4]);
        let earlier = admitted_location(&mut cache, "Claim", &[1, 2, 3]);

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
                let mut cache = LocationPathCache::new("Claim");
                let location = admitted_location(&mut cache, "Claim", &path);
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
                let links = cache.links.len + cache.ordinals.len();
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
            CheckingLimits::default(),
            &fsl_semantics::check::test_support::ZeroRewardEvaluator,
        )
        .unwrap_or_else(|error| panic!("protocol package checks: {error:?}"));
        fsl_package_base::CheckedPackage::link(graph)
    }

    fn package_with_protocol_captures(
        count: usize,
    ) -> (
        fsl_package_base::CheckedPackage,
        std::sync::Arc<fsl_package_base::Emission>,
    ) {
        let captures = (0..count)
            .map(|ordinal| format!("capture capture_{ordinal}: Integer = input.code;\n"))
            .collect::<String>();
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile p = \"filament.protocol.finite-global/v1\";\n\
             profile m = \"filament.model.complete/v1\";\n\
             model M = \"acme/orders\";\n\
             protocol P using p over (input: M::Widget) on origin {{\n\
             {captures}\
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

    fn protocol_row_read_refusal(mutate: impl FnOnce(&mut serde_json::Value)) -> String {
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
                    Err(error) => format!("{error:?}"),
                };
                let legacy = match legacy {
                    Ok(_) => panic!("the mutated package must refuse under legacy paths"),
                    Err(error) => format!("{error:?}"),
                };
                assert_eq!(cached, legacy, "legacy and cached refusal must agree");
                return cached;
            }
            Err(error) => return format!("{error:?}"),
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
        let refusal = protocol_row_read_refusal(|value| {
            let row = &mut protocol_rows_mutated(value)[0];
            row["location"]["origin"]["name"] = serde_json::json!("Other");
        });
        assert!(refusal.contains("MissingLocationProjection"), "{refusal}");
        assert!(
            refusal.contains("index: 0"),
            "the first key is preserved: {refusal}"
        );
    }

    #[trace("FR-226-AC-13")]
    #[trace("FR-383-AC-32")]
    #[trace("FR-383-AC-35")]
    #[test]
    fn full_reader_legacy_and_cached_locations_match_at_one_two_and_four_thousand_rows() {
        use std::time::Instant;

        for count in [1_000, 2_000, 4_000] {
            let (package, emission) = package_with_protocol_captures(count);
            let domain_packages = model_input();
            let measure = |legacy_paths: bool| {
                let read_limits = fsl_package_base::V2ReadLimits::bounded(1 << 30);
                let cancel = filament_exact::Cancel::new();
                let (view_bounds, view_storage) =
                    read_limits.execution_resources(&filament_exact::Cancel::new());
                let identity = fsl_semantics::library::LibraryName::new("scale")
                    .expect("the library name is valid");
                let mut measurements = None;
                let mut slots = None;
                let measured = allocation_counter::measure(|| {
                    let total_started = Instant::now();
                    let decode_started = Instant::now();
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
                    let decode = decode_started.elapsed();
                    let rows = read
                        .admitted()
                        .checked_term_data()
                        .map_or(0, |data| data.protocol_locations.len());
                    assert!(rows >= count, "the generator emits a row for every capture");
                    let view = if legacy_paths {
                        read.evaluation_view_with_legacy_paths(&view_bounds, &view_storage)
                    } else {
                        read.evaluation_view(&view_bounds, &view_storage)
                    }
                    .unwrap_or_else(|_| panic!("reader view projects every capture"));
                    slots = Some(
                        view.test_reader_slots()
                            .expect("reader-backed view retains its projected slots"),
                    );
                    std::hint::black_box(&view);
                    measurements = Some((rows, decode, total_started.elapsed()));
                });
                let (rows, decode, total) = measurements.expect("full read metrics are captured");
                let signature = slots
                    .expect("reader slots are retained beyond allocation measurement")
                    .test_signature();
                (
                    rows,
                    measured.bytes_max,
                    decode.as_micros(),
                    total.as_micros(),
                    signature,
                )
            };
            let cached = measure(false);
            let legacy = measure(true);
            assert_eq!(cached.0, legacy.0, "both strategies see the same rows");
            assert_eq!(cached.4, legacy.4, "both strategies produce equal views");
            eprintln!(
                "protocol_package_read rows={} cached_peak_bytes={} cached_decode_us={} cached_total_us={} legacy_peak_bytes={} legacy_decode_us={} legacy_total_us={}",
                cached.0,
                cached.1,
                cached.2,
                cached.3,
                legacy.1,
                legacy.2,
                legacy.3,
            );
        }
    }

    #[trace("FR-226-AC-13")]
    #[trace("FR-383-AC-39")]
    #[test]
    fn path_cache_rejects_a_row_from_another_origin() {
        let mut cache = LocationPathCache::new("Claim");

        assert!(Admission(None)
            .location(&protocol_location("Other", &[1]), &mut cache)
            .is_err());
        assert!(cache.locations.is_empty());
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
    fn copy_location(&self, location: &Location) -> Result<Location, BuildError> {
        LocationAdmission {
            caller: None,
            held: None,
            provision: self.0,
            native: None,
            failure: None,
        }
        .copy(location)
        .map_err(|original| match (self.0, original) {
            (Some(_), super::LocationError::Retained) => BuildError::Preparation,
            (Some(caller), super::LocationError::Wire(original)) => {
                caller.fail(original.into());
                BuildError::Preparation
            }
            (None, _) => BuildError::Fault(fault("reader-location-copy-is-admitted")),
        })
    }

    fn child_location(&self, parent: &Location, ordinal: usize) -> Result<Location, BuildError> {
        LocationAdmission {
            caller: None,
            held: None,
            provision: self.0,
            native: None,
            failure: None,
        }
        .child(parent, ordinal)
        .map_err(|original| match (self.0, original) {
            (Some(_), super::LocationError::Retained) => BuildError::Preparation,
            (Some(caller), super::LocationError::Wire(original)) => {
                caller.fail(original.into());
                BuildError::Preparation
            }
            (None, _) => BuildError::Fault(fault("reader-location-ordinal-fits")),
        })
    }

    fn location(
        &self,
        original: &CheckedProtocolLocation,
        cache: &mut LocationPathCache<'_>,
    ) -> Result<Location, BuildError> {
        let CheckedProtocolLocationOrigin::TypeDeclaration { name } = &original.origin else {
            return Err(fault("protocol-location-cache-holds-type-origin").into());
        };
        self.work(name.len())?;
        if name.as_ref() != cache.name {
            return Err(fault("protocol-location-cache-matches-exact-origin").into());
        }
        #[cfg(test)]
        if cache.legacy {
            let owner = Origin::TypeDeclaration {
                name: self.text(name)?,
            };
            let mut location = Location::root(owner);
            for ordinal in &original.path {
                self.work(1)?;
                let ordinal = match ordinal {
                    filament_contract_model::CheckedKeyOrdinal::Safe(value) => {
                        usize::try_from(*value).ok()
                    }
                    filament_contract_model::CheckedKeyOrdinal::BeyondSafe(text) => {
                        self.work(text.len())?;
                        text.parse().ok()
                    }
                }
                .ok_or_else(|| fault("reader-location-ordinal-fits"))?;
                location = self.child_location(&location, ordinal)?;
            }
            return self.copy_location(&location);
        }
        if cache.locations.is_empty() {
            let owner = Origin::TypeDeclaration {
                name: self.text(name)?,
            };
            self.push(&mut cache.locations, Location::root(owner))?;
        }

        let previous_len = cache.ordinals.len();
        let mut diverged = false;
        let mut depth = 0;
        for ordinal in &original.path {
            self.work(1)?;
            let at = match ordinal {
                filament_contract_model::CheckedKeyOrdinal::Safe(value) => {
                    usize::try_from(*value).ok()
                }
                filament_contract_model::CheckedKeyOrdinal::BeyondSafe(text) => {
                    self.work(text.len())?;
                    text.parse().ok()
                }
            }
            .ok_or_else(|| fault("reader-location-ordinal-fits"))?;

            if !diverged && depth < previous_len && cache.ordinals[depth] == at {
                self.work(1)?;
                depth += 1;
                continue;
            }
            if !diverged {
                cache.remember_suffix(depth, self)?;
                cache.ordinals.truncate(depth);
                cache.locations.truncate(depth + 1);
                diverged = true;
            }
            let parent = cache
                .locations
                .last()
                .expect("a type origin keeps a root location");
            let location = match cache.links.get(parent.chain_address(), at, self)? {
                Some(location) => {
                    self.work(1)?;
                    self.copy_location(location)?
                }
                None => self.child_location(parent, at)?,
            };
            self.push(&mut cache.ordinals, at)?;
            self.push(&mut cache.locations, location)?;
            depth += 1;
        }

        if !diverged && depth < previous_len {
            cache.remember_suffix(depth, self)?;
            cache.ordinals.truncate(depth);
            cache.locations.truncate(depth + 1);
        }
        self.copy_location(
            cache
                .locations
                .get(depth)
                .expect("each checked ordinal has one path-stack location"),
        )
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
        Self::new_using_with_cache(admitted, None, LocationPathCache::legacy)
            .unwrap_or_else(|_| unreachable!("ordinary protocol rows have no caller admission"))
    }
    pub(in crate::reader_protocol_projection) fn new_using(
        admitted: &'a CheckedPackageV2,
        caller: Option<&dyn ReaderProvision>,
    ) -> Result<Self, BuildError> {
        Self::new_using_with_cache(admitted, caller, LocationPathCache::new)
    }

    fn new_using_with_cache(
        admitted: &'a CheckedPackageV2,
        caller: Option<&dyn ReaderProvision>,
        mut make_cache: impl FnMut(&'a str) -> LocationPathCache<'a>,
    ) -> Result<Self, BuildError> {
        let admission = Admission(caller);
        let mut rows: Vec<OriginGroup<'a>> = Vec::new();
        let all = admitted
            .checked_term_data()
            .map_or(&[][..], |data| data.protocol_locations.as_slice());
        for (position, row) in all.iter().enumerate() {
            admission.work(1)?;
            let CheckedProtocolLocationOrigin::TypeDeclaration { name } = &row.location.origin
            else {
                continue;
            };
            let mut low = 0;
            let mut high = rows.len();
            while low < high {
                admission.work(name.len())?;
                let middle = low + (high - low) / 2;
                admission.work(rows[middle].name.len())?;
                match rows[middle].name.cmp(name.as_ref()) {
                    core::cmp::Ordering::Less => low = middle + 1,
                    _ => high = middle,
                }
            }
            let at = low;
            let same = match rows.get(at) {
                Some(held) => {
                    admission.work(held.name.len())?;
                    admission.work(name.len())?;
                    held.name == name.as_ref()
                }
                None => false,
            };
            if !same {
                admission.work(rows.len() - at)?;
                admission.push(
                    &mut rows,
                    OriginGroup {
                        name: name.as_ref(),
                        applications: NodeMap::new(caller.map(MapFunding::Diagnostic)),
                        locations: make_cache(name.as_ref()),
                    },
                )?;
                let last = rows.len() - 1;
                rows[at..=last].rotate_right(1);
            }
            let applications = &mut rows[at].applications;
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
            let key = (row.occurrence.ordinal, row.term_ordinal);
            let mut low = 0;
            let mut high = group.len();
            while low < high {
                admission.work(1)?;
                let middle = low + (high - low) / 2;
                let (_, held) = group[middle];
                if key < (held.occurrence.ordinal, held.term_ordinal) {
                    high = middle;
                } else {
                    low = middle + 1;
                }
            }
            let at = low;
            admission.work(group.len() - at)?;
            admission.push(group, (position, row))?;
            let last = group.len() - 1;
            group[at..=last].rotate_right(1);
        }
        Ok(Self { rows })
    }
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn groups(
        &self,
    ) -> impl Iterator<Item = (&'a str, &NodeMap<ApplicationRows<'a>>)> {
        self.rows
            .iter()
            .map(|group| (group.name, &group.applications))
    }
    #[implements("FR-226-AC-13")]
    pub(in crate::reader_protocol_projection) fn into_groups(
        self,
    ) -> impl Iterator<Item = (&'a str, NodeMap<ApplicationRows<'a>>)> {
        self.rows
            .into_iter()
            .map(|group| (group.name, group.applications))
    }
    #[implements("FR-226-AC-13")]
    fn group_mut(
        &mut self,
        name: &str,
        admission: &Admission<'_>,
    ) -> Result<Option<&mut OriginGroup<'a>>, BuildError> {
        for group in &mut self.rows {
            admission.work(group.name.len())?;
            admission.work(name.len())?;
            if group.name == name {
                return Ok(Some(group));
            }
        }
        Ok(None)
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
        let mut locations = None;
        let applications = match self.group_mut(origin, &admission)? {
            Some(group) => {
                locations = Some(&mut group.locations);
                &group.applications
            }
            None => &empty,
        };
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
                let location = admission.location(
                    &row.location,
                    locations
                        .as_deref_mut()
                        .expect("a matched protocol row has its exact-origin cache"),
                )?;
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

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The spine's four front-end operations composed over one source with the
//! default limits and a handle nobody cancels, for the tests that compare a
//! command's output with the library's.

use std::fmt;

use fsl_foundation::SourceIdentity;
use fsl_replay::spine::{
    check, package_with_temporal_selections, parse, select, CheckedUnit, CompileRefusal,
    DependencyInput, EmittedUnit, ParseRequest, SpineLimits, SuppliedLibrary,
};
use fsl_replay_base::test_support::prelude::FixtureContext;
use serde::de::{DeserializeSeed, Error, IgnoredAny, MapAccess, SeqAccess, Visitor};
use serde::Deserializer;

/// `bytes`, labelled `source` and displayed as `path`, through `parse`,
/// `select`, `check` and `package`.
pub fn emitted(
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
) -> Result<EmittedUnit, Box<CompileRefusal>> {
    emitted_with_authority(
        source,
        path,
        bytes,
        packages,
        dependencies,
        SpineLimits::default(),
    )
}

/// The same identity oracle with the owning fixture's limits.
pub fn emitted_with_authority(
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
) -> Result<EmittedUnit, Box<CompileRefusal>> {
    emitted_selecting(
        source,
        path,
        bytes,
        packages,
        dependencies,
        limits,
        Clocks::Unselected,
    )
}

/// The same identity oracle for a fixture that declares configured temporal
/// clauses and is not about clock selection: each clause is given the default
/// clock configuration of its profile, so emission (which refuses a configured
/// clause with no explicit selection, FR-322-AC-294) is not what the fixture
/// exercises.
pub fn emitted_with_default_clocks(
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
) -> Result<EmittedUnit, Box<CompileRefusal>> {
    emitted_selecting(
        source,
        path,
        bytes,
        packages,
        dependencies,
        SpineLimits::default(),
        Clocks::ProfileDefault,
    )
}

/// Whether emission is given an explicit clock selection per temporal clause.
#[derive(Clone, Copy)]
enum Clocks {
    Unselected,
    ProfileDefault,
}

fn emitted_selecting(
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    clocks: Clocks,
) -> Result<EmittedUnit, Box<CompileRefusal>> {
    let original = emitted_once(
        source.clone(),
        path,
        bytes,
        packages,
        dependencies,
        limits,
        clocks,
    )?;
    assert_format_identity(
        &original,
        source,
        path,
        bytes,
        packages,
        dependencies,
        (limits, clocks),
    );
    Ok(original)
}

/// Trace: FR-003-AC-9
/// Every successful fixture using this actual S1–S4 seam also checks its
/// formatted bytes under the same model and dependency selections.
fn assert_format_identity(
    original: &EmittedUnit,
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    (limits, clocks): (SpineLimits, Clocks),
) {
    // AC-9 isolates semantic identity; the AC-4/5/6 tests exercise exhaustion.
    // Give a fixture with an exact original S1 byte bound enough bytes for
    // its formatted layout, retaining its model/dependency/checking authority.
    let format_limits = fsl_cst::format::FormatLimits::default().with_output_bytes(usize::MAX);
    let formatted = {
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            source.clone(),
            path,
            bytes,
            limits.source,
        )
        .unwrap();
        fsl_cst::format::format_with_limits(&parsed, format_limits).unwrap()
    };
    let mut formatted_limits = limits;
    formatted_limits.source.source_bytes =
        formatted_limits.source.source_bytes.max(formatted.len());
    let formatted_source = source;
    {
        let reparsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            formatted_source.clone(),
            path,
            formatted.as_bytes(),
            formatted_limits.source,
        )
        .unwrap();
        assert_eq!(
            fsl_cst::format::format_with_limits(&reparsed, format_limits).unwrap(),
            formatted,
            "{path}: second pass"
        );
    }
    let checked = emitted_once(
        formatted_source,
        path,
        formatted.as_bytes(),
        packages,
        dependencies,
        formatted_limits,
        clocks,
    )
    .unwrap_or_else(|refusal| panic!("{path}: formatted fixture must check: {refusal}"));
    assert_eq!(
        original.sources()[0].text().as_bytes(),
        bytes,
        "{path}: original source retained"
    );
    assert_eq!(
        checked.sources()[0].text(),
        formatted,
        "{path}: formatted source retained"
    );
    assert_eq!(
        original.package().name(),
        checked.package().name(),
        "{path}: formatted source preserves checked package identity"
    );
    let original_graph = semantic_graph_without_regions(original.package().bytes());
    let formatted_graph = semantic_graph_without_regions(checked.package().bytes());
    if original_graph != formatted_graph {
        let at = original_graph
            .iter()
            .zip(&formatted_graph)
            .take_while(|(left, right)| left == right)
            .count();
        let excerpt = |graph: &[u8]| {
            let end = graph.len().min(at.saturating_add(200));
            String::from_utf8_lossy(&graph[at.saturating_sub(200).min(end)..end]).into_owned()
        };
        panic!(
            "{path}: formatted source preserves semantic package identity; first difference at byte {at}\n original: {}\nformatted: {}",
            excerpt(&original_graph),
            excerpt(&formatted_graph)
        );
    }
}

/// The package's `semantic_graph` without any `region`, `regions` or `span`
/// member, as bytes to compare: source positions move when canonical
/// formatting changes byte layout. The form is JSON with a comma after every
/// item and member, keeps the package's member order, and is written while the
/// package is read, so no JSON tree is built; a deep package's two trees and
/// their filtered copies were most of the identity check's memory.
pub fn semantic_graph_without_regions(package: &[u8]) -> Vec<u8> {
    let mut graph = Vec::new();
    let mut reader = serde_json::Deserializer::from_slice(package);
    PackageGraph(&mut graph)
        .deserialize(&mut reader)
        .expect("the package is JSON with a semantic_graph");
    reader.end().expect("the package is one JSON value");
    graph
}

/// Reads a package and writes only its `semantic_graph`.
struct PackageGraph<'out>(&'out mut Vec<u8>);

impl<'de> DeserializeSeed<'de> for PackageGraph<'_> {
    type Value = ();

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<(), D::Error> {
        deserializer.deserialize_map(self)
    }
}

impl<'de> Visitor<'de> for PackageGraph<'_> {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a package object")
    }

    fn visit_map<A: MapAccess<'de>>(self, mut members: A) -> Result<(), A::Error> {
        let mut found = false;
        while let Some(name) = members.next_key::<String>()? {
            if name == "semantic_graph" {
                found = true;
                members.next_value_seed(WithoutRegions(self.0))?;
            } else {
                members.next_value::<IgnoredAny>()?;
            }
        }
        if found {
            Ok(())
        } else {
            Err(A::Error::missing_field("semantic_graph"))
        }
    }
}

/// Writes one JSON value, leaving out source-position members at every depth.
struct WithoutRegions<'out>(&'out mut Vec<u8>);

impl WithoutRegions<'_> {
    fn scalar<T: serde::Serialize + ?Sized, E: Error>(self, value: &T) -> Result<(), E> {
        serde_json::to_writer(self.0, value).map_err(E::custom)
    }
}

impl<'de> DeserializeSeed<'de> for WithoutRegions<'_> {
    type Value = ();

    fn deserialize<D: Deserializer<'de>>(self, deserializer: D) -> Result<(), D::Error> {
        deserializer.deserialize_any(self)
    }
}

impl<'de> Visitor<'de> for WithoutRegions<'_> {
    type Value = ();

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter.write_str("a JSON value")
    }

    fn visit_unit<E: Error>(self) -> Result<(), E> {
        self.scalar(&())
    }

    fn visit_bool<E: Error>(self, value: bool) -> Result<(), E> {
        self.scalar(&value)
    }

    fn visit_i64<E: Error>(self, value: i64) -> Result<(), E> {
        self.scalar(&value)
    }

    fn visit_u64<E: Error>(self, value: u64) -> Result<(), E> {
        self.scalar(&value)
    }

    fn visit_f64<E: Error>(self, value: f64) -> Result<(), E> {
        self.scalar(&value)
    }

    fn visit_str<E: Error>(self, value: &str) -> Result<(), E> {
        self.scalar(value)
    }

    fn visit_seq<A: SeqAccess<'de>>(self, mut items: A) -> Result<(), A::Error> {
        self.0.push(b'[');
        while items.next_element_seed(WithoutRegions(self.0))?.is_some() {
            self.0.push(b',');
        }
        self.0.push(b']');
        Ok(())
    }

    fn visit_map<A: MapAccess<'de>>(self, mut members: A) -> Result<(), A::Error> {
        self.0.push(b'{');
        while let Some(name) = members.next_key::<String>()? {
            if matches!(name.as_str(), "region" | "regions" | "span") {
                members.next_value::<IgnoredAny>()?;
                continue;
            }
            serde_json::to_writer(&mut *self.0, &name).map_err(A::Error::custom)?;
            self.0.push(b':');
            members.next_value_seed(WithoutRegions(self.0))?;
            self.0.push(b',');
        }
        self.0.push(b'}');
        Ok(())
    }
}

fn emitted_once(
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    clocks: Clocks,
) -> Result<EmittedUnit, Box<CompileRefusal>> {
    let fixture = FixtureContext::new();
    let checked = checked_once(
        &source,
        path,
        bytes,
        packages,
        dependencies,
        limits,
        &fixture,
    )?;
    let selections = match clocks {
        Clocks::Unselected => Vec::new(),
        Clocks::ProfileDefault => default_clock_selections(&checked),
    };
    Ok(package_with_temporal_selections(
        &checked,
        &selections,
        limits.package,
        fixture.bounds().cancel(),
    )
    .map_err(refusal)?
    .into_value())
}

/// One default selection per configured temporal clause of `checked`, keyed by
/// the checked source and the clause's declaration span.
fn default_clock_selections(checked: &CheckedUnit) -> Vec<fsl_package::TemporalClockSelection> {
    use filament_checked::model::temporal::TemporalProfile;
    let graph = checked.package().checker_record();
    graph
        .checked()
        .temporal_clauses()
        .iter()
        .zip(graph.temporal_clause_facts())
        .filter_map(|(node, facts)| {
            let clause = node.clause();
            let clock = match clause.profile() {
                TemporalProfile::EventPositionFalseExtension => {
                    filament_contract_model::ClockConfiguration::EventPosition {
                        sequence_authority: "events-authority".into(),
                    }
                }
                TemporalProfile::TimestampedEventFiniteWindow => {
                    filament_contract_model::ClockConfiguration::TimestampedEvent {
                        timestamp_unit: "millisecond".into(),
                    }
                }
                TemporalProfile::FixedSampleFalseExtension => {
                    use filament_contract_model::ClockExactNumber::{Integer, Rational};
                    filament_contract_model::ClockConfiguration::FixedSample {
                        epoch: Integer {
                            decimal: "0".into(),
                        },
                        period: Rational {
                            numerator: "1".into(),
                            denominator: "10".into(),
                        },
                        unit: "milliseconds".into(),
                    }
                }
                // Every other profile is not clock-configured and takes no selection.
                _ => return None,
            };
            Some(fsl_package::temporal_clock_selection(
                graph.source().clone(),
                facts.span(),
                clock,
            ))
        })
        .collect()
}

fn refusal(failure: fsl_replay::spine::FrontEndFailure) -> Box<CompileRefusal> {
    fsl_replay::spine::refusal_or_fault(failure)
        .unwrap_or_else(|fault| panic!("the front end faulted: {fault:?}"))
}

fn checked_once(
    source: &SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    fixture: &FixtureContext,
) -> Result<CheckedUnit, Box<CompileRefusal>> {
    let parsed = parse(
        &ParseRequest {
            source,
            path,
            bytes,
        },
        limits.source,
        fixture.bounds().cancel(),
    )
    .map_err(refusal)?
    .into_value();
    let models = select(
        &parsed,
        packages,
        limits.model,
        fixture.bounds(),
        fixture.storage(),
    )
    .map_err(refusal)?
    .into_value();
    Ok(check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            source
                .label(fsl_foundation::source::SourceLabel::Identity)
                .to_owned(),
            &models,
            dependencies,
            limits,
            fixture.bounds(),
            fixture.storage(),
        ),
    )
    .map_err(refusal)?
    .into_value())
}

/// S1-S4 checked unit for tests that exercise APIs over the in-process checked
/// package rather than emitted package bytes.
pub fn checked(
    source: SourceIdentity,
    path: &str,
    bytes: &[u8],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
) -> Result<CheckedUnit, Box<CompileRefusal>> {
    checked_once(
        &source,
        path,
        bytes,
        packages,
        dependencies,
        SpineLimits::default(),
        &FixtureContext::new(),
    )
}

/// Formats every source in an actual dependency fixture, then checks each
/// reached package's own emitted identity, including transitive libraries.
pub fn dependency_fixture_identity(
    source: SourceIdentity,
    path: &str,
    text: &str,
    libraries: Vec<SuppliedLibrary>,
) {
    let format = |source: SourceIdentity, path: &str, bytes: &[u8]| {
        let parsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            source.clone(),
            path,
            bytes,
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        let formatted = fsl_cst::format::format(&parsed).unwrap();
        let reparsed = fsl_cst::parse(
            &fsl_cst::ParserContext::new(),
            source,
            path,
            formatted.as_bytes(),
            fsl_cst::SyntaxLimits::default(),
        )
        .unwrap();
        assert_eq!(
            fsl_cst::format::format(&reparsed).unwrap(),
            formatted,
            "{path}: dependency second pass"
        );
        formatted
    };
    let formatted_libraries: Vec<_> = libraries
        .iter()
        .map(|library| {
            let source = library.source.clone();
            SuppliedLibrary {
                identity: library.identity.clone(),
                source,
                path: library.path.clone(),
                bytes: format(library.source.clone(), &library.path, &library.bytes).into_bytes(),
            }
        })
        .collect();
    let original_input = DependencyInput::new(libraries).unwrap();
    let formatted_input = DependencyInput::new(formatted_libraries).unwrap();
    let formatted_text = format(source.clone(), path, text.as_bytes());
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let limits = SpineLimits::default();
    let formatted_source = source.clone();
    // The two sides are independent: check them on two threads.
    let (original, formatted) = std::thread::scope(|scope| {
        let original = scope.spawn(|| {
            checked_once(
                &source,
                path,
                text.as_bytes(),
                &packages,
                &original_input,
                limits,
                &FixtureContext::new(),
            )
            .expect("original fixture and its actual dependency closure check")
        });
        let formatted = checked_once(
            &formatted_source,
            path,
            formatted_text.as_bytes(),
            &packages,
            &formatted_input,
            limits,
            &FixtureContext::new(),
        )
        .expect("formatted fixture and its actual dependency closure check");
        (
            original.join().expect("the original check thread runs"),
            formatted,
        )
    });
    let mut pending = vec![(original.package(), formatted.package())];
    let mut visited = std::collections::BTreeSet::new();
    while let Some((original, formatted)) = pending.pop() {
        let original_emission = fsl_package::emit(
            original,
            &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
                .through_original_operation(),
        )
        .unwrap();
        assert!(
            original_emission.omitted().is_empty(),
            "{path}: original dependency emission omitted {:?}",
            original_emission.omitted()
        );
        let formatted_emission = fsl_package::emit(
            formatted,
            &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture())
                .through_original_operation(),
        )
        .unwrap();
        assert!(
            formatted_emission.omitted().is_empty(),
            "{path}: formatted dependency emission omitted {:?}",
            formatted_emission.omitted()
        );
        let original_name = original_emission.package().name().to_owned();
        if !visited.insert(original_name) {
            continue;
        }
        assert!(
            original
                .dependency_selections()
                .keys()
                .eq(formatted.dependency_selections().keys()),
            "{path}: formatting changes the selected libraries"
        );
        for (identity, original) in original.dependencies() {
            pending.push((
                original,
                formatted
                    .dependencies()
                    .get(identity)
                    .expect("same checked dependency"),
            ));
        }
    }
}

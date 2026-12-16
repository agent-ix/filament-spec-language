// SPDX-License-Identifier: AGPL-3.0-or-later
//! Closed constructor coordinates and original bytes for query components.

use std::collections::BTreeMap;

use filament_observation::authority::{self, bundle, Context, Limits};
use filament_observation::{Anchor, Identity};
use fsl_foundation::serde_object::Object;
use ix_trace_rs::implements;
use serde::{Deserialize, Deserializer};

use super::runtime_query_context_input::timestamp_at;
use super::Failure;

/// Canonical signed decimal text, decoded without a JSON floating point step.
#[derive(Clone, Copy)]
struct Time(i128);

impl<'de> Deserialize<'de> for Time {
    #[implements("FR-1063-AC-1")]
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let text = String::deserialize(deserializer)?;
        timestamp_at(&text, "/fixture/components")
            .map(Self)
            .map_err(|failure| serde::de::Error::custom(failure.message))
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Recipe<T> {
    bytes: String,
    selection: T,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct PopulationInput {
    bytes: String,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "kebab-case", deny_unknown_fields)]
enum AnchorFields {
    EventPosition {
        position: u64,
    },
    FixedSample {
        index: u64,
        epoch_nanos: Time,
        period_nanos: u64,
    },
    TimestampNanos {
        instant: Time,
    },
}

impl AnchorFields {
    #[implements("FR-1063-AC-1")]
    fn native(&self) -> Anchor {
        match self {
            Self::EventPosition { position } => Anchor::EventPosition(*position),
            Self::FixedSample {
                index,
                epoch_nanos,
                period_nanos,
            } => Anchor::FixedSample {
                index: *index,
                epoch_nanos: epoch_nanos.0,
                period_nanos: *period_nanos,
            },
            Self::TimestampNanos { instant } => Anchor::TimestampNanos(instant.0),
        }
    }
}

#[derive(Deserialize)]
#[serde(tag = "clock_family", rename_all = "kebab-case", deny_unknown_fields)]
enum BoundaryFields {
    EventPosition {
        lower: u64,
        upper_inclusive: u64,
        carrier_end_exclusive: u64,
        watermark: u64,
    },
    FixedSample {
        lower: u64,
        upper_inclusive: u64,
        carrier_end_exclusive: u64,
        watermark: u64,
    },
    TimestampedEvent {
        lower_nanos: Time,
        upper_inclusive_nanos: Time,
        carrier_end_exclusive_nanos: Time,
        watermark_nanos: Time,
    },
}

impl BoundaryFields {
    #[implements("FR-1063-AC-1")]
    fn native(&self) -> authority::TemporalBoundary {
        match self {
            Self::EventPosition {
                lower,
                upper_inclusive,
                carrier_end_exclusive,
                watermark,
            } => authority::TemporalBoundary::EventPosition {
                lower: *lower,
                upper_inclusive: *upper_inclusive,
                carrier_end_exclusive: *carrier_end_exclusive,
                watermark: *watermark,
            },
            Self::FixedSample {
                lower,
                upper_inclusive,
                carrier_end_exclusive,
                watermark,
            } => authority::TemporalBoundary::FixedSample {
                lower: *lower,
                upper_inclusive: *upper_inclusive,
                carrier_end_exclusive: *carrier_end_exclusive,
                watermark: *watermark,
            },
            Self::TimestampedEvent {
                lower_nanos,
                upper_inclusive_nanos,
                carrier_end_exclusive_nanos,
                watermark_nanos,
            } => authority::TemporalBoundary::TimestampedEvent {
                lower_nanos: lower_nanos.0,
                upper_inclusive_nanos: upper_inclusive_nanos.0,
                carrier_end_exclusive_nanos: carrier_end_exclusive_nanos.0,
                watermark_nanos: watermark_nanos.0,
            },
        }
    }
}

#[derive(Clone, Copy)]
struct Word<T>(T);

impl<'de, T: Deserialize<'de>> Deserialize<'de> for Word<T> {
    #[implements("FR-1063-AC-1")]
    fn deserialize<D: Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let word = String::deserialize(deserializer)?;
        T::deserialize(serde::de::value::StringDeserializer::<D::Error>::new(word)).map(Self)
    }
}

/// A tuple keeps every coordinate, including nullable ones, mandatory.
type IntervalInput = (String, String, String, Time, Time);
type CutoffInput = (String, String, Time, CutoffRuleInput, String);
type CaptureInput = (String, Object<AnchorFields>, Vec<(String, String, String)>);
type ProgressInput = (
    (String, String),
    Vec<String>,
    Object<BoundaryFields>,
    Word<authority::OpenClosed>,
    String,
    CutoffInput,
    String,
);
type ClosureInput = (
    String,
    String,
    Vec<String>,
    Object<BoundaryFields>,
    Word<authority::OpenClosed>,
);
type CompletenessFactInput = (
    String,
    Option<String>,
    Word<authority::completeness::FactStatus>,
);
type CompletenessInput = (
    String,
    Object<BoundaryFields>,
    Vec<CompletenessFactInput>,
);
type PositionInput = (String, String, String, Vec<(u64, String)>);
type PartialInput = (
    String,
    (bool, bool, Word<authority::partial::ValueReason>),
    IntervalInput,
    Option<Time>,
);
type AvailabilityInput = (Vec<String>, Vec<String>, DependencyInput, DependencyInput);
type ObservationInput = (String, CutoffInput);

#[derive(Deserialize)]
#[serde(try_from = "String")]
enum CutoffRuleInput {
    IngestionTimeAtOrBefore,
}

#[derive(Deserialize)]
#[serde(try_from = "String")]
enum DependencyInput {
    Available,
    Unavailable,
}

#[derive(Debug, thiserror::Error)]
#[error("unknown cutoff rule")]
struct UnknownCutoffRule;

#[derive(Debug, thiserror::Error)]
#[error("unknown dependency state")]
struct UnknownDependencyState;

impl TryFrom<String> for CutoffRuleInput {
    type Error = UnknownCutoffRule;
    #[implements("FR-1063-AC-1")]
    fn try_from(word: String) -> Result<Self, Self::Error> {
        match word.as_str() {
            "ingestion-time-at-or-before" => Ok(Self::IngestionTimeAtOrBefore),
            _ => Err(UnknownCutoffRule),
        }
    }
}

impl TryFrom<String> for DependencyInput {
    type Error = UnknownDependencyState;
    #[implements("FR-1063-AC-1")]
    fn try_from(word: String) -> Result<Self, Self::Error> {
        match word.as_str() {
            "available" => Ok(Self::Available),
            "unavailable" => Ok(Self::Unavailable),
            _ => Err(UnknownDependencyState),
        }
    }
}

impl DependencyInput {
    #[implements("FR-1063-AC-1")]
    fn native(&self) -> authority::availability::DependencyState {
        match self {
            Self::Available => authority::availability::DependencyState::Available,
            Self::Unavailable => authority::availability::DependencyState::Unavailable,
        }
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct ActivationFields {
    // obligation, binding, trigger, trigger observation; no inferred record index.
    trigger: (String, String, String, String),
    interval: IntervalInput,
    captures: Vec<(String, String, String, String, String)>,
    deadline: IntervalInput,
    progress: IntervalInput,
    event: IntervalInput,
    cutoff: IntervalInput,
    // Explicit inclusion of the original strict-read progress/closure/completeness.
    proofs: [bool; 3],
    contributions: ActivationContributions,
}

type ActivationContributions = (Option<(String, Vec<String>)>, Option<(String, Vec<String>)>);

/// Original byte paths and independent constructor coordinates for each role.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct ComponentsInput {
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    capture: Recipe<CaptureInput>,
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    progress: Recipe<ProgressInput>,
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    closure: Recipe<ClosureInput>,
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    completeness: Recipe<CompletenessInput>,
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    activation: Recipe<Object<ActivationFields>>,
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    position: Recipe<PositionInput>,
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    population: PopulationInput,
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    clock: Recipe<(String, String)>,
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    partial: Recipe<PartialInput>,
    #[serde(deserialize_with = "fsl_foundation::serde_object::from_object")]
    availability: Recipe<AvailabilityInput>,
    #[serde(deserialize_with = "fsl_foundation::serde_object::deserialize_objects")]
    observations: Vec<Recipe<ObservationInput>>,
}

struct ComponentBytes<'a> {
    capture: &'a [u8],
    progress: &'a [u8],
    closure: &'a [u8],
    completeness: &'a [u8],
    activation: &'a [u8],
    position: &'a [u8],
    population: &'a [u8],
    clock: &'a [u8],
    partial: &'a [u8],
    availability: &'a [u8],
    observations: Vec<&'a [u8]>,
}

#[implements("FR-1063-AC-1")]
fn identities(values: &[String]) -> Vec<Identity> {
    values.iter().map(Identity::new).collect()
}

#[implements("FR-1063-AC-1")]
fn cutoff(input: &CutoffInput) -> authority::observation::CutoffSelection {
    let rule = match input.3 {
        CutoffRuleInput::IngestionTimeAtOrBefore => {
            authority::observation::CutoffRule::IngestionTimeAtOrBefore
        }
    };
    authority::observation::CutoffSelection::new(
        Identity::new(&input.0),
        Identity::new(&input.1),
        input.2 .0,
        rule,
        Identity::new(&input.4),
    )
}

#[implements("FR-1063-AC-1")]
fn interval(
    input: &IntervalInput,
    limits: Limits,
) -> Result<authority::partial::EventTimeInterval, authority::Error> {
    authority::partial::EventTimeInterval::new(
        Identity::new(&input.0),
        Identity::new(&input.1),
        Identity::new(&input.2),
        input.3 .0,
        input.4 .0,
        limits,
    )
}

#[implements("FR-1063-AC-1")]
fn contribution(
    input: &Option<(String, Vec<String>)>,
) -> Option<authority::activation::Contribution> {
    input.as_ref().map(|(identity, support)| {
        authority::activation::Contribution::new(Identity::new(identity), identities(support))
    })
}

impl ComponentsInput {
    #[implements("FR-1063-AC-1")]
    fn read_component_bytes<'a>(
        &self,
        files: &'a BTreeMap<String, Vec<u8>>,
    ) -> Result<ComponentBytes<'a>, Failure> {
        let read = |path: &str| {
            files.get(path).map(Vec::as_slice).ok_or_else(|| {
                Failure::decode(
                    "/fixture/components",
                    format!("missing staged component bytes: {path}"),
                )
            })
        };
        Ok(ComponentBytes {
            capture: read(&self.capture.bytes)?,
            progress: read(&self.progress.bytes)?,
            closure: read(&self.closure.bytes)?,
            completeness: read(&self.completeness.bytes)?,
            activation: read(&self.activation.bytes)?,
            position: read(&self.position.bytes)?,
            population: read(&self.population.bytes)?,
            clock: read(&self.clock.bytes)?,
            partial: read(&self.partial.bytes)?,
            availability: read(&self.availability.bytes)?,
            observations: self
                .observations
                .iter()
                .map(|recipe| read(&recipe.bytes))
                .collect::<Result<Vec<_>, _>>()?,
        })
    }

    #[implements("FR-1063-AC-1")]
    fn capture_selection(&self) -> authority::capture::Selection {
        let (trigger, anchor, bindings) = &self.capture.selection;
        authority::capture::Selection::new(
            Identity::new(trigger),
            anchor.0.native(),
            bindings
                .iter()
                .map(|(capture, binding, record)| {
                    authority::capture::Binding::new(
                        Identity::new(capture),
                        Identity::new(binding),
                        Identity::new(record),
                    )
                })
                .collect(),
        )
    }

    #[implements("FR-1063-AC-1")]
    fn position_selection(&self) -> authority::position::Selection {
        let (ledger, clock, revision, positions) = &self.position.selection;
        authority::position::Selection::new(
            Identity::new(ledger),
            Identity::new(clock),
            Identity::new(revision),
            positions
                .iter()
                .map(|(position, record)| {
                    authority::position::Position::new(*position, Identity::new(record))
                })
                .collect(),
        )
    }

    #[implements("FR-1063-AC-1")]
    fn clock_selection(&self) -> authority::clock::Selection {
        let (clock, revision) = &self.clock.selection;
        authority::clock::Selection::new(Identity::new(clock), Identity::new(revision))
    }

    #[implements("FR-1063-AC-1")]
    fn availability_selection(&self) -> authority::availability::Selection {
        let (required, available, producer, contract) = &self.availability.selection;
        authority::availability::Selection::new(
            identities(required),
            identities(available),
            producer.native(),
            contract.native(),
        )
    }

    #[implements("FR-1063-AC-1")]
    pub(super) fn read(bytes: &[u8]) -> Result<Self, Failure> {
        let _ = fsl_foundation::unique_json::read(bytes)
            .map_err(|message| Failure::decode("/fixture/components", message))?;
        let mut decoder = serde_json::Deserializer::from_slice(bytes);
        fsl_foundation::serde_object::from_object(&mut decoder)
            .map_err(|error| Failure::decode("/fixture/components", error.to_string()))
    }

    /// All original assets, collected before the caller stages or opens files.
    #[implements("FR-1063-AC-1")]
    pub(super) fn references(&self) -> Vec<String> {
        let mut paths = vec![
            self.capture.bytes.clone(),
            self.progress.bytes.clone(),
            self.closure.bytes.clone(),
            self.completeness.bytes.clone(),
            self.activation.bytes.clone(),
            self.position.bytes.clone(),
            self.population.bytes.clone(),
            self.clock.bytes.clone(),
            self.partial.bytes.clone(),
            self.availability.bytes.clone(),
        ];
        paths.extend(self.observations.iter().map(|recipe| recipe.bytes.clone()));
        paths
    }

    /// Derive real documents and strictly read every original provision with the
    /// same selections. Native failures leave this boundary unchanged.
    #[implements("FR-1063-AC-1", "FR-1063-AC-3")]
    pub(super) fn build<R>(
        &self,
        context: Context<'_>,
        limits: Limits,
        files: &BTreeMap<String, Vec<u8>>,
        complete: impl FnOnce(Result<Result<Vec<bundle::Component>, authority::Error>, Failure>) -> R,
    ) -> R {
        macro_rules! native {
            ($operation:expr) => {
                match super::panic_to_tool(|| Ok($operation)) {
                    Ok(Ok(value)) => value,
                    Ok(Err(error)) => return complete(Ok(Err(error))),
                    Err(failure) => return complete(Err(failure)),
                }
            };
        }
        // Resolve the complete closure before any native semantic work.
        let bytes = match self.read_component_bytes(files) {
            Ok(bytes) => bytes,
            Err(failure) => return complete(Err(failure)),
        };

        let capture_selection = self.capture_selection();
        let capture = native!(authority::capture::derive(
            context,
            &capture_selection,
            limits
        ));
        let capture_view = native!(authority::capture::read(
            bytes.capture,
            context,
            &capture_selection,
            limits
        ));

        let (clock, sources, boundary, state, trigger, selected_cutoff, restoration) =
            &self.progress.selection;
        let progress_selection = authority::progress::Selection::new(
            authority::clock::Selection::new(Identity::new(&clock.0), Identity::new(&clock.1)),
            identities(sources),
            boundary.0.native(),
            state.0,
            Identity::new(trigger),
            cutoff(selected_cutoff),
            Identity::new(restoration),
        );
        let progress = native!(authority::progress::derive(
            context,
            &progress_selection,
            limits
        ));
        let progress_view = native!(authority::progress::read(
            bytes.progress,
            context,
            &progress_selection,
            limits
        ));

        let (clock, revision, sources, boundary, state) = &self.closure.selection;
        let closure_selection = authority::closure::Selection::new(
            Identity::new(clock),
            Identity::new(revision),
            identities(sources),
            boundary.0.native(),
            state.0,
        );
        let closure = native!(authority::closure::derive(
            context,
            &closure_selection,
            limits
        ));
        let closure_view = native!(authority::closure::read(
            bytes.closure,
            context,
            &closure_selection,
            limits
        ));

        let (boundary_identity, boundary, facts) = &self.completeness.selection;
        let completeness_selection = authority::completeness::Selection::new(
            Identity::new(boundary_identity),
            boundary.0.native(),
            facts
                .iter()
                .map(|(member, record, status)| {
                    authority::completeness::Fact::new(
                        Identity::new(member),
                        record.as_ref().map(Identity::new),
                        status.0,
                    )
                })
                .collect(),
        );
        let completeness = native!(authority::completeness::derive(
            context,
            &completeness_selection,
            limits
        ));
        let completeness_view = native!(authority::completeness::read(
            bytes.completeness,
            context,
            &completeness_selection,
            limits,
        ));

        let selected = &self.activation.selection.0;
        let (obligation, binding, trigger, record) = &selected.trigger;
        let captures = selected
            .captures
            .iter()
            .map(|(capture, record, value_type, value, provenance)| {
                authority::activation::Capture::new(
                    Identity::new(capture),
                    Identity::new(record),
                    Identity::new(value_type),
                    value.clone(),
                    Identity::new(provenance),
                )
            })
            .collect();
        let activation_selection = authority::activation::Selection::new(
            authority::activation::ActivationSelection::new(
                Identity::new(obligation),
                Identity::new(binding),
                Identity::new(trigger),
                Identity::new(record),
                native!(interval(&selected.interval, limits)),
                captures,
            ),
            authority::activation::ProgressSelection::new(
                native!(interval(&selected.deadline, limits)),
                native!(interval(&selected.progress, limits)),
            ),
            native!(interval(&selected.event, limits)),
            native!(interval(&selected.cutoff, limits)),
            native!(authority::activation::AuthorityProofs::new(
                &capture_view,
                selected.proofs[0].then_some(&progress_view),
                selected.proofs[1].then_some(&closure_view),
                selected.proofs[2].then_some(&completeness_view),
            )),
        )
        .with_contributions(
            contribution(&selected.contributions.0),
            contribution(&selected.contributions.1),
        );
        let activation = native!(authority::activation::derive(
            context,
            &activation_selection,
            limits
        ));
        let activation_view = native!(authority::activation::read(
            bytes.activation,
            context,
            &activation_selection,
            limits
        ));

        let position_selection = self.position_selection();
        let position = native!(authority::position::derive(
            context,
            &position_selection,
            limits
        ));
        let position_view = native!(authority::position::read(
            bytes.position,
            context,
            &position_selection,
            limits
        ));
        let population = native!(authority::population::derive(context, limits));
        let population_view = native!(authority::population::read(
            bytes.population,
            context,
            limits
        ));

        let clock_selection = self.clock_selection();
        let clock = native!(authority::clock::derive(context, &clock_selection, limits));
        let clock_view = native!(authority::clock::read(
            bytes.clock,
            context,
            &clock_selection,
            limits
        ));

        let (record, possibilities, selected_interval, ingestion) = &self.partial.selection;
        let partial_selection = authority::partial::Selection::new(
            Identity::new(record),
            native!(authority::partial::PossibilitySet::new(
                possibilities.0,
                possibilities.1,
                possibilities.2 .0,
            )),
            native!(interval(selected_interval, limits)),
            ingestion.map(|time| time.0),
        );
        let partial = native!(authority::partial::derive(
            context,
            &partial_selection,
            limits
        ));
        let partial_view = native!(authority::partial::read(
            bytes.partial,
            context,
            &partial_selection,
            limits
        ));

        let availability_selection = self.availability_selection();
        let availability = native!(authority::availability::derive(
            context,
            &availability_selection,
            limits
        ));
        let availability_view = native!(authority::availability::read(
            bytes.availability,
            context,
            &availability_selection,
            limits,
        ));

        let mut components = native!([
            (bundle::ComponentRole::Population, &population),
            (bundle::ComponentRole::Position, &position),
            (bundle::ComponentRole::Clock, &clock),
            (bundle::ComponentRole::Partial, &partial),
            (bundle::ComponentRole::Capture, &capture),
            (bundle::ComponentRole::Progress, &progress),
            (bundle::ComponentRole::Activation, &activation),
            (bundle::ComponentRole::Closure, &closure),
            (bundle::ComponentRole::Completeness, &completeness),
            (bundle::ComponentRole::Availability, &availability),
        ]
        .into_iter()
        .map(|(role, document)| bundle::Component::from_document(role, document))
        .collect::<Result<Vec<_>, authority::Error>>());
        let mut observation_documents = Vec::new();
        let mut observation_views = Vec::new();
        for (recipe, observation_bytes) in self.observations.iter().zip(bytes.observations) {
            let (record, selected_cutoff) = &recipe.selection;
            let selection = authority::observation::Selection::new(
                Identity::new(record),
                cutoff(selected_cutoff),
            );
            let document = native!(authority::observation::derive(context, &selection, limits));
            let view = native!(authority::observation::read(
                observation_bytes,
                context,
                &selection,
                limits
            ));
            components.push(native!(bundle::Component::from_document(
                bundle::ComponentRole::Observation,
                &document,
            )));
            observation_documents.push(document);
            observation_views.push(view);
        }
        let report = complete(Ok(Ok(components)));
        drop(observation_views);
        drop(observation_documents);
        drop((
            capture_view,
            progress_view,
            closure_view,
            completeness_view,
            activation_view,
            position_view,
            population_view,
            clock_view,
            partial_view,
            availability_view,
        ));
        drop((
            capture,
            progress,
            closure,
            completeness,
            activation,
            position,
            population,
            clock,
            partial,
            availability,
        ));
        report
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    use super::*;

    fn input() -> Value {
        let boundary = json!({"clock_family":"timestamped-event", "lower_nanos":"0",
            "upper_inclusive_nanos":"29", "carrier_end_exclusive_nanos":"30", "watermark_nanos":"30"});
        let cutoff = json!([
            "clock",
            "revision",
            "40",
            "ingestion-time-at-or-before",
            "rule"
        ]);
        let interval = json!(["clock", "revision", "unit", "8", "12"]);
        json!({
            "capture":{"bytes":"capture.json","selection":["trigger",{"kind":"timestamp-nanos","instant":"10"},[["capture","binding","record"]]]},
            "progress":{"bytes":"progress.json","selection":[["clock","revision"],["source"],boundary,"closed","trigger",cutoff,"restoration"]},
            "closure":{"bytes":"closure.json","selection":["clock","revision",["source"],boundary,"closed"]},
            "completeness":{"bytes":"completeness.json","selection":["boundary",boundary,[["member","record","available"]]]},
            "activation":{"bytes":"activation.json","selection":{
                "trigger":["obligation","binding","trigger","record"],"interval":interval,
                "captures":[["capture","record","type","1","source"]],
                "deadline":interval,"progress":interval,"event":interval,"cutoff":interval,
                "proofs":[true,true,true],"contributions":[null,null]}},
            "position":{"bytes":"position.json","selection":["ledger","clock","revision",[[0,"record"]]]},
            "population":{"bytes":"population.json"},
            "clock":{"bytes":"clock.json","selection":["clock","revision"]},
            "partial":{"bytes":"partial.json","selection":["record",[false,true,"known"],interval,null]},
            "availability":{"bytes":"availability.json","selection":[["result"],["result"],"available","available"]},
            "observations":[{"bytes":"first.json","selection":["record",cutoff]},
                {"bytes":"nested/second.json","selection":["second-record",cutoff]}]
        })
    }

    fn read(value: &Value) -> Result<ComponentsInput, Failure> {
        ComponentsInput::read(&serde_json::to_vec(value).unwrap())
    }

    #[test]
    #[trace("FR-1063-AC-1")]
    fn gathers_the_full_variable_component_asset_closure() {
        let recipe = read(&input()).unwrap_or_else(|failure| panic!("{}", failure.message));
        assert_eq!(
            recipe.references(),
            [
                "capture.json",
                "progress.json",
                "closure.json",
                "completeness.json",
                "activation.json",
                "position.json",
                "population.json",
                "clock.json",
                "partial.json",
                "availability.json",
                "first.json",
                "nested/second.json",
            ]
        );
    }

    #[test]
    #[trace("FR-1063-AC-1")]
    fn rejects_duplicate_nested_members_before_incomplete_constructor_decoding() {
        let bytes = br#"{"activation":{"selection":{"trigger":[],"trigger":[]}}}"#;
        let failure = ComponentsInput::read(bytes).err().unwrap();
        assert!(failure.message.contains("duplicate"), "{}", failure.message);
    }

    #[test]
    #[trace("FR-1063-AC-1")]
    fn rejects_nested_unknown_members_missing_nullable_axes_and_noncanonical_times() {
        let mut positional = input();
        positional["capture"] = json!(["capture.json", positional["capture"]["selection"].clone()]);
        assert!(read(&positional).is_err());
        let mut enum_alias = input();
        enum_alias["progress"]["selection"][3] = json!({"closed":null});
        assert!(read(&enum_alias).is_err());
        let mut value = input();
        value["activation"]["selection"]["trusted"] = json!(true);
        assert!(read(&value).is_err());
        let mut value = input();
        value["partial"]["selection"].as_array_mut().unwrap().pop();
        assert!(
            read(&value).is_err(),
            "a missing ingestion axis is not explicit null"
        );
        for bad_time in [
            json!("+10"),
            json!("010"),
            json!("-0"),
            json!(10),
            json!("170141183460469231731687303715884105728"),
        ] {
            let mut value = input();
            value["capture"]["selection"][1]["instant"] = bad_time;
            assert!(read(&value).is_err());
        }
    }

    #[test]
    #[trace("FR-1063-AC-1", "FR-1063-AC-3")]
    fn adjacent_cutoffs_above_float_precision_reach_distinct_native_identities() {
        let mut first = input();
        first["observations"][0]["selection"][1][2] = json!("9007199254740992");
        let mut second = first.clone();
        second["observations"][0]["selection"][1][2] = json!("9007199254740993");
        let first = read(&first).unwrap_or_else(|failure| panic!("{}", failure.message));
        let second = read(&second).unwrap_or_else(|failure| panic!("{}", failure.message));
        let first = cutoff(&first.observations[0].selection.1);
        let second = cutoff(&second.observations[0].selection.1);
        let limits = Limits::owner_max();
        assert_ne!(
            authority::observation::cutoff_identity(&first, limits).unwrap(),
            authority::observation::cutoff_identity(&second, limits).unwrap(),
        );
        assert_eq!(second.instant_nanos(), 9_007_199_254_740_993);
    }

    #[test]
    #[trace("FR-1063-AC-3")]
    fn reversed_intervals_preserve_the_original_native_error() {
        let coordinates = (
            "clock".into(),
            "revision".into(),
            "unit".into(),
            Time(12),
            Time(8),
        );
        let error = interval(&coordinates, Limits::owner_max()).unwrap_err();
        assert_eq!(error.code(), authority::ErrorCode::InvalidInterval);
        assert_eq!(error.usage(), authority::Usage::default());
    }
}

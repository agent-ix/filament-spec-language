// SPDX-License-Identifier: AGPL-3.0-or-later
//! Raw constructor inputs for the FR-1060 plan-authority corpus composition.

use filament_contract_model::{CheckedOccurrence, CheckedOccurrenceRole};
use filament_exact::{Bounds, Integer, Origin, Rational, Role, StorageBudget};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_analyze::monitor_root::{emit_plan_root, PlanRoot, PlanRootRefusal, PlanRootRequest};
use fsl_foundation::{node_wire::WireNodeId, SourceIdentity};
use fsl_package_base::number::ExactRational;
use fsl_replay::{
    spine::SpineLimits, Cancel, MonitorSubject, MonitorTarget, TimingObligationSettings,
};
use fsl_semantics::{library::LibraryName, model::intake::ModelPackageInput};
use ix_trace_rs::implements;
use serde::Deserialize;

/// Why a plan-authority fixture is not admitted.
#[derive(Debug, thiserror::Error)]
pub(super) enum PlanInputError {
    /// The bytes are not unique-member JSON.
    #[error(transparent)]
    Json(#[from] fsl_foundation::unique_json::UniqueJsonError),
    /// The document does not have the fixture's closed shape.
    #[error(transparent)]
    Shape(#[from] serde_json::Error),
    /// The fixture is another one.
    #[error("expected the plan-authority fixture")]
    Fixture,
    /// `events` is neither a path nor null.
    #[error("events must be a path or explicit null")]
    Events,
    /// The checked claim's package name is empty.
    #[error(transparent)]
    Library(#[from] fsl_semantics::library::InvalidLibraryName),
    /// The bounded identity construction stopped before a selection existed.
    #[error("bounded checked-claim identity construction stopped: {0:?}")]
    Stopped(filament_exact::Stop),
}

/// A closed fixture transport. Nested semantic values use their existing owners'
/// codecs; these constructor arguments confer no authority until native admission.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct PlanInput {
    pub fixture: String,
    pub authority_limits: [usize; 13],
    pub read_limits: [u64; 6],
    pub order_bytes: u64,
    pub storage_bytes: u64,
    pub program: String,
    pub models: Vec<String>,
    pub progress: String,
    pub events: serde_json::Value,
    pub source: (String, String),
    pub checked_source: (String, String),
    pub package: String,
    pub clause: String,
    pub checked_claim: CheckedClaimInput,
    pub target: (
        String,
        String,
        u32,
        ExactRational,
        Option<ExactRational>,
        u64,
        u64,
    ),
    pub agreement_horizon: u64,
}

#[derive(Deserialize)]
pub(super) struct CheckedClaimInput(
    pub String,
    #[serde(deserialize_with = "read_wire_node_id")] pub WireNodeId,
    pub CheckedOccurrence,
    pub String,
);

fn read_wire_node_id<'de, D: serde::Deserializer<'de>>(decoder: D) -> Result<WireNodeId, D::Error> {
    let value = serde_json::Value::deserialize(decoder)?;
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    fsl_foundation::node_wire::node_key_from_json(&value, bounds, storage)
        .map(WireNodeId)
        .map_err(|stop| {
            serde::de::Error::custom(format!("bounded node identity read stopped: {stop:?}"))
        })
}

impl PlanInput {
    #[implements("FR-1062-AC-1")]
    pub(super) fn read(bytes: &[u8]) -> Result<Self, PlanInputError> {
        let _ = fsl_foundation::unique_json::read(bytes)?;
        let mut decoder = serde_json::Deserializer::from_slice(bytes);
        let input: Self = fsl_foundation::serde_object::from_object(&mut decoder)?;
        if input.fixture != "plan-authority" {
            return Err(PlanInputError::Fixture);
        }
        Ok(input)
    }

    /// Every selected byte provision, including optional external event records.
    #[implements("FR-1062-AC-1")]
    pub(super) fn references(&self) -> Result<Vec<String>, PlanInputError> {
        let mut references = vec![self.program.clone(), self.progress.clone()];
        references.extend(self.models.iter().cloned());
        match &self.events {
            serde_json::Value::Null => {}
            serde_json::Value::String(path) => references.push(path.clone()),
            _ => return Err(PlanInputError::Events),
        }
        Ok(references)
    }

    /// Construct the independent claim without consulting the emitted root.
    #[implements("FR-1062-AC-2")]
    pub(super) fn checked_selection(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<(SourceIdentity, MonitorSubject), PlanInputError> {
        let CheckedClaimInput(package, node, occurrence, clause) = &self.checked_claim;
        let role = match occurrence.role {
            CheckedOccurrenceRole::Declaration => "declaration",
            CheckedOccurrenceRole::Type => "type",
            CheckedOccurrenceRole::Expression => "expression",
            CheckedOccurrenceRole::Anchor => "anchor",
            CheckedOccurrenceRole::Claim => "claim",
            CheckedOccurrenceRole::Generated => "generated",
        };
        let package = LibraryName::new(package.as_str())?;
        let role =
            Role::construct(role.to_owned(), bounds, storage).map_err(PlanInputError::Stopped)?;
        let origin = Origin::construct(role, occurrence.ordinal, bounds, storage)
            .map_err(PlanInputError::Stopped)?;
        Ok((
            SourceIdentity::new(&self.checked_source.0, &self.checked_source.1),
            MonitorSubject::new(
                package,
                node.0.clone(),
                OccurrenceKey::new(node.0.clone(), origin),
                clause,
            ),
        ))
    }

    /// Emit the actual root from original source and admitted model documents.
    /// The caller retains its original compilation limits and cancellation handle.
    #[implements("FR-1062-AC-2")]
    pub(super) fn emit(
        &self,
        program: &[u8],
        packages: &ModelPackageInput,
        package: &LibraryName,
        limits: SpineLimits,
        bounds: &Bounds,
        storage: &StorageBudget,
        cancel: &Cancel,
    ) -> Result<PlanRoot, PlanRootRefusal> {
        let source = SourceIdentity::new(&self.source.0, &self.source.1);
        let (counter, unit, width_bits, uncertainty, rate, gap, activations) = &self.target;
        let ratio = |value: ExactRational| -> Result<Rational, PlanRootRefusal> {
            // ExactRational has already admitted a positive, nonzero denominator.
            Rational::from_parts(
                &Integer::from(value.numerator()),
                &Integer::from(value.denominator()),
                bounds,
                storage,
            )
            .map_err(PlanRootRefusal::Stopped)
        };
        let target = MonitorTarget {
            counter: counter.clone(),
            unit: unit.clone(),
            width_bits: *width_bits,
            uncertainty: ratio(*uncertainty)?,
            max_event_rate: rate.map(ratio).transpose()?,
            max_reading_gap: *gap,
            max_activations: *activations,
        };
        let settings = TimingObligationSettings {
            agreement_horizon: self.agreement_horizon,
            timestamp_parameters: Default::default(),
        };
        emit_plan_root(
            &PlanRootRequest {
                source: &source,
                path: &self.program,
                bytes: program,
                packages,
                package_name: package,
                limits,
                clause: &self.clause,
                target: &target,
                settings: &settings,
                bounds,
                storage,
            },
            cancel,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::PlanInput;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    fn document() -> Value {
        json!({
            "fixture":"plan-authority", "authority_limits":[1048576,1048576,128,1048576,10000,10000,10000,10000,10000,10000,10000,10000,1000000],
            "read_limits":[67108864,1000000,10000000,10000000,10000,1000000000],
            "order_bytes":1048576, "storage_bytes":100000000,
            "program":"monitor.native", "models":["model.json"],
            "progress":"progress.json", "events":null,
            "source":["original-authority","original-source"],
            "checked_source":["independent-authority","independent-source"],
            "package":"fixture", "clause":"Original",
            "checked_claim":["independent", {"package":"independent","path":["clause"],"ordinal":2}, {"role":"claim","ordinal":7}, "Selected"],
            "target":["counter","us",12,{"kind":"rational","numerator":"0","denominator":"1"},null,3600,8],
            "agreement_horizon":8
        })
    }

    #[test]
    #[trace("FR-1062-AC-1")]
    fn closed_constructor_input_rejects_unknown_duplicate_and_omitted_events() {
        let bytes = serde_json::to_vec(&document()).unwrap();
        assert!(PlanInput::read(&bytes).is_ok());
        let mut extra = document();
        extra["trusted_view"] = json!({});
        assert!(PlanInput::read(&serde_json::to_vec(&extra).unwrap()).is_err());
        extra.as_object_mut().unwrap().remove("trusted_view");
        extra.as_object_mut().unwrap().remove("events");
        assert!(PlanInput::read(&serde_json::to_vec(&extra).unwrap()).is_err());
        let duplicate = format!(
            "{{\"program\":\"other.native\",{}",
            std::str::from_utf8(&bytes).unwrap().trim_start_matches('{')
        );
        assert!(PlanInput::read(duplicate.as_bytes()).is_err());
    }

    #[test]
    #[trace("FR-1062-AC-1", "FR-1062-AC-2")]
    fn independent_selection_and_every_byte_provision_are_preserved() {
        let mut document = document();
        document["events"] = json!("records.jsonl");
        let input = PlanInput::read(&serde_json::to_vec(&document).unwrap()).unwrap();
        assert_eq!(
            input.references().unwrap(),
            [
                "monitor.native",
                "progress.json",
                "model.json",
                "records.jsonl"
            ]
        );
        let cancel = fsl_replay::Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &cancel,
        );
        let exec = fsl_replay_spine::route::route_ctx(
            &bounds,
            filament_eval::StorageLimits::default(),
        );
        let (source, claim) = input
            .checked_selection(&bounds, exec.builder())
            .unwrap_or_else(|error| panic!("bounded checked selection: {error:?}"));
        assert_eq!(source.authority, "independent-authority");
        assert_eq!(source.identity, "independent-source");
        assert_eq!(claim.package().as_str(), "independent");
        assert_eq!(claim.clause_name(), "Selected");
        assert_eq!(claim.occurrence().origin().ordinal(), 7);
        assert_eq!(claim.occurrence().origin().role().to_string(), "claim");
    }
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored field models shared by the comparison runners.

use crate::world::{Model, Operation};

#[cfg(test)]
mod finite_induction_tests;

/// Write the ordinary public source request for the split-action commit model.
/// The caller supplies a new directory so earlier measurement inputs are retained.
pub fn write_commit_safety_request(
    directory: &std::path::Path,
    participants: usize,
) -> std::io::Result<std::path::PathBuf> {
    std::fs::create_dir(directory)?;
    let model = fixture(Family::TwoPhaseCommit, participants, Variant::Split);
    write_safety_request(
        directory,
        &model,
        serde_json::json!({"engine_set": "linked", "items": [{"claim": "TypeSafety"}]}),
        [("initial.json".to_owned(), model.snapshot())],
    )
}

fn write_safety_request(
    directory: &std::path::Path,
    model: &Model,
    mut request: serde_json::Value,
    documents: impl IntoIterator<Item = (String, Vec<u8>)>,
) -> std::io::Result<std::path::PathBuf> {
    use serde_json::json;
    use std::fs;

    fs::write(directory.join("commit.fsl"), model.unit())?;
    fs::write(directory.join("commit-model.json"), model.document())?;
    let mut selections = Vec::new();
    for (file, document) in documents {
        fs::write(directory.join(&file), document)?;
        selections.push(json!({"file": file}));
    }
    request["documents"] = json!(selections);
    request["program"] = json!({"source": {
        "file": "commit.fsl", "authority": "bench", "identity": "commit-safety",
        "document": "Commit", "formal_revision": 1
    }});
    request["models"] = json!([{"format": "semantic-ir/2.0.0", "source": {
        "file": "commit-model.json", "authority": "bench", "identity": "commit-domain",
        "document": "CommitDomain", "formal_revision": 1
    }}]);
    let path = directory.join("analyze.json");
    fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-analyze/1", "request": request}))?,
    )?;
    Ok(path)
}

mod commit;
pub use commit::commit_possible;

/// Authored action grouping.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Variant {
    Split,
    FullFrame,
    NoOp,
}

impl Variant {
    pub fn parse(value: &str) -> Option<Self> {
        match value {
            "split" => Some(Self::Split),
            "full-frame" => Some(Self::FullFrame),
            "no-op" => Some(Self::NoOp),
            _ => None,
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::Split => "split",
            Self::FullFrame => "full-frame",
            Self::NoOp => "no-op",
        }
    }
}

/// Field model selected for the comparison.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Family {
    TwoPhaseCommit,
    Mutex,
    Hanoi,
    ModFourRing,
}

impl Family {
    pub fn parse(value: &str) -> Option<Self> {
        match value {
            "two-phase-commit" => Some(Self::TwoPhaseCommit),
            "mutex" => Some(Self::Mutex),
            "hanoi" => Some(Self::Hanoi),
            "mod-four-ring" => Some(Self::ModFourRing),
            _ => None,
        }
    }

    pub fn label(self) -> &'static str {
        match self {
            Self::TwoPhaseCommit => "two-phase-commit",
            Self::Mutex => "mutex",
            Self::Hanoi => "hanoi",
            Self::ModFourRing => "mod-four-ring",
        }
    }

    pub fn module_name(self) -> &'static str {
        match self {
            Self::TwoPhaseCommit => "TwoPhaseCommit",
            Self::Mutex => "Mutex",
            Self::Hanoi => "Hanoi",
            Self::ModFourRing => "ModFourRing",
        }
    }

    pub fn module_source(self) -> &'static str {
        match self {
            Self::TwoPhaseCommit => {
                include_str!("../models/qsl-1907/TwoPhaseCommit.tla")
            }
            Self::Mutex => include_str!("../models/qsl-1907/Mutex.tla"),
            Self::Hanoi => include_str!("../models/qsl-1907/Hanoi.tla"),
            Self::ModFourRing => include_str!("../models/qsl-1907/ModFourRing.tla"),
        }
    }

    pub fn invariant_name(self) -> &'static str {
        match self {
            Self::TwoPhaseCommit => "DecisionSafety",
            Self::Mutex => "MutualExclusion",
            Self::Hanoi => "HanoiInvariant",
            Self::ModFourRing => "RingInvariant",
        }
    }

    pub fn expected_states(self, size: usize) -> u64 {
        let size = u32::try_from(size).expect("accepted size fits u32");
        match self {
            Self::TwoPhaseCommit => 1 + 2 * 2u64.pow(size) + 3u64.pow(size),
            Self::Mutex => 2u64.pow(size) + u64::from(size) * 2u64.pow(size - 1),
            Self::Hanoi => 3u64.pow(size),
            Self::ModFourRing => 4u64.pow(size),
        }
    }
}

/// Build the authored model with the requested action grouping.
pub fn fixture(family: Family, size: usize, variant: Variant) -> Model {
    fixture_with_property(family, size, variant, None)
}

/// Select a single named invariant, defaulting to the family's safety check.
pub fn fixture_with_property(
    family: Family,
    size: usize,
    variant: Variant,
    property: Option<(&str, &str)>,
) -> Model {
    let package = format!("bench/qsl1907-{}", family.label());
    let mut fields = Vec::<(String, String)>::new();
    let mut initial = Vec::<(String, i64)>::new();
    let mut transitions = Vec::<(String, Vec<String>)>::new();
    let mut integer_types = Vec::new();
    match family {
        Family::TwoPhaseCommit => {
            integer_types.push(("Phase".to_owned(), 0, 3));
            fields.push(("coordinator".to_owned(), format!("ix://{package}/Phase")));
            initial.push(("coordinator".to_owned(), 0));
            for participant in 0..size {
                let field = format!("participant{participant}");
                fields.push((field.clone(), format!("ix://{package}/Phase")));
                initial.push((field, 0));
            }
            transitions.push(action(
                &["pre(self.coordinator) = 0".to_owned()],
                &[("coordinator", 1)],
            ));
            let all_ready = (0..size)
                .map(|participant| format!("pre(self.participant{participant}) = 1"))
                .collect::<Vec<_>>()
                .join(" and ");
            transitions.push(action(
                &[format!("pre(self.coordinator) = 1 and ({all_ready})")],
                &[("coordinator", 2)],
            ));
            transitions.push(action(
                &["pre(self.coordinator) = 1".to_owned()],
                &[("coordinator", 3)],
            ));
            for participant in 0..size {
                let field = format!("participant{participant}");
                transitions.push(action(
                    &[
                        "pre(self.coordinator) = 1".to_owned(),
                        format!("pre(self.{field}) = 0"),
                    ],
                    &[(field.as_str(), 1)],
                ));
                transitions.push(action(
                    &[
                        "pre(self.coordinator) = 2".to_owned(),
                        format!("pre(self.{field}) = 1"),
                    ],
                    &[(field.as_str(), 2)],
                ));
                transitions.push(action(
                    &[
                        "pre(self.coordinator) = 3".to_owned(),
                        format!("(pre(self.{field}) = 0 or pre(self.{field}) = 1)"),
                    ],
                    &[(field.as_str(), 3)],
                ));
            }
        }
        Family::Mutex => {
            integer_types.push((
                "Owner".to_owned(),
                0,
                i64::try_from(size).expect("small model size"),
            ));
            integer_types.push(("Phase".to_owned(), 0, 2));
            fields.push(("owner".to_owned(), format!("ix://{package}/Owner")));
            initial.push(("owner".to_owned(), 0));
            for participant in 0..size {
                let field = format!("participant{participant}");
                fields.push((field.clone(), format!("ix://{package}/Phase")));
                initial.push((field, 0));
            }
            for participant in 0..size {
                let field = format!("participant{participant}");
                transitions.push(action(
                    &[format!("pre(self.{field}) = 0")],
                    &[(field.as_str(), 1)],
                ));
                transitions.push(action(
                    &[
                        "pre(self.owner) = 0".to_owned(),
                        format!("pre(self.{field}) = 1"),
                    ],
                    &[
                        (
                            "owner",
                            i64::try_from(participant + 1).expect("small model size"),
                        ),
                        (field.as_str(), 2),
                    ],
                ));
                transitions.push(action(
                    &[
                        format!("pre(self.owner) = {}", participant + 1),
                        format!("pre(self.{field}) = 2"),
                    ],
                    &[("owner", 0), (field.as_str(), 0)],
                ));
            }
        }
        Family::Hanoi => {
            integer_types.push(("Peg".to_owned(), 0, 2));
            for disk in 0..size {
                let field = format!("disk{disk}");
                fields.push((field.clone(), format!("ix://{package}/Peg")));
                initial.push((field, 0));
            }
            for disk in 0..size {
                let field = format!("disk{disk}");
                for source in 0..3 {
                    for destination in 0..3 {
                        if source == destination {
                            continue;
                        }
                        let mut preconditions = vec![format!("pre(self.{field}) = {source}")];
                        for smaller in 0..disk {
                            let smaller_field = format!("disk{smaller}");
                            preconditions.push(format!(
                                "pre(self.{smaller_field}) != {source} and pre(self.{smaller_field}) != {destination}"
                            ));
                        }
                        transitions.push(action(
                            &preconditions,
                            &[(field.as_str(), i64::from(destination))],
                        ));
                    }
                }
            }
        }
        Family::ModFourRing => {
            integer_types.push(("Value".to_owned(), 0, 3));
            for cell in 0..size {
                let field = format!("cell{cell}");
                fields.push((field.clone(), format!("ix://{package}/Value")));
                initial.push((field, 0));
            }
            for cell in 0..size {
                let field = format!("cell{cell}");
                for value in 0..4 {
                    transitions.push(action(
                        &[format!("pre(self.{field}) = {value}")],
                        &[(field.as_str(), (value + 1) % 4)],
                    ));
                }
            }
        }
    }
    let mut operations = Vec::with_capacity(transitions.len() + 1);
    let mut clauses = Vec::with_capacity(transitions.len() + 2);
    let field_names: Vec<String> = fields.iter().map(|(name, _)| name.clone()).collect();
    match variant {
        Variant::Split => {
            // Keep each assignment action separate. A disjunction inside one
            // operation forms a Cartesian candidate product before it can
            // reject all but one branch at each state.
            for (index, (transition, modifies)) in transitions.into_iter().enumerate() {
                let name = format!("step{index}");
                operations.push(Operation {
                    name: name.clone(),
                    parameters: Vec::new(),
                    modifies,
                });
                clauses.push(format!(
                    "post Step{index} using v on M::System::{name} {{ {transition} }}"
                ));
            }
        }
        Variant::FullFrame => {
            let relation = transitions
                .iter()
                .map(|transition| full_frame_action(transition, &field_names))
                .collect::<Vec<_>>()
                .join(" or ");
            operations.push(Operation {
                name: "step".to_owned(),
                parameters: Vec::new(),
                modifies: field_names.clone(),
            });
            clauses.push(format!(
                "post Step using v on M::System::step {{ {relation} }}"
            ));
        }
        Variant::NoOp => {}
    }
    // Keep the historical no-op as its own labeled operation so graph closure
    // and interpreter-order controls can report its contribution separately.
    let noop_name = format!("step{}", operations.len());
    operations.push(Operation {
        name: noop_name.clone(),
        parameters: Vec::new(),
        modifies: Vec::new(),
    });
    clauses.push(format!(
        "post NoOp using v on M::System::{noop_name} {{ {} }}",
        action(&[], &[]).0
    ));
    let mut type_checks = fields
        .iter()
        .map(|(field, field_type)| {
            let type_name = field_type.rsplit('/').next().unwrap_or_default();
            let (_, minimum, maximum) = integer_types
                .iter()
                .find(|(name, _, _)| name == type_name)
                .expect("every generated field refers to a declared integer type");
            format!("self.{field} >= {minimum} and self.{field} <= {maximum}")
        })
        .collect::<Vec<_>>();
    if family == Family::TwoPhaseCommit {
        for participant in 0..size {
            type_checks.push(format!(
                "(self.participant{participant} != 2 or self.coordinator = 2)"
            ));
            type_checks.push(format!(
                "(self.participant{participant} != 3 or self.coordinator = 3)"
            ));
        }
    }
    let type_checks = type_checks.join(" and ");
    let (name, predicate) = property.unwrap_or(("TypeSafety", &type_checks));
    clauses.push(format!(
        "invariant {name} using v on M::System at current {{ {predicate} }}"
    ));
    clauses.push("possible Reachable using v over (system: M::System) { true }".to_owned());
    let body = format!("{}\n", clauses.join("\n"));
    Model {
        package,
        object: "System".to_owned(),
        population: "systems".to_owned(),
        symmetric: false,
        integers: integer_types,
        fields,
        operations,
        profiles: String::new(),
        body,
        objects: vec![("system".to_owned(), initial)],
        unrelated: 0,
    }
}

fn action(preconditions: &[String], changes: &[(&str, i64)]) -> (String, Vec<String>) {
    let mut terms = preconditions.to_vec();
    let mut modifies = Vec::with_capacity(changes.len());
    for (variable, value) in changes {
        terms.push(format!("self.{variable} = {value}"));
        modifies.push((*variable).to_owned());
    }
    let expression = if terms.is_empty() {
        "true".to_owned()
    } else {
        format!("({})", terms.join(" and "))
    };
    (expression, modifies)
}

fn full_frame_action(transition: &(String, Vec<String>), fields: &[String]) -> String {
    let mut terms = vec![transition.0.clone()];
    for field in fields {
        if !transition.1.contains(field) {
            terms.push(format!("self.{field} = pre(self.{field})"));
        }
    }
    format!("({})", terms.join(" and "))
}

// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `Producer` and `Consumer` pair of FSpec TC-983 and TC-985, shared by
//! `fsl-package`'s composition unit tests and the root composition planner
//! tests (NFR-144). Both compile the model of
//! `fsl-semantics/tests/support/composition.rs`; each compiles its
//! dependencies through its own entry points, so this file names no
//! `fsl-package` item.

/// The header of each dependency unit.
pub(crate) const MODEL_HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.model.complete/v1\";\n\
     profile t = \"filament.temporal.infinite-trace/v1\";\n\
     model M = \"test/orders\";\n";

/// `Producer`'s package: the liveness guarantee `Sends` under its fairness
/// and the safety guarantee `Counted`.
pub(crate) const PRODUCER: &str =
    "temporal Sends using t over (p: M::Producer) clock \"model-steps\" \
     on origin { fair weak each M::Producer::send; always eventually holds(p.sent) }\n\
     temporal Counted using t over (p: M::Producer) clock \"model-steps\" \
     on origin { always holds(p.sent_count >= 0) }\n";

/// `Consumer`'s package: the liveness guarantee `Done` and the safety
/// guarantee `Bounded`.
pub(crate) const CONSUMER: &str =
    "temporal Done using t over (c: M::Consumer) clock \"model-steps\" \
     on origin { always (holds(c.received) implies eventually holds(c.done)) }\n\
     temporal Bounded using t over (c: M::Consumer) clock \"model-steps\" \
     on origin { always holds(c.received_count >= 0) }\n";

/// The component members of the composing unit.
pub(crate) const COMPONENTS: &str =
    "component Producer from P using M; component Consumer from Q using M; ";

/// FSpec TC-985 case 1's members.
pub(crate) const CASE_ONE_MEMBERS: &str = "guarantee Producer::Sends; guarantee Consumer::Done; \
     guarantee Producer::Counted; rely Consumer::Done on Producer::Counted; \
     depends Consumer::Done on Producer::Sends; supplies fair weak each M::Producer::send; ";

/// The two compiled dependencies a composing unit imports.
pub(crate) struct World<D> {
    pub(crate) producer: D,
    pub(crate) consumer: D,
}

impl<D> World<D> {
    /// The pair, each compiled by `dependency` from its library identity and
    /// clauses.
    pub(crate) fn of(dependency: impl Fn(&str, &str) -> D) -> Self {
        Self {
            producer: dependency("test/producer", PRODUCER),
            consumer: dependency("test/consumer", CONSUMER),
        }
    }
}

/// `compose Sys rule rule { COMPONENTS members }`.
pub(crate) fn declare(rule: &str, members: &str) -> String {
    format!("compose Sys rule {rule} {{ {COMPONENTS}{members}}}")
}

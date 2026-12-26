// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-owned projected-node admission.

use ix_trace_rs::implements;

/// The finite limits of one request's output owner.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct OutputAdmissionLimits {
    /// Maximum projected nodes one request admits, from `output.projected_nodes`.
    pub projected_nodes: u64,
}

/// Why the output owner refused a request.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OutputAdmissionFailure {
    /// The projected-node limit could not cover this request.
    ProjectedNodes {
        /// The output owner's projected-node limit.
        limit: u64,
        /// Projected nodes already admitted.
        consumed: u64,
        /// Projected nodes requested by the refused operation.
        requested: u64,
    },
}

/// One request-scoped projected-node owner.
///
/// Canonical and retained output bytes are reserved from the caller's
/// [`filament_exact::StorageBudget`] before growth and remain charged by the
/// storage lease for the request's lifetime.
#[derive(Debug, Eq, PartialEq)]
pub struct OutputAdmission {
    limits: OutputAdmissionLimits,
    projected_nodes: u64,
}

impl OutputAdmission {
    /// Start one output owner with the originating request's finite limits.
    #[must_use]
    pub const fn new(limits: OutputAdmissionLimits) -> Self {
        Self {
            limits,
            projected_nodes: 0,
        }
    }

    /// Admit projected nodes before visiting or retaining them.
    #[implements("FR-226-AC-13", "FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    pub fn admit_projected_nodes(&mut self, nodes: u64) -> Result<(), OutputAdmissionFailure> {
        let next = self.projected_nodes.checked_add(nodes).ok_or(
            OutputAdmissionFailure::ProjectedNodes {
                limit: self.limits.projected_nodes,
                consumed: self.projected_nodes,
                requested: nodes,
            })?;
        if next > self.limits.projected_nodes {
            return Err(OutputAdmissionFailure::ProjectedNodes {
                limit: self.limits.projected_nodes,
                consumed: self.projected_nodes,
                requested: nodes,
            });
        }
        self.projected_nodes = next;
        Ok(())
    }

    /// The projected nodes admitted so far.
    #[must_use]
    pub const fn projected_nodes(&self) -> u64 {
        self.projected_nodes
    }

    /// The originating request's projected-node ceiling.
    #[must_use]
    pub const fn projected_node_limit(&self) -> u64 {
        self.limits.projected_nodes
    }
}

#[cfg(test)]
mod tests {
    use super::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use ix_trace_rs::trace;

    /// Projected nodes have one finite request-scoped counter.
    #[test]
    #[trace("FSpec-FR-331-AC-87", "FSpec-FR-145-AC-15")]
    fn output_admission_charges_projected_nodes_before_visiting() {
        let mut owner = OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: 3,
        });
        owner
            .admit_projected_nodes(2)
            .expect("two projected nodes fit");
        assert_eq!(
            owner.admit_projected_nodes(2),
            Err(OutputAdmissionFailure::ProjectedNodes {
                limit: 3,
                consumed: 2,
                requested: 2,
            })
        );
        assert_eq!(owner.projected_nodes(), 2);
        assert_eq!(owner.projected_node_limit(), 3);
    }
}

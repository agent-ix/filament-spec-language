/- SPDX-License-Identifier: AGPL-3.0-or-later -/
prelude
import Init
import M_X6

namespace FslArtifact

theorem Pf_counterexample : M_X6.Bad_counterexample := by
  unfold M_X6.Bad_counterexample M_X6.allowed M_X6.property
  decide

end FslArtifact

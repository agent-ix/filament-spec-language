/- SPDX-License-Identifier: AGPL-3.0-or-later -/
prelude
import Init
import M_X6

namespace FslArtifact

theorem Pf_lasso : M_X6.Bad_lasso := by
  unfold M_X6.Bad_lasso M_X6.edge
  decide

end FslArtifact

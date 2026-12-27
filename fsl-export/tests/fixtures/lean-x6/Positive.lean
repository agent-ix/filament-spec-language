/- SPDX-License-Identifier: AGPL-3.0-or-later -/
prelude
import Init
import M_X6

namespace FslArtifact

theorem Pf_positive : M_X6.Ob_positive := by
  unfold M_X6.Ob_positive
  refine ⟨?_, by decide, by decide, by decide⟩
  intro tree
  induction tree with
  | leaf n => rfl
  | branch left right ihLeft ihRight =>
    simp [M_X6.mirror, M_X6.total, ihLeft, ihRight, Nat.add_comm]

end FslArtifact

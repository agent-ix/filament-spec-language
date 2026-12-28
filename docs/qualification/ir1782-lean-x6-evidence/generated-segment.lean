prelude
import Init
import M_X6

namespace FslArtifact
theorem Pf_segment : M_X6.Covers_segment := by
  unfold M_X6.Covers_segment
  constructor
  · decide
  · intro n member
    have positions : n = 0 ∨ n = 1 ∨ n = 2 := by
      simpa only [M_X6.segmentValues, List.mem_cons, List.not_mem_nil, or_false] using member
    rcases positions with hit | hit | hit
    · subst n
      exact (of_decide_eq_true rfl : (0 : Nat) < 3)
    · subst n
      exact (of_decide_eq_true rfl : (1 : Nat) < 3)
    · subst n
      exact (of_decide_eq_true rfl : (2 : Nat) < 3)

end FslArtifact

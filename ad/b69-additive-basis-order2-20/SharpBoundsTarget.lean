import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Order-2 additive basis of `{0, ..., 20}` of size `≤ C` (`C = 7`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ A : Finset ℕ, (∀ n ≤ 20, ∃ x ∈ A, ∃ y ∈ A, x + y = n) ∧ (A.card : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (7) := by
  let A : Finset ℕ := {0,1,2,5,8,9,10}
  refine ⟨A, ?_, ?_⟩
  · intro n hn
    interval_cases n
    · exact ⟨0,by decide,0,by decide,by decide⟩
    · exact ⟨0,by decide,1,by decide,by decide⟩
    · exact ⟨0,by decide,2,by decide,by decide⟩
    · exact ⟨1,by decide,2,by decide,by decide⟩
    · exact ⟨2,by decide,2,by decide,by decide⟩
    · exact ⟨0,by decide,5,by decide,by decide⟩
    · exact ⟨1,by decide,5,by decide,by decide⟩
    · exact ⟨2,by decide,5,by decide,by decide⟩
    · exact ⟨0,by decide,8,by decide,by decide⟩
    · exact ⟨0,by decide,9,by decide,by decide⟩
    · exact ⟨0,by decide,10,by decide,by decide⟩
    · exact ⟨1,by decide,10,by decide,by decide⟩
    · exact ⟨2,by decide,10,by decide,by decide⟩
    · exact ⟨5,by decide,8,by decide,by decide⟩
    · exact ⟨5,by decide,9,by decide,by decide⟩
    · exact ⟨5,by decide,10,by decide,by decide⟩
    · exact ⟨8,by decide,8,by decide,by decide⟩
    · exact ⟨8,by decide,9,by decide,by decide⟩
    · exact ⟨8,by decide,10,by decide,by decide⟩
    · exact ⟨9,by decide,10,by decide,by decide⟩
    · exact ⟨10,by decide,10,by decide,by decide⟩
  · have hc : A.card = 7 := by decide
    norm_num [hc]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

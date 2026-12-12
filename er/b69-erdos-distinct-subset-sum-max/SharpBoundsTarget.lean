import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.NormNum
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Intervals

namespace SharpBounds

/-- Conway–Guy distinct subset-sum witness of size `5` with max element `≤ 13` (`C = 13`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (A : Finset ℕ), A.card = 5 ∧ (∀ a ∈ A, 1 ≤ a ∧ a ≤ M) ∧
    (∀ S T : Finset ℕ, S ⊆ A → T ⊆ A → (∑ x ∈ S, x) = (∑ x ∈ T, x) → S = T) ∧
    (M : ℝ) ≤ C

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (13) := by
  let A : Finset ℕ := {3,6,11,12,13}
  refine ⟨13,A,by decide,?_,?_,by norm_num⟩
  · intro a ha
    simp only [A,Finset.mem_insert,Finset.mem_singleton] at ha
    omega
  · intro S T hS hT he
    have hc : (A.powerset.image (fun U => ∑ x ∈ U,x)).card = A.powerset.card := by decide
    exact Finset.card_image_iff.mp hc (Finset.mem_powerset.mpr hS) (Finset.mem_powerset.mpr hT) he

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

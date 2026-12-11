import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open Classical
namespace SharpBounds

/-- Maximum Gap Between Consecutive Squarefree Integers in [1, 500] ≤ C (`max{b - a : 1 <= a < b <= 500, Squarefree(a), Squarefree(b), no sqfree in (a,b)} <= C  (8 -> sharp 5)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a ∈ Finset.Icc 1 500, ∀ b ∈ Finset.Icc 1 500, a < b → Squarefree a → Squarefree b → (∀ m ∈ Finset.Icc (a + 1) (b - 1), ¬ Squarefree m) → ((b - a : ℕ) : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
private theorem small_gap_cover : ∀ i : Fin 500, ∃ j : Fin 5,
    Squarefree ((i:ℕ)+1+(j:ℕ)) := by decide +kernel
theorem target_bound : target_pred (5/1) := by
  intro a ha b hb hab _ _ hnone
  have ha' := Finset.mem_Icc.mp ha
  have hb' := Finset.mem_Icc.mp hb
  obtain ⟨j,hj⟩ := small_gap_cover ⟨a,by omega⟩
  change Squarefree (a+1+(j:ℕ)) at hj
  have hnat : b-a ≤ 5 := by
    by_contra! h
    exact hnone _ (Finset.mem_Icc.mpr ⟨by omega,by have := j.isLt; omega⟩) hj
  simpa only [div_one] using (show ((b-a:ℕ):ℝ) ≤ 5 by exact_mod_cast hnat)
end SharpBounds
#print axioms SharpBounds.target_bound

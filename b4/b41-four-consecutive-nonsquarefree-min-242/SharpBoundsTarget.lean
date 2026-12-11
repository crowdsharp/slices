import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open Classical
namespace SharpBounds

/-- Smallest Start m ≥ 1 of Four Consecutive Non-Squarefree Integers m, m+1, m+2, m+3 (m ≤ C) (`min{m >= 1 : forall j in {0,1,2,3}, not Squarefree(m + j)} <= C  (844 -> sharp 242)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ m : ℕ, 1 ≤ m ∧ (∀ j ∈ Finset.Icc 0 3, ¬ Squarefree (m + j)) ∧ (m : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private theorem excluded_by_square (n d : ℕ) (hd : 1 < d) (h : d*d ∣ n) : ¬ Squarefree n := by
  intro hs
  have := Nat.isUnit_iff.mp (hs d h)
  omega
private theorem triple_squares (n a b c : ℕ) (ha : 1<a) (hb : 1<b) (hc : 1<c)
    (h₁ : a*a ∣ n) (h₂ : b*b ∣ n+1) (h₃ : c*c ∣ n+2) :
    ¬ Squarefree n ∧ ¬ Squarefree (n+1) ∧ ¬ Squarefree (n+2) :=
  ⟨excluded_by_square _ _ ha h₁, excluded_by_square _ _ hb h₂, excluded_by_square _ _ hc h₃⟩
set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem every_earlier_start_has_squarefree : ∀ a : Fin 241, ∃ j : Fin 4,
    Squarefree ((a:ℕ)+1+(j:ℕ)) := by decide +kernel

theorem target_bound : target_pred (242/1) := by
  refine ⟨242,by decide,?_,by norm_num⟩
  intro j hj
  obtain ⟨_,hj'⟩ := Finset.mem_Icc.mp hj
  have h := triple_squares 242 11 3 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  interval_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2
  · exact excluded_by_square _ 7 (by decide) (by decide)
end SharpBounds
#print axioms SharpBounds.every_earlier_start_has_squarefree
#print axioms SharpBounds.target_bound

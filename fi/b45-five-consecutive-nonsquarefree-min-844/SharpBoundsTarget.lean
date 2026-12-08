import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open Classical
namespace SharpBounds

/-- Smallest Run of 5 Consecutive Non-Squarefree Integers (n, …, n + 4): n ≤ C (Exact 844) (`min{n >= 1 : forall j in {0,1,2,3,4}, not Squarefree(n + j)} <= C  (1000 -> sharp 844)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n ∈ Finset.Icc 1 1000, (∀ j ∈ Finset.Icc 0 4, ¬ Squarefree (n + j)) ∧ ((n : ℕ) : ℝ) ≤ C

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
theorem every_earlier_start_has_squarefree : ∀ a : Fin 843, ∃ j : Fin 5,
    Squarefree ((a:ℕ)+1+(j:ℕ)) := by decide +kernel

theorem target_bound : target_pred (844/1) := by
  refine ⟨844,Finset.mem_Icc.mpr ⟨by decide,by decide⟩,?_,by norm_num⟩
  intro j hj
  obtain ⟨_,hj'⟩ := Finset.mem_Icc.mp hj
  have h := triple_squares 844 2 13 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  interval_cases j
  · exact h.1
  · exact h.2.1
  · exact h.2.2
  · exact excluded_by_square _ 11 (by decide) (by decide)
  · exact excluded_by_square _ 2 (by decide) (by decide)
end SharpBounds
#print axioms SharpBounds.every_earlier_start_has_squarefree
#print axioms SharpBounds.target_bound

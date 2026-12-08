import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Real.Basic
import Mathlib.Tactic
open Classical
namespace SharpBounds

/-- Smallest Run of 3 Consecutive Non-Squarefree Integers (n, n + 1, n + 2): n ≤ C (Exact 48: 16·3, 7², 25·2) (`min{n >= 1 : not Squarefree(n) and not Squarefree(n+1) and not Squarefree(n+2)} <= C  (98 -> sharp 48)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n ∈ Finset.Icc 1 100, ¬ Squarefree n ∧ ¬ Squarefree (n + 1) ∧ ¬ Squarefree (n + 2) ∧ ((n : ℕ) : ℝ) ≤ C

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
theorem target_bound : target_pred (48/1) := by
  have h := triple_squares 48 2 7 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  exact ⟨48,by decide,h.1,h.2.1,h.2.2,by norm_num⟩
end SharpBounds
#print axioms SharpBounds.target_bound

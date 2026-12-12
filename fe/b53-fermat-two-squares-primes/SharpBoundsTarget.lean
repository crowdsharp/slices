import Mathlib.Data.Real.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Fermat's Two-Square Theorem:
    there exists `k ≤ C` (exact `2`) such that every prime `p ≡ 1 (mod 4)` is a sum of `k` squares. -/
def target_pred (C : ℝ) : Prop :=
  ∃ k : ℕ, (k : ℝ) ≤ C ∧ ∀ p : ℕ, Nat.Prime p → p % 4 = 1 →
    ∃ f : Fin k → ℕ, (∑ i : Fin k, (f i) ^ 2) = p

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (2) := by
  refine ⟨2, by norm_num, ?_⟩
  intro p hp h4
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,b,hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  refine ⟨fun i : Fin 2 => if i=0 then a else b, ?_⟩
  simpa [Fin.sum_univ_two] using hab

end SharpBounds

#print axioms SharpBounds.target_bound

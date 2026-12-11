import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.Primorial

open Classical

namespace SharpBounds

/-- Erdős's elementary primorial bound: `∏_{p ≤ n} p ≤ C^n` for all `n ≥ 1` (`C = 4`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n →
    ((∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, p) : ℝ) ≤ C ^ n

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (4) := by
  refine ⟨by norm_num,?_⟩
  intro n hn
  have he : (Finset.Icc 1 n).filter Nat.Prime =
      (Finset.range (n+1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc,Finset.mem_range]
    constructor
    · rintro ⟨⟨hp₁,hp₂⟩,hprime⟩
      exact ⟨by omega,hprime⟩
    · rintro ⟨hp₂,hprime⟩
      exact ⟨⟨hprime.one_lt.le,by omega⟩,hprime⟩
  rw [he, ← Nat.cast_prod]
  exact_mod_cast (primorial_le_four_pow n)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

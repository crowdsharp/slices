import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Reed–Muller Dimension dim RM(4, 51) -/
noncomputable def target_pred (C : ℝ) : Prop :=
  C ≤ (∑ i ∈ Finset.range (4 + 1), ((Nat.choose 51 i) : ℝ))

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (272052 : ℝ) := by
  have h : (∑ i ∈ Finset.range 5, Nat.choose 51 i) = 272052 := by
    simp only [Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  have hR : (∑ i ∈ Finset.range 5, (Nat.choose 51 i : ℝ)) = (272052 : ℝ) := by
    exact_mod_cast h
  unfold target_pred
  rw [hR]

end SharpBounds

#print axioms SharpBounds.target_bound

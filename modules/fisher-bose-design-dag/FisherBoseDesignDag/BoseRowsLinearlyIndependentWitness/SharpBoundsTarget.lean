import FisherBoseDesignDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace FisherBoseDesignDag.BoseRowsLinearlyIndependentWitness


theorem bose_rows_lin_indep_ok : FisherBoseDesignDag.Specs.BoseRowsLinearlyIndependentWitnessSpec := by
  classical
  intro v b lam M _ hbin hpos hp c hc
  let d (i : Fin v) : ℝ := ((∑ j : Fin b, M i j : ℕ) : ℝ) - (lam : ℝ)
  let s : ℝ := ∑ i : Fin v, c i
  let L : ℝ := lam
  have hd (i : Fin v) : 0 < d i := sub_pos.mpr (by exact_mod_cast hpos i)
  have hL : 0 ≤ L := Nat.cast_nonneg _
  have gram (i j : Fin v) : (∑ k : Fin b, (M i k : ℝ) * (M j k : ℝ)) =
      L + if i = j then d j else 0 := by
    by_cases hij : i = j
    · subst i
      simp only [ite_true, L, d, add_sub_cancel]
      push_cast
      apply Finset.sum_congr rfl
      intro k _
      rcases hbin j k with h | h <;> simp [h]
    · simp only [hij, ite_false, add_zero, L, ← Nat.cast_mul, ← Nat.cast_sum, hp i j hij]
  have hrel (j : Fin v) : L * s + d j * c j = 0 := by
    have h : (∑ i : Fin v, c i * ∑ k : Fin b, (M i k : ℝ) * (M j k : ℝ)) = 0 := by
      simp only [Finset.mul_sum, ← mul_assoc]
      rw [Finset.sum_comm]
      simp only [← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero]
    simp only [gram, mul_add, mul_ite, mul_zero, Finset.sum_add_distrib, ← Finset.sum_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
    change s * L + c j * d j = 0 at h
    simpa only [mul_comm] using h
  have hsq : (∑ j : Fin v, d j * (c j)^2) + L * s^2 = 0 := by
    have h : (∑ j : Fin v, c j * (L * s + d j * c j)) = 0 :=
      Finset.sum_eq_zero (fun j _ => by rw [hrel, mul_zero])
    calc
      _ = ∑ j : Fin v, (c j * (L * s) + d j * (c j)^2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
        change (∑ j : Fin v, d j * (c j)^2) + L * s^2 = s * (L * s) + _
        ring
      _ = _ := by
        rw [← h]
        apply Finset.sum_congr rfl
        intro j _
        ring
  have hterm (j : Fin v) : 0 ≤ d j * (c j)^2 := mul_nonneg (hd j).le (sq_nonneg _)
  have hsum : (∑ j : Fin v, d j * (c j)^2) = 0 :=
    le_antisymm (by linarith only [hsq, mul_nonneg hL (sq_nonneg s)])
      (Finset.sum_nonneg (fun j _ => hterm j))
  intro i
  have hi := Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hterm j) |>.mp hsum i (Finset.mem_univ i)
  exact (pow_eq_zero_iff (by decide : (2 : ℕ) ≠ 0)).mp ((mul_eq_zero.mp hi).resolve_left (hd i).ne')

end FisherBoseDesignDag.BoseRowsLinearlyIndependentWitness

import CountMinSketchDag.Specs
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

namespace CountMinSketchDag.StrictFiniteMarkovHalfRowsAdapter


theorem strict_markov_half_rows_ok : CountMinSketchDag.Specs.StrictFiniteMarkovHalfRowsAdapterSpec := by
  classical
  intro S B e F hB hF he hmoment
  let T := Finset.univ.filter (fun s : Fin S => 2 * F / (B : ℝ) < e s)
  have hBp : 0 < (B : ℝ) := by exact_mod_cast (show 0 < B by omega)
  change 2 * T.card ≤ S
  by_cases hzero : F = 0
  · have hnonpos : (∑ s : Fin S, e s) ≤ 0 := by
      apply (mul_le_mul_iff_right₀ hBp).mp
      simpa [hzero] using hmoment
    have hz := le_antisymm hnonpos (Finset.sum_nonneg fun s _ => he s)
    have hz' (s : Fin S) : e s = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => he s)).mp hz s (Finset.mem_univ _)
    simp [T, hzero, hz']
  · have hpos : 0 < F := lt_of_le_of_ne hF (Ne.symm hzero)
    have hc : (2 * (T.card : ℝ)) * F ≤ (S : ℝ) * F := calc
      _ = ∑ _s ∈ T, 2 * F := by simp [nsmul_eq_mul]; ring
      _ ≤ ∑ s ∈ T, (B : ℝ) * e s := Finset.sum_le_sum fun s hs => by
        simpa only [mul_comm (e s)] using ((div_lt_iff₀ hBp).mp (Finset.mem_filter.mp hs).2).le
      _ = (B : ℝ) * (∑ s ∈ T, e s) := (Finset.mul_sum ..).symm
      _ ≤ (B : ℝ) * (∑ s : Fin S, e s) := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun s _ _ => he s)) hBp.le
      _ ≤ _ := hmoment
    exact_mod_cast (mul_le_mul_iff_left₀ hpos).mp hc

end CountMinSketchDag.StrictFiniteMarkovHalfRowsAdapter

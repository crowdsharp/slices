import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Erdős–Rényi giant component fraction at `c = 2`: `∀ s ∈ (0, 1], s = 1 - exp(-2*s) → C ≤ s` (`C ≈ 0.796812`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ s : ℝ, 0 < s → s ≤ 1 → s = 1 - Real.exp (-2 * s) → C ≤ s

end SharpBounds

namespace SharpBounds

theorem target_bound : target_pred (79681213/100000000 : ℝ) := by
  intro s hs _ hfixed
  let c : ℝ := 79681213/100000000
  change c ≤ s
  have hc : 0 < c := by norm_num [c]
  have hc' : 0 < 1-c := by norm_num [c]
  have hf : Real.exp (-2*c) < 1-c := by
    have hsmall : 1/(1-c) < ∑ i ∈ Finset.range 21, (2*c)^i / i.factorial := by
      norm_num [c, Finset.sum_range_succ, Nat.factorial]
    have hbig := hsmall.trans_le (Real.sum_le_exp_of_nonneg (by positivity) 21)
    rw [show -2*c = -(2*c) by ring, Real.exp_neg, inv_eq_one_div]
    exact (div_lt_iff₀ (Real.exp_pos _)).2
      (by simpa only [mul_comm] using (div_lt_iff₀ hc').1 hbig)
  by_contra! hsc
  have hb : 0 < s/c := by positivity
  have ha : 0 ≤ 1-s/c := sub_nonneg.mpr ((div_le_one hc).2 hsc.le)
  have hweights : 1-s/c + s/c = 1 := by ring
  have harg : (1-s/c)*(0:ℝ) + s/c*(-2*c) = -2*s := by
    rw [mul_zero, zero_add]
    field_simp <;> ring
  have hconv := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-2*c)) ha hb.le hweights
  simp only [smul_eq_mul, harg, Real.exp_zero, mul_one] at hconv
  have hstep : 1-s/c + s/c*Real.exp (-2*c) < 1-s/c + s/c*(1-c) := by
    linarith only [mul_lt_mul_of_pos_left hf hb]
  have hupper := hconv.trans_lt hstep
  have hprod : s/c*c = s := div_mul_cancel₀ _ hc.ne'
  nlinarith only [hupper, hfixed, hprod]

end SharpBounds

#print axioms SharpBounds.target_bound

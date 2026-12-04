import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace TwinBrunSieve.Certificate77
open Real MeasureTheory Set
noncomputable def loss (u : ℝ) := 530377/100000 + (4920007/100)*Real.exp (-(u/5)) +
    (9161/100)*Real.exp (-(u/2))
noncomputable def shift (u : ℝ) := 975373/100000-loss u/u
noncomputable def density (C u : ℝ) := 16*C/(u*(u+shift u))

theorem shift_start {u : ℝ} (hu : 214/5 ≤ u) : (939/100:ℝ) < shift u := by
  have he : (5000:ℝ) ≤ Real.exp (u/5) := by
    have h := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 214/25) 18
    have hn : (5000:ℝ) ≤ ∑ i ∈ Finset.range 18, (214/25:ℝ)^i / i.factorial := by
      norm_num [Finset.sum_range_succ,Nat.factorial]
    exact (hn.trans h).trans (Real.exp_le_exp.mpr (by linarith))
  have he2 : (5000:ℝ) ≤ Real.exp (u/2) := he.trans (Real.exp_le_exp.mpr (by linarith))
  have h5 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5000) he
  have h2 := one_div_le_one_div_of_le (by norm_num : (0:ℝ)<5000) he2
  unfold shift loss
  simp only [Real.exp_neg, ← one_div]
  have hu0 : 0 < u := by linarith
  apply lt_sub_iff_add_lt.mpr
  rw [← lt_sub_iff_add_lt', div_lt_iff₀ hu0]
  linarith only [hu,h5,h2]

end TwinBrunSieve.Certificate77

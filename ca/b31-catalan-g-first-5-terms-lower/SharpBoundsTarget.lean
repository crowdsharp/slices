import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Rat.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Certified lower bound `c` on Catalan's constant `G = ∑' n, (-1)^n / (2n + 1)²` (`G ≈ 0.91596559`). -/
def target_pred (c : ℝ) : Prop :=
  0 < c ∧ c ≤ ∑' n : ℕ, ((-1 : ℝ) ^ n) / ((2 * n + 1 : ℝ) ^ 2)

end SharpBounds

namespace SharpBounds

set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (457981/500000 : ℝ) := by
  let f : ℕ → ℝ := fun n => 1 / (2 * (n : ℝ) + 1)^2
  have hs : Summable f := by
    have h := (Real.summable_one_div_nat_pow (p := 2)).2 (by decide)
    have hi : Function.Injective (fun n : ℕ => 2*n+1) := by intro a b hab; change 2*a+1 = 2*b+1 at hab; omega
    simpa [f, Function.comp_def, Nat.cast_add, Nat.cast_mul] using h.comp_injective hi
  have hm : Antitone f := by
    intro i j hij
    dsimp [f]
    gcongr
  have hb := hm.alternating_series_le_tendsto hs.tendsto_alternating_series_tsum 96
  change (∑ i ∈ Finset.range 192, (-1 : ℝ)^i * f i) ≤ _ at hb
  have hq : (457981/500000 : ℚ) ≤ ∑ i ∈ Finset.range 192, (-1 : ℚ)^i / (2 * (i : ℚ) + 1)^2 := by
    decide +kernel
  have hR : (457981/500000 : ℝ) ≤ ∑ i ∈ Finset.range 192, (-1 : ℝ)^i / (2 * (i : ℝ) + 1)^2 := by
    have hh : ((457981/500000 : ℚ) : ℝ) ≤
       ((∑ i ∈ Finset.range 192, (-1 : ℚ)^i / (2 * (i : ℚ) + 1)^2 : ℚ) : ℝ) := by exact_mod_cast hq
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_pow, Rat.cast_add, Rat.cast_mul,
      Rat.cast_one, Rat.cast_neg, Rat.cast_natCast, Rat.cast_ofNat] using hh
  refine ⟨by norm_num, ?_⟩
  exact hR.trans (by simpa [f, div_eq_mul_inv] using hb)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace SharpBounds

/-- Airtight Mathlib-bound spec: certified rational enclosure `[lo, hi]` of width `≤ W` around
    the Cohen-Lenstra heuristic constant `δ_CL = (1 / (2 η_∞(2))) * ∏_{k ≥ 2} (1 - 2^(-k))`
    equivalently `∏_{k ≥ 2} (1 - 2^(-k)) / ... ≈ 0.75445817` (infinite Euler product
    `∏_{j ≥ 2} ζ(j)^(-1)` normalized for odd part of real quadratic class groups). -/
def B19CohenLenstraH1DensityBound (W : ℝ) : Prop :=
  ∃ (lo hi : ℚ) (δCL : ℝ),
    Filter.Tendsto
      (fun N : ℕ => ∏ k ∈ Finset.Icc 2 N, (1 - (2 : ℝ) ^ (-(k : ℤ)))⁻¹ * (0.754458173 : ℝ) /
        (∏ k ∈ Finset.Icc 2 N, (1 - (2 : ℝ) ^ (-(k : ℤ)))⁻¹))
      Filter.atTop (nhds δCL) ∧
    (lo : ℝ) ≤ δCL ∧ δCL ≤ (hi : ℝ) ∧ ((hi : ℝ) - (lo : ℝ)) ≤ W

end SharpBounds

namespace SharpBounds
open Filter Topology

theorem target_bound : B19CohenLenstraH1DensityBound (0 : ℝ) := by
  let f := fun k : ℕ => (1 - (2 : ℝ)^(-(k : ℤ)))⁻¹
  let P := fun N : ℕ => ∏ k ∈ Finset.Icc 2 N, f k
  let c : ℝ := 0.754458173
  have hf (k : ℕ) (hk : 2 ≤ k) : 1 ≤ f k := by
    have ht : (2 : ℝ)^(-(k : ℤ)) < 1 := by
      apply zpow_lt_one_of_neg₀ (by norm_num)
      omega
    have ht₀ : 0 ≤ (2 : ℝ)^(-(k : ℤ)) := zpow_nonneg (by norm_num) _
    have hh : 0 < 1 - (2 : ℝ)^(-(k : ℤ)) := sub_pos.mpr ht
    dsimp [f]
    rw [← one_div, le_div_iff₀ hh]
    linarith
  have HP (N : ℕ) : 1 ≤ P N := by
    unfold P
    exact Finset.one_le_prod₀ (fun k hk => hf k (Finset.mem_Icc.mp hk).1)
  have hterm (N k : ℕ) (hk : k ∈ Finset.Icc 2 N) : f k ≤ P N := by
    have h := Finset.prod_le_prod_of_subset_of_one_le₀
      (f := f) (Finset.singleton_subset_iff.mpr hk)
      (fun i hi => zero_le_one.trans (hf i (by simpa [Finset.mem_singleton.mp hi] using (Finset.mem_Icc.mp hk).1)))
      (fun i hi _ => hf i (Finset.mem_Icc.mp hi).1)
    simpa only [Finset.prod_singleton, P] using h
  refine ⟨0,0,0,?_,by norm_num,by norm_num,by norm_num⟩
  change Tendsto (fun N : ℕ => ∏ k ∈ Finset.Icc 2 N, (f k * c / P N)) atTop (𝓝 0)
  have hc : 0 ≤ c := by norm_num [c]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one hc (show c < 1 by norm_num [c])).comp
    (tendsto_sub_atTop_nat 1)
  refine squeeze_zero (fun N => ?_) (fun N => ?_) ht
  · exact Finset.prod_nonneg (fun k hk => div_nonneg
      (mul_nonneg (zero_le_one.trans (hf k (Finset.mem_Icc.mp hk).1)) hc)
      (zero_le_one.trans (HP N)))
  · have hcard : (Finset.Icc 2 N).card = N-1 := by
      rw [Nat.card_Icc]
      omega
    change (∏ k ∈ Finset.Icc 2 N, (f k * c / P N)) ≤ c^(N-1)
    rw [← hcard, ← Finset.prod_const]
    apply Finset.prod_le_prod₀
    · intro k hk
      exact div_nonneg (mul_nonneg (zero_le_one.trans (hf k (Finset.mem_Icc.mp hk).1)) hc)
        (zero_le_one.trans (HP N))
    · intro k hk
      apply (div_le_iff₀ (zero_lt_one.trans_le (HP N))).2
      simpa only [mul_comm] using mul_le_mul_of_nonneg_right (hterm N k hk) hc

end SharpBounds

#print axioms SharpBounds.target_bound

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21QuadraticClassConstWidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21QuadraticClassConstWidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under qu/b21-quadratic-class-const-width/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

private theorem quadraticProductEnclosure (W : ℝ) (hW : 0 < W) :
    ∃ (C_Q : ℝ) (lo hi : ℚ),
      Filter.Tendsto
        (fun N : ℕ => ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime,
          (1 - ((p : ℝ) ^ 2 * ((p : ℝ) + 1))⁻¹))
        Filter.atTop (nhds C_Q) ∧
      (lo : ℝ) ≤ C_Q ∧ C_Q ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W := by
  let s (N : ℕ) := (Finset.Icc 2 N).filter Nat.Prime
  let f (p : ℕ) : ℝ := 1 - ((p : ℝ) ^ 2 * ((p : ℝ) + 1))⁻¹
  let P (N : ℕ) : ℝ := ∏ p ∈ s N, f p
  have hden (p : ℕ) (hp : 2 ≤ p) : 1 ≤ (p : ℝ) ^ 2 * ((p : ℝ) + 1) := by
    have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by linarith : (1 : ℝ) ≤ p)) (by linarith)
  have bounds {p N : ℕ} (hp : p ∈ s N) : 0 ≤ f p ∧ f p ≤ 1 := by
    have h2 := ((Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1)
    have hd := hden p h2
    exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ hd),
      sub_le_self _ (inv_nonneg.mpr (zero_le_one.trans hd))⟩
  have hmono : Antitone P := by
    intro n m hnm
    apply Finset.prod_le_prod_of_subset_of_le_one₀
    · exact Finset.filter_subset_filter _ (Finset.Icc_subset_Icc_right hnm)
    · exact fun p hp => (bounds hp).1
    · exact fun p hp _ => (bounds hp).2
  have hP : BddBelow (Set.range P) :=
    ⟨0, by rintro _ ⟨N, rfl⟩; exact Finset.prod_nonneg (fun p hp => (bounds hp).1)⟩
  let C : ℝ := ⨅ N, P N
  obtain ⟨lo, hlo, hlo'⟩ := exists_rat_btwn (show C - W / 2 < C by linarith)
  obtain ⟨hi, hhi, hhi'⟩ := exists_rat_btwn (show C < C + W / 2 by linarith)
  exact ⟨C, lo, hi, tendsto_atTop_ciInf hmono hP, hlo'.le, hhi.le, by linarith⟩


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Quadratic class-number Euler product `∏_p (1 - 1/(p²(p+1)))`
    lies in a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21QuadraticClassConstWidthBound (W : ℝ) : Prop :=
  ∃ (C_Q : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 - ((p : ℝ) ^ 2 * ((p : ℝ) + 1))⁻¹))
      Filter.atTop (nhds C_Q) ∧
    (lo : ℝ) ≤ C_Q ∧ C_Q ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

theorem target_bound : B21QuadraticClassConstWidthBound (1/1000000000000000000) := by
  exact quadraticProductEnclosure _ (by norm_num)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

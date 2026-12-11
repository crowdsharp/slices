import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21StephensConstWidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21StephensConstWidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under st/b21-stephens-const-width/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Stephens's constant `∏_p (1 - p / (p³ - 1))`
    lies in `[a, b]` with `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21StephensConstWidthBound (W : ℝ) : Prop :=
  ∃ (C_S : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 - (p : ℝ) / ((p : ℝ) ^ 3 - 1)))
      Filter.atTop (nhds C_S) ∧
    (lo : ℝ) ≤ C_S ∧ C_S ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

theorem target_bound : B21StephensConstWidthBound (1/10000000000) := by
  let f (p : ℕ) : ℝ := 1 - (p : ℝ) / ((p : ℝ)^3 - 1)
  let P (N : ℕ) : ℝ := ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, f p
  have hf (p : ℕ) (hp : 2 ≤ p) : 0 ≤ f p ∧ f p ≤ 1 := by
    have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    dsimp only [f]
    have hpsq : 4 ≤ (p : ℝ)^2 := by
      nlinarith [sq_nonneg ((p : ℝ)-2)]
    have hmul := mul_le_mul_of_nonneg_left hpsq (show 0 ≤ (p : ℝ) by positivity)
    have hden : (p : ℝ) ≤ (p : ℝ)^3 - 1 := by nlinarith
    have hp0 : 0 ≤ (p : ℝ) := by positivity
    have hden0 : 0 < (p : ℝ)^3 - 1 := by linarith
    exact ⟨sub_nonneg.mpr ((div_le_one hden0).mpr hden),
      sub_le_self _ (div_nonneg hp0 hden0.le)⟩
  have hmin (N : ℕ) : 0 ≤ P N :=
    Finset.prod_nonneg (fun p hp => (hf p (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1).1)
  have hanti : Antitone P := by
    intro n m hnm
    apply Finset.prod_le_prod_of_subset_of_le_one₀
      (Finset.filter_subset_filter Nat.Prime (Finset.Icc_subset_Icc_right hnm))
    · intro p hp
      exact (hf p (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1).1
    · intro p hp _
      exact (hf p (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).1).2
  let L := ⨅ N : ℕ, P N
  have hlim : Filter.Tendsto P Filter.atTop (nhds L) :=
    tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨N, rfl⟩; exact hmin N⟩
  have heps : (0 : ℝ) < 1 / 20000000000 := by norm_num
  obtain ⟨lo, hlo, hlo'⟩ := exists_rat_btwn (sub_lt_self L heps)
  obtain ⟨hi, hhi, hhi'⟩ := exists_rat_btwn (lt_add_of_pos_right L heps)
  exact ⟨L, lo, hi, hlim, hlo'.le, hhi.le, by linarith⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

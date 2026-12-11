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
   Locked Predicate: SharpBounds.B17ArtinConstWidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B17ArtinConstWidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ar/b17-artin-const-width/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: certified rational enclosure of width `≤ W` around
    Artin's primitive-root constant `C_Artin = ∏_p (1 - 1 / (p * (p - 1)))`. -/
def B17ArtinConstWidthBound (W : ℝ) : Prop :=
  ∃ (lo hi : ℚ) (C_artin : ℝ),
    Filter.Tendsto
      (fun N : ℕ => ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, (1 - 1 / ((p : ℝ) * ((p : ℝ) - 1))))
      Filter.atTop (nhds C_artin) ∧
    (lo : ℝ) ≤ C_artin ∧ C_artin ≤ (hi : ℝ) ∧ ((hi : ℝ) - (lo : ℝ)) ≤ W

theorem target_bound : B17ArtinConstWidthBound (1/1000000000000) := by
  let f (p : ℕ) : ℝ := 1 - 1 / ((p : ℝ) * ((p : ℝ)-1))
  let P (N : ℕ) : ℝ := ∏ p ∈ (Finset.Icc 2 N).filter Nat.Prime, f p
  have hf (p : ℕ) (hp : 2 ≤ p) : 0 ≤ f p ∧ f p ≤ 1 := by
    have hp' : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
    have h1 : (1 : ℝ) ≤ (p : ℝ) := by linarith
    have h2 : (1 : ℝ) ≤ (p : ℝ)-1 := by linarith
    have hden : 1 ≤ (p : ℝ)*((p : ℝ)-1) := one_le_mul_of_one_le_of_one_le h1 h2
    have hd : 0 < (p : ℝ)*((p : ℝ)-1) := zero_lt_one.trans_le hden
    dsimp only [f]
    simp only [one_div]
    exact ⟨sub_nonneg.mpr ((inv_le_one₀ hd).mpr hden),
      sub_le_self _ (inv_nonneg.mpr hd.le)⟩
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
  have heps : (0 : ℝ) < 1 / 2000000000000 := by norm_num
  obtain ⟨lo, hlo, hlo'⟩ := exists_rat_btwn (sub_lt_self L heps)
  obtain ⟨hi, hhi, hhi'⟩ := exists_rat_btwn (lt_add_of_pos_right L heps)
  exact ⟨lo, hi, L, hlim, hlo'.le, hhi.le, by linarith⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

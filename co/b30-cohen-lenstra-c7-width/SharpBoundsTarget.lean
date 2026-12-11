import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.MonotoneConvergence

namespace SharpBounds

/-- Certified rational interval enclosure `[lo, hi]` (`lo, hi : ℚ`) of width `≤ W` for `C₇ = ∏_{k ≥ 1} (1 - 7^{-k})`. -/
def target_pred (W : ℝ) : Prop :=
  0 < W ∧ ∃ (c7 : ℝ) (lo hi : ℚ),
    Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.Icc 1 N, (1 - ((7 : ℝ) ^ k)⁻¹)) Filter.atTop (nhds c7) ∧
    (lo : ℝ) ≤ c7 ∧ c7 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

end SharpBounds

namespace SharpBounds

private noncomputable def eulerPrefix (r : ℝ) (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 n, (1 - r ^ k)

private noncomputable def lowerPrefix (r : ℝ) (n : ℕ) : ℝ :=
  eulerPrefix r n * (1 - r ^ n)

private theorem prefix_zero (r : ℝ) : eulerPrefix r 0 = 1 := by simp [eulerPrefix]

private theorem prefix_succ (r : ℝ) (n : ℕ) :
    eulerPrefix r (n + 1) = eulerPrefix r n * (1 - r ^ (n + 1)) := by
  have hs : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  unfold eulerPrefix
  rw [hs, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega), mul_comm]

private theorem prefix_nonneg (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (n : ℕ) :
    0 ≤ eulerPrefix r n := by
  exact Finset.prod_nonneg fun k _ => sub_nonneg.mpr (pow_le_one₀ h0 h1)

private theorem prefix_antitone (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) :
    Antitone (eulerPrefix r) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [prefix_succ]
  exact mul_le_of_le_one_right (prefix_nonneg r h0 h1 n) (by linarith [pow_nonneg h0 (n + 1)])

private theorem lower_mono (r : ℝ) (h0 : 0 ≤ r) (hhalf : r ≤ 1 / 2) :
    Monotone (lowerPrefix r) := by
  apply monotone_nat_of_le_succ
  intro n
  unfold lowerPrefix
  rw [prefix_succ, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (prefix_nonneg r h0 (by linarith) n)
  rw [← pow_two]
  have hm : r ^ (n + 1) ≤ r ^ n / 2 := by
    rw [pow_succ]
    linarith [mul_le_mul_of_nonneg_left hhalf (pow_nonneg h0 n)]
  nlinarith [sq_nonneg (r ^ (n + 1))]

private theorem lower_le_prefix (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ 1) (t n : ℕ)
    (hhalf : r ≤ 1 / 2) : lowerPrefix r t ≤ eulerPrefix r n := by
  have bound (k : ℕ) : lowerPrefix r k ≤ eulerPrefix r k :=
    mul_le_of_le_one_right (prefix_nonneg r h0 h1 k) (by linarith [pow_nonneg h0 k])
  rcases le_total t n with h | h
  · exact (lower_mono r h0 hhalf h).trans (bound n)
  · exact (bound t).trans (prefix_antitone r h0 h1 h)

private theorem limit_bounds (r : ℝ) (h0 : 0 ≤ r) (hhalf : r ≤ 1 / 2) (n : ℕ) :
    ∃ c : ℝ, Filter.Tendsto (eulerPrefix r) Filter.atTop (nhds c) ∧
      lowerPrefix r n ≤ c ∧ c ≤ eulerPrefix r n := by
  have h1 : r ≤ 1 := by linarith
  have hb : BddBelow (Set.range (eulerPrefix r)) := ⟨0, by
    rintro x ⟨N, rfl⟩
    exact prefix_nonneg r h0 h1 N⟩
  refine ⟨⨅ i, eulerPrefix r i, tendsto_atTop_ciInf (prefix_antitone r h0 h1) hb, ?_, ciInf_le hb n⟩
  exact le_ciInf (fun N => lower_le_prefix r h0 h1 n N hhalf)

set_option maxHeartbeats 3200000 in
theorem target_bound : target_pred (1 / 1000000000000000000000000) := by
  have hlo : ((836795407089037871026729 / 1000000000000000000000000 : ℚ) : ℝ) ≤ lowerPrefix (1 / 7) 30 := by
    simp only [lowerPrefix, prefix_succ, prefix_zero]
    norm_num
  have hhi : eulerPrefix (1 / 7) 30 ≤ ((83679540708903787102673 / 100000000000000000000000 : ℚ) : ℝ) := by
    simp only [prefix_succ, prefix_zero]
    norm_num

  obtain ⟨c, hlim, hbot, htop⟩ := limit_bounds (1 / 7) (by norm_num) (by norm_num) 30
  refine ⟨by norm_num, c, (836795407089037871026729 / 1000000000000000000000000 : ℚ), (83679540708903787102673 / 100000000000000000000000 : ℚ), ?_, ?_, ?_, by norm_num⟩
  · convert hlim using 1
    funext N
    simp [eulerPrefix, one_div, inv_pow]
  · exact hlo.trans hbot
  · exact htop.trans hhi

end SharpBounds

#print axioms SharpBounds.target_bound

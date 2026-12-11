import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Binary Cohen–Lenstra / GL_∞(𝔽₂) Nonsingular Constant Prefix ∏_{k=1}^{16} (1 − 2^{-k}) ≤ C (`prod_{k=1}^{16} (1 - 2^{-k}) <= C  (3/10 -> sharp 0.2887925017...)`). -/
def target_pred (C : ℝ) : Prop :=
  ((Finset.Icc 1 16).prod (fun k => (1 : ℝ) - 1 / ((2 ^ k : ℕ) : ℝ))) ≤ C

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

theorem target_bound : target_pred (25157374981998228022475852722520640286875 / 87112285931760246646623899502532662132736) := by
  have h : eulerPrefix (1 / 2) 16 ≤ (25157374981998228022475852722520640286875 / 87112285931760246646623899502532662132736 : ℝ) := by
    simp only [prefix_succ, prefix_zero]
    norm_num
  simpa [target_pred, eulerPrefix, one_div, inv_pow] using h

end SharpBounds

#print axioms SharpBounds.target_bound

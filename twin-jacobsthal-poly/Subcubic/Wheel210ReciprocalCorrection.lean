import Subcubic.Wheel210LargePrime

/-! Exact finite telescoping for the difference between 1/(q-1) and 1/q. -/
namespace Subcubic.Wheel210
open scoped BigOperators

theorem reciprocal_pair_eq_sub {t : ℝ} (ht : 1 < t) :
    1/(t*(t-1)) = 1/(t-1)-1/t := by
  have ht0 : t ≠ 0 := by linarith
  have ht1 : t-1 ≠ 0 := by linarith
  field_simp
  <;> ring

theorem reciprocal_pair_interval_sum {m : ℕ} (hm : 1 < m) (k : ℕ) :
    (∑ n ∈ Finset.Ico m (m+k), (1:ℝ)/((n:ℝ)*(n-1))) =
      1/((m:ℝ)-1)-1/((m:ℝ)+k-1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (by omega : m ≤ m+k), ih]
    have hn : (1:ℝ) < (m+k:ℕ) := by exact_mod_cast (show 1 < m+k by omega)
    rw [reciprocal_pair_eq_sub hn]
    push_cast
    ring

theorem reciprocal_pair_finite_lt (s : Finset ℕ) {m : ℕ} (hm : 1 < m)
    (hs : ∀ n ∈ s, m ≤ n) :
    (∑ n ∈ s, (1:ℝ)/((n:ℝ)*(n-1))) < 1/((m:ℝ)-1) := by
  have hsub : s ⊆ Finset.Ico m (m+(s.sup id+1)) := by
    intro n hn
    have hu : n ≤ s.sup id := Finset.le_sup (f := id) hn
    exact Finset.mem_Ico.mpr ⟨hs n hn, by omega⟩
  have hsum : (∑ n ∈ s, (1:ℝ)/((n:ℝ)*(n-1))) ≤
      ∑ n ∈ Finset.Ico m (m+(s.sup id+1)), (1:ℝ)/((n:ℝ)*(n-1)) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro n hn hnot
    have hn1 : (1:ℝ) < n := by exact_mod_cast (show 1 < n from hm.trans_le (Finset.mem_Ico.mp hn).1)
    have hn0 : (0:ℝ) ≤ n-1 := by linarith
    positivity
  rw [reciprocal_pair_interval_sum hm] at hsum
  have hmR : (1:ℝ) < m := by exact_mod_cast hm
  have hp : 0 < (1:ℝ)/((m:ℝ)+(s.sup id+1:ℕ)-1) :=
    one_div_pos.mpr (by have hn : (0:ℝ) ≤ (s.sup id+1:ℕ) := Nat.cast_nonneg _; linarith)
  linarith

theorem large_prime_reciprocal_correction {W z : ℝ}
    (hW : 0 ≤ W) (hz : 100000 ≤ z) :
    (∑ q ∈ largePrimes W z, (1:ℝ)/((q:ℝ)*(q-1))) < 1/99999 := by
  have h := reciprocal_pair_finite_lt (largePrimes W z) (by norm_num : 1 < (100000:ℕ)) (by
    intro q hq
    exact_mod_cast hz.trans ((mem_largePrimes hW).mp hq).2.1)
  norm_num at h ⊢
  exact h

end Subcubic.Wheel210

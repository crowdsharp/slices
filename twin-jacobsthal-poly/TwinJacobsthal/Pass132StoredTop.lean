import TwinJacobsthal.Pass132PrimeMoment
import TwinJacobsthal.Pass131RealSeedPrecision

namespace TwinJacobsthal.Pass132
open Pass124 Pass128 Pass129 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3000000

theorem original_cutoff_selberg {z x : ℝ} (hz : Real.exp 6000 ≤ z)
    (hx : z^(63/4:ℝ) ≤ x) :
    (1/(selbergG2 (strictSievePrimes z) x : ℝ))/sieveV z ≤ 1+8/(10^12) := by
  have hq : Real.exp 6000 ≤ (⌈z⌉₊ : ℝ) := hz.trans (Nat.le_ceil z)
  have hq1 : 1 < (⌈z⌉₊ : ℝ) := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hm := Pass131.ceiling_power_margin hz (by norm_num : (0:ℝ) ≤ 125/8)
    (by norm_num : (0:ℝ) ≤ 1/8) (by norm_num : (125/8:ℝ) < 6000*(1/8))
  rw [show (125/8:ℝ)+1/8=63/4 by norm_num] at hm
  have h := strict_seed_from_arithmetic hq1 (by norm_num : (0:ℝ) ≤ 125/8)
    (hm.trans_le hx) (by norm_num : (1/(2^37):ℝ)<1) (arithmetic_tail_at_125_div_8 hq)
  rw [strict_primes_ceiling,sieveV_ceiling] at h
  exact h.trans (by norm_num)

theorem original_level_seed {z level : ℝ} (hz : Real.exp 6000 ≤ z)
    (hl : z^(63/2:ℝ) ≤ level) :
    ((strictSeed z level).upper.main : ℝ)/sieveV z ≤ 1+8/(10^12) := by
  have hz1 : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have he : (z^(63/4:ℝ))^2 = z^(63/2:ℝ) := by
    rw [← Real.rpow_natCast,← Real.rpow_mul (by linarith : 0 ≤ z)]
    norm_num
  have hs : z^(63/4:ℝ) ≤ Real.sqrt level := by
    apply (Real.le_sqrt (Real.rpow_nonneg (by linarith) _) (by
      exact (Real.rpow_nonneg (by linarith) _).trans hl)).mpr
    rwa [he]
  have hx : 1 < Real.sqrt level :=
    (Real.one_lt_rpow hz1 (by norm_num : (0:ℝ) < 63/4)).trans_le hs
  have hf : (strictSeed z level).upper.main =
      1/selbergG2 (strictSievePrimes z) (Real.sqrt level) := by
    unfold strictSeed
    simp only [reindex,seed_upper_formula,Finset.sort_toFinset,if_pos hx]
  rw [hf]
  push_cast
  exact original_cutoff_selberg hz hs

theorem original_level_selected_main (cap : BudgetCap) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {z : ℝ} (hs : ps.toFinset = strictSievePrimes z)
    (hz : Real.exp 6000 ≤ z) {level : ℝ} (hl : z^(63/2:ℝ) ≤ level) :
    ((iterate cap n ps hn h5 level).upper.main : ℝ)/sieveV z ≤ 1+8/(10^12) := by
  have hm := iterate_upper_main_antitone cap ps hn h5 level (Nat.zero_le n)
  change (iterate cap n ps hn h5 level).upper.main ≤ (seed ps hn h5 level).upper.main at hm
  rw [seed_main_same_support ps hn h5 hs level] at hm
  have hr : ((iterate cap n ps hn h5 level).upper.main : ℝ) ≤ (strictSeed z level).upper.main := by
    exact_mod_cast hm
  exact (div_le_div_of_nonneg_right hr (sieveV_pos z).le).trans (original_level_seed hz hl)

theorem original_level_selected_weights (cap : BudgetCap) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {z : ℝ} (hs : ps.toFinset = strictSievePrimes z)
    (hz : Real.exp 6000 ≤ z) {level : ℝ} (hl : z^(63/2:ℝ) ≤ level) :
    (sieveMain (strictSievePrimes z) (iterate cap n ps hn h5 level).upper.weights
      (fun p => 2/(p:ℚ)) : ℝ)/sieveV z ≤ 1+8/(10^12) := by
  have hm := (iterate cap n ps hn h5 level).upper.main_bound
  simp only [if_pos rfl,hs] at hm
  have hr : (sieveMain (strictSievePrimes z) (iterate cap n ps hn h5 level).upper.weights
      (fun p => 2/(p:ℚ)) : ℝ) ≤ (iterate cap n ps hn h5 level).upper.main := by exact_mod_cast hm
  exact (div_le_div_of_nonneg_right hr (sieveV_pos z).le).trans
    (original_level_selected_main cap n ps hn h5 hs hz hl)

theorem scaled_at_stored_top {i : ℕ} (hi : i = 32256 ∨ i = 32768) :
    (D:ℝ)*(1+8/(10^12)) ≤ (upper i : ℝ) := by
  rcases hi with rfl | rfl
  · rw [stored_top_upper.1]
    norm_num [D]
  · rw [stored_top_upper.2]
    norm_num [D]

theorem stored_top_seed_row {i : ℕ} (hi : i = 32256 ∨ i = 32768) {z : ℝ}
    (hz : Real.exp 6000 ≤ z) :
    scaledMain D z (strictSeed z (z^((i:ℝ)/1024))).upper.weights ≤ upper i := by
  have hz1 : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hl : z^(63/2:ℝ) ≤ z^((i:ℝ)/1024) := by
    apply Real.rpow_le_rpow_of_exponent_le hz1.le
    rcases hi with rfl | rfl <;> norm_num
  unfold scaledMain
  rw [strictSeed_upper_exact]
  exact (mul_le_mul_of_nonneg_left (original_level_seed hz hl) (Nat.cast_nonneg D)).trans
    (scaled_at_stored_top hi)

theorem stored_top_selected_row (cap : BudgetCap) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {z : ℝ} (hs : ps.toFinset = strictSievePrimes z)
    (hz : Real.exp 6000 ≤ z) {i : ℕ} (hi : i = 32256 ∨ i = 32768) :
    scaledMain D z (iterate cap n ps hn h5 (z^((i:ℝ)/1024))).upper.weights ≤ upper i := by
  have hz1 : 1 < z := by linarith [Real.add_one_le_exp (6000:ℝ)]
  have hl : z^(63/2:ℝ) ≤ z^((i:ℝ)/1024) := by
    apply Real.rpow_le_rpow_of_exponent_le hz1.le
    rcases hi with rfl | rfl <;> norm_num
  exact (mul_le_mul_of_nonneg_left (original_level_selected_weights cap n ps hn h5 hs hz hl)
    (Nat.cast_nonneg D)).trans (scaled_at_stored_top hi)

end
end TwinJacobsthal.Pass132

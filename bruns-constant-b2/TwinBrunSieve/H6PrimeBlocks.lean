import TwinBrunSieve.H6LocalMajorants
import TwinBrunSieve.FinitePrimeBlocks

namespace TwinBrunSieve
open scoped BigOperators
set_option maxHeartbeats 1000000

theorem h6RawLocalMajorant_antitone {a : ℝ} (ha : 2 < a) :
    AntitoneOn h6RawLocalMajorant (Set.Ici a) := by
  intro x hx y hy hxy
  change a ≤ x at hx
  change a ≤ y at hy
  have hx2 : 0 < x-2 := by linarith
  have hy2 : 0 < y-2 := by linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have hden : x-2 ≤ y-2 := by linarith
  have hc1 : 4/(y-2) ≤ 4/(x-2) := div_le_div_of_nonneg_left (by norm_num) hx2 hden
  have hc3 : 2/(y-2) ≤ 2/(x-2) := div_le_div_of_nonneg_left (by norm_num) hx2 hden
  have he (z : ℝ) (hz : z-2 ≠ 0) : (3*z+2)/(z-2) = 3+8/(z-2) := by
    field_simp
    ring
  have hc2 : (3*y+2)/(y-2) ≤ (3*x+2)/(x-2) := by
    rw [he y (ne_of_gt hy2),he x (ne_of_gt hx2)]
    exact add_le_add_left (div_le_div_of_nonneg_left (by norm_num) hx2 hden) 3
  unfold h6RawLocalMajorant
  exact add_le_add
    (add_le_add
      (mul_le_mul hc1 (Real.rpow_le_rpow_of_nonpos hx0 hxy (by norm_num))
        (Real.rpow_nonneg hy0.le _) (by positivity))
      (mul_le_mul hc2 (Real.rpow_le_rpow_of_nonpos hx0 hxy (by norm_num))
        (Real.rpow_nonneg hy0.le _) (by positivity)))
    (mul_le_mul hc3 (Real.rpow_le_rpow_of_nonpos hx0 hxy (by norm_num))
      (Real.rpow_nonneg hy0.le _) (by positivity))

theorem primeBlock_weight_le_card {f : ℝ → ℝ} {N M : ℕ}
    (hf : AntitoneOn f (Set.Ici (N : ℝ))) :
    (∑ p ∈ primeBlock N M, f p) ≤ ((primeBlock N M).card : ℝ)*f N := by
  calc
    _ ≤ ∑ p ∈ primeBlock N M, f N := by
      apply Finset.sum_le_sum
      intro p hp
      have hnp : (N : ℝ) ≤ p := by
        exact_mod_cast (mem_primeBlock.mp hp).1.le
      exact hf (by simp only [Set.mem_Ici,le_refl])
        (by simpa only [Set.mem_Ici] using hnp) hnp
    _ = _ := by simp

theorem h6PrimeBlock_excess_le_card {N M : ℕ} (hN : 4 ≤ N) :
    (∑ p ∈ primeBlock N M, h6LocalExcess p) ≤
      ((primeBlock N M).card : ℝ)*h6RawLocalMajorant N := by
  have he : (∑ p ∈ primeBlock N M, h6LocalExcess p) =
      ∑ p ∈ primeBlock N M, h6RawLocalMajorant p := by
    apply Finset.sum_congr rfl
    intro p hp
    have hm := mem_primeBlock.mp hp
    exact h6LocalExcess_eq_raw hm.2.2 (by omega)
  rw [he]
  apply primeBlock_weight_le_card
  apply h6RawLocalMajorant_antitone
  have h : 2 < N := by omega
  exact_mod_cast h

theorem h6PrimeBlock_excess_of_count {N M : ℕ} {C : ℝ} (hN : 4 ≤ N)
    (hC : ((primeBlock N M).card : ℝ) ≤ C) :
    (∑ p ∈ primeBlock N M, h6LocalExcess p) ≤ C*h6RawLocalMajorant N := by
  apply (h6PrimeBlock_excess_le_card hN).trans
  apply mul_le_mul_of_nonneg_right hC
  apply h6RawLocalMajorant_nonneg
  have h : 2 < N := by omega
  exact_mod_cast h

end TwinBrunSieve

import BrunTitchmarsh.Wheel210ProductTail
import BrunTitchmarsh.EulerProductCertificate

/-! Finite tail sums and products, with fully rational numerical bounds. -/
namespace BrunTitchmarsh
open Finset

theorem finite_tail_sum_le {g : ℕ → ℝ} (hg : Summable g) (hg0 : ∀ n, 0 ≤ g n)
    {N : ℕ} (s : Finset ℕ) (hs : ∀ n ∈ s, N ≤ n) :
    (∑ n ∈ s, g n) ≤ ∑' k : ℕ, g (k + N) := by
  have hinj : Set.InjOn (fun n : ℕ => n - N) s := by
    intro a ha b hb h
    change a - N = b - N at h
    have hNa := hs a ha
    have hNb := hs b hb
    omega
  have heq : (∑ n ∈ s, g n) = ∑ k ∈ s.image (fun n => n - N), g (k + N) := by
    rw [sum_image hinj]
    exact sum_congr rfl (fun n hn => by rw [Nat.sub_add_cancel (hs n hn)])
  rw [heq]
  exact (hg.comp_injective (i := fun k : ℕ => k + N)
    (fun _ _ h => Nat.add_right_cancel h)).sum_le_tsum _ (fun _ _ => hg0 _)

theorem wheel210_finite_tail_increment (s : Finset ℕ)
    (hs : ∀ n ∈ s, 2100 < n ∧ n.Coprime 210) :
    (∑ n ∈ s, 2 / (((n : ℝ) - 1) * (Real.sqrt n - 1))) ≤ (4 / 175 : ℝ) := by
  let g : ℕ → ℝ := fun n => (unitIndicator 210 n : ℝ) / ((n : ℝ) * Real.sqrt n)
  have ht := finite_tail_sum_le (indicator_div_mul_sqrt_summable 210)
    (fun n => div_nonneg (by exact_mod_cast indicator_nonneg 210 n) (by positivity))
    s (N := 2101) (fun n hn => by have := (hs n hn).1; omega)
  have hsum : (∑ n ∈ s, g n) ≤ 8 / 735 := ht.trans wheel210_three_halves_tail
  calc
    _ ≤ ∑ n ∈ s, (21 / 10 : ℝ) * g n := by
      apply sum_le_sum
      intro n hn
      have h := convolution_local_factor_le_21_10 (hs n hn).1
      dsimp [g]
      rw [unitIndicator, if_pos (hs n hn).2]
      norm_num only [Int.cast_one]
      convert h using 1; ring
    _ = (21 / 10 : ℝ) * ∑ n ∈ s, g n := (mul_sum _ _ _).symm
    _ ≤ (21 / 10 : ℝ) * (8 / 735) := mul_le_mul_of_nonneg_left hsum (by norm_num)
    _ = _ := by norm_num

theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
  rw [Real.exp_neg, mul_inv_cancel₀ (Real.exp_ne_zero x)] at h
  apply (le_div_iff₀ (sub_pos.mpr hx)).mpr
  nlinarith

theorem wheel210_finite_tail_product (s : Finset ℕ)
    (hs : ∀ n ∈ s, 2100 < n ∧ n.Coprime 210) :
    (∏ n ∈ s, halfEulerFactor n) ≤ (175 / 171 : ℝ) := by
  calc
    _ ≤ ∏ n ∈ s, Real.exp (2 / (((n : ℝ) - 1) * (Real.sqrt n - 1))) := by
      apply Finset.prod_le_prod₀
      · intro n hn
        exact le_trans zero_le_one (halfEulerFactor_ge_one (by have := (hs n hn).1; omega))
      · intro n _
        dsimp [halfEulerFactor]
        linarith [Real.add_one_le_exp (2 / (((n : ℝ) - 1) * (Real.sqrt n - 1)))]
    _ = Real.exp (∑ n ∈ s, 2 / (((n : ℝ) - 1) * (Real.sqrt n - 1))) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (4 / 175) := Real.exp_le_exp.mpr (wheel210_finite_tail_increment s hs)
    _ ≤ _ := by convert exp_le_inv_one_sub (by norm_num : (4 / 175 : ℝ) < 1) using 1; norm_num

end BrunTitchmarsh

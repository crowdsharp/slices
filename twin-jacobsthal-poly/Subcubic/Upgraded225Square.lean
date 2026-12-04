import Subcubic.SquareContainment
import Subcubic.Upgraded225Micro

/-! Root-sensitive square containment closes the beta=9/4 interval from
106 to the start of the exact semiprime ladder. -/
namespace Subcubic.Upgraded225

theorem square_root_base : (180 : ℝ) < (106 : ℝ)^(9/8 : ℝ) := by
  apply lt_fractional_power_of_power_lt (m := 9) (n := 8) (by norm_num) (by norm_num)
  norm_num

theorem square_width_base : (145/81 : ℝ) < (106 : ℝ)^(1/8 : ℝ) := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using
    (lt_fractional_power_of_power_lt (u := (106 : ℝ)) (p := (145/81 : ℝ))
      (m := 1) (n := 8) (by norm_num) (by norm_num) (by norm_num))

theorem square_upper_certificate :
    (2026533621420 : ℝ)^(9/8 : ℝ) < (70000000000000 : ℝ)-1 := by
  apply fractional_power_lt_of_power_lt (m := 9) (n := 8)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num

theorem square_width {x : ℝ} (hx : 106 ≤ x) :
    4*x^((9/4 : ℝ)/2)+5 < (9/4 : ℝ)*x^((9/4 : ℝ)-1) := by
  have hxp : 0 < x := by linarith
  have hroot := square_root_base.trans_le
    (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 106) hx (by norm_num : (0 : ℝ) ≤ 9/8))
  have hdelta := square_width_base.trans_le
    (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 106) hx (by norm_num : (0 : ℝ) ≤ 1/8))
  have hd : (145/36 : ℝ) < (9/4 : ℝ)*x^(1/8 : ℝ) := by linarith only [hdelta]
  have hm := mul_lt_mul_of_pos_right hd (Real.rpow_pos_of_pos hxp (9/8 : ℝ))
  have he : x^(1/8 : ℝ)*x^(9/8 : ℝ) = x^(5/4 : ℝ) := by
    rw [← Real.rpow_add hxp]
    norm_num
  rw [mul_assoc, he] at hm
  norm_num at hroot hm ⊢
  linarith only [hm,hroot]

theorem square_containment {x : ℝ} (hx : 106 ≤ x) (hhi : x ≤ 2026533621420) :
    ∃ m : ℕ, 181 ≤ m ∧ m < 70000000000000 ∧ ContainsSquareInterval (9/4) x m := by
  have hxp : 0 < x := by linarith
  have hroot := square_root_base.trans_le
    (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 106) hx (by norm_num : (0 : ℝ) ≤ 9/8))
  have hmax := (Real.rpow_le_rpow hxp.le hhi
    (by norm_num : (0 : ℝ) ≤ 9/8)).trans_lt square_upper_certificate
  let m := ⌊x^(9/8 : ℝ)⌋₊+1
  refine ⟨m, ?_, ?_, ?_⟩
  · have h := Nat.lt_floor_add_one (x^(9/8 : ℝ))
    have : (180 : ℝ) < (m : ℝ) := by dsimp [m]; push_cast; linarith only [hroot,h]
    exact_mod_cast this
  · have h := Nat.floor_le (Real.rpow_nonneg hxp.le (9/8 : ℝ))
    have : (m : ℝ) < 70000000000000 := by dsimp [m]; push_cast; linarith only [hmax,h]
    exact_mod_cast this
  · simpa only [m, show (9/4 : ℝ)/2 = 9/8 by norm_num] using square_containment_of_width hxp (by norm_num : (1 : ℝ) < 9/4) (square_width hx)

theorem square_prime (hleg : FiniteLegendreInput 70000000000000)
    {x : ℝ} (hx : 106 ≤ x) (hhi : x ≤ 2026533621420) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ InPowerInterval (9/4) x p := by
  obtain ⟨m,hm,hmM,hcontain⟩ := square_containment hx hhi
  exact odd_prime_of_square_containment hleg (by omega) hmM hcontain

theorem finite_prime (hleg : FiniteLegendreInput 70000000000000)
    {x : ℝ} (hx : 1 ≤ x) (hhi : x ≤ 2026533621420) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ InPowerInterval (9/4) x p := by
  by_cases h : x ≤ 106
  · exact micro_prime hx h
  · exact square_prime hleg (le_of_not_ge h) hhi

theorem finite_P2 (hleg : FiniteLegendreInput 70000000000000)
    {x : ℝ} (hx : 1 ≤ x) (hhi : x ≤ 2026533621420) :
    ∃ a : ℕ, InPowerInterval (9/4) x a ∧ OddSquarefreeAlmostPrime 2 a := by
  obtain ⟨p, hp, ho, hm⟩ := finite_prime hleg hx hhi
  exact ⟨p, hm, odd_prime_is_odd_squarefree_almost_prime hp ho⟩

end Subcubic.Upgraded225

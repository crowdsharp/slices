import Subcubic.PowerIntervals
import Subcubic.MicroBridge
import Mathlib.Algebra.Order.Floor

/-! Lemma 2.3: containment of an entire interval between consecutive squares.
Only the final prime-existence corollaries use an explicit external computation. -/
namespace Subcubic

def FiniteLegendreInput (M : ℕ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → m < M → ∃ p : ℕ, p.Prime ∧ m^2 < p ∧ p < (m+1)^2

def ContainsSquareInterval (β x : ℝ) (m : ℕ) : Prop :=
  x^β < (m : ℝ)^2 ∧ ((m : ℝ)+1)^2 < (x+1)^β-1

theorem power_increment_strict {x β : ℝ} (hx : 0 < x) (hβ : 1 < β) :
    x^β+β*x^(β-1) < (x+1)^β := by
  have hb := one_add_mul_self_lt_rpow_one_add
    (by linarith [inv_pos.mpr hx] : (-1 : ℝ) ≤ x⁻¹) (inv_ne_zero hx.ne') hβ
  have hm := mul_lt_mul_of_pos_left hb (Real.rpow_pos_of_pos hx β)
  rw [← Real.mul_rpow hx.le (by positivity : 0 ≤ 1+x⁻¹),
    show x*(1+x⁻¹) = x+1 by field_simp] at hm
  have he : x^β*x⁻¹ = x^(β-1) := by
    rw [Real.rpow_sub hx, Real.rpow_one, div_eq_mul_inv]
  have hid : x^β*(1+β*x⁻¹) = x^β+β*x^(β-1) := by
    rw [← he]
    ring
  rwa [hid] at hm

theorem half_power_sq {x β : ℝ} (hx : 0 ≤ x) : (x^(β/2))^2 = x^β := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  congr 1
  ring

theorem square_containment_of_width {x β : ℝ} (hx : 0 < x) (hβ : 1 < β)
    (hwidth : 4*x^(β/2)+5 < β*x^(β-1)) :
    ContainsSquareInterval β x (⌊x^(β/2)⌋₊+1) := by
  let y := x^(β/2)
  have hy : 0 ≤ y := Real.rpow_nonneg hx.le _
  have hlo := Nat.lt_floor_add_one y
  have hhi := Nat.floor_le hy
  have hs : y^2 = x^β := half_power_sq hx.le
  have hinc := power_increment_strict hx hβ
  dsimp [ContainsSquareInterval]
  push_cast
  constructor
  · nlinarith
  · change 4*y+5 < β*x^(β-1) at hwidth
    nlinarith

theorem width_of_half_power_bounds {x β : ℝ} (hx : 0 < x)
    (hroot : 20 < x^(β/2)) (hdelta : 17/4 < β*x^(β/2-1)) :
    4*x^(β/2)+5 < β*x^(β-1) := by
  have hmul := mul_lt_mul_of_pos_right hdelta (Real.rpow_pos_of_pos hx (β/2))
  have he : x^(β/2-1)*x^(β/2) = x^(β-1) := by
    rw [← Real.rpow_add hx]
    congr 1
    ring
  rw [mul_assoc, he] at hmul
  nlinarith

theorem square_containment_bounded {x β : ℝ} {M : ℕ}
    (hx : 0 < x) (hβ : 1 < β) (hroot : 21 < x^(β/2))
    (hdelta : 17/4 < β*x^(β/2-1)) (hmax : x^(β/2) < M-1) :
    ∃ m : ℕ, 22 ≤ m ∧ m < M ∧ ContainsSquareInterval β x m := by
  let m := ⌊x^(β/2)⌋₊+1
  refine ⟨m, ?_, ?_, square_containment_of_width hx hβ
    (width_of_half_power_bounds hx (by linarith) hdelta)⟩
  · have h := Nat.lt_floor_add_one (x^(β/2))
    have : (21 : ℝ) < (m : ℝ) := by simpa [m] using hroot.trans h
    exact_mod_cast this
  · have h := Nat.floor_le (Real.rpow_nonneg hx.le (β/2))
    have : (m : ℝ) < M := by dsimp [m]; push_cast; linarith
    exact_mod_cast this

theorem primary_square_root_base : (21 : ℝ) < (12 : ℝ)^((247 : ℝ)/200) := by
  apply lt_fractional_power_of_power_lt (m := 247) (n := 200) (by norm_num) (by norm_num)
  norm_num

theorem primary_square_width_base : (425/247 : ℝ) < (12 : ℝ)^((47 : ℝ)/200) := by
  apply lt_fractional_power_of_power_lt (m := 47) (n := 200) (by norm_num) (by norm_num)
  norm_num

theorem primary_square_upper_certificate :
    (162407357623 : ℝ)^((247 : ℝ)/200) < (70000000000000 : ℝ)-1 := by
  apply fractional_power_lt_of_power_lt (m := 247) (n := 200)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num

theorem backup_square_root_base : (21 : ℝ) < (12 : ℝ)^((31 : ℝ)/25) := by
  apply lt_fractional_power_of_power_lt (m := 31) (n := 25) (by norm_num) (by norm_num)
  norm_num

theorem backup_square_width_base : (425/248 : ℝ) < (12 : ℝ)^((6 : ℝ)/25) := by
  apply lt_fractional_power_of_power_lt (m := 6) (n := 25) (by norm_num) (by norm_num)
  norm_num

theorem backup_square_upper_certificate :
    (146353005283 : ℝ)^((31 : ℝ)/25) < (70000000000000 : ℝ)-1 := by
  apply fractional_power_lt_of_power_lt (m := 31) (n := 25)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num

theorem primary_square_containment {x : ℝ} (hx : 12 ≤ x) (hhi : x ≤ 162407357623) :
    ∃ m : ℕ, 22 ≤ m ∧ m < 70000000000000 ∧ ContainsSquareInterval (247/100) x m := by
  have hroot := primary_square_root_base.trans_le
    (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 12) hx (by norm_num : (0 : ℝ) ≤ 247/200))
  have hdelta := primary_square_width_base.trans_le
    (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 12) hx (by norm_num : (0 : ℝ) ≤ 47/200))
  have hmax := (Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ x) hhi
    (by norm_num : (0 : ℝ) ≤ 247/200)).trans_lt primary_square_upper_certificate
  apply square_containment_bounded (by linarith) (by norm_num)
  · norm_num at hroot ⊢
    exact hroot
  · norm_num
    linarith
  · norm_num at hmax ⊢
    exact hmax

theorem backup_square_containment {x : ℝ} (hx : 12 ≤ x) (hhi : x ≤ 146353005283) :
    ∃ m : ℕ, 22 ≤ m ∧ m < 70000000000000 ∧ ContainsSquareInterval (62/25) x m := by
  have hroot := backup_square_root_base.trans_le
    (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 12) hx (by norm_num : (0 : ℝ) ≤ 31/25))
  have hdelta := backup_square_width_base.trans_le
    (Real.rpow_le_rpow (by norm_num : (0 : ℝ) ≤ 12) hx (by norm_num : (0 : ℝ) ≤ 6/25))
  have hmax := (Real.rpow_le_rpow (by linarith : (0 : ℝ) ≤ x) hhi
    (by norm_num : (0 : ℝ) ≤ 31/25)).trans_lt backup_square_upper_certificate
  apply square_containment_bounded (by linarith) (by norm_num)
  · norm_num at hroot ⊢
    exact hroot
  · norm_num
    linarith
  · norm_num at hmax ⊢
    exact hmax

theorem odd_prime_of_square_containment {β x : ℝ} {m M : ℕ}
    (hleg : FiniteLegendreInput M) (hm : 2 ≤ m) (hmM : m < M)
    (hcontain : ContainsSquareInterval β x m) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ InPowerInterval β x p := by
  obtain ⟨p,hp,hlo,hhi⟩ := hleg m (by omega) hmM
  have hodd := hp.odd_of_ne_two (by nlinarith : p ≠ 2)
  refine ⟨p,hp,hodd, hcontain.1.trans ?_, ?_⟩
  · exact_mod_cast hlo
  · have : (p : ℝ) < ((m : ℝ)+1)^2 := by exact_mod_cast hhi
    exact this.trans hcontain.2

theorem primary_square_prime (hleg : FiniteLegendreInput 70000000000000)
    {x : ℝ} (hx : 12 ≤ x) (hhi : x ≤ 162407357623) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ InPowerInterval (247/100) x p := by
  obtain ⟨m,hm,hmM,hcontain⟩ := primary_square_containment hx hhi
  exact odd_prime_of_square_containment hleg (by omega) hmM hcontain

theorem backup_square_prime (hleg : FiniteLegendreInput 70000000000000)
    {x : ℝ} (hx : 12 ≤ x) (hhi : x ≤ 146353005283) :
    ∃ p : ℕ, p.Prime ∧ Odd p ∧ InPowerInterval (62/25) x p := by
  obtain ⟨m,hm,hmM,hcontain⟩ := backup_square_containment hx hhi
  exact odd_prime_of_square_containment hleg (by omega) hmM hcontain

end Subcubic

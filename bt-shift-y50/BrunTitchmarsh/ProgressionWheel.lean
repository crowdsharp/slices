import BrunTitchmarsh.AffineCRTCounting
import BrunTitchmarsh.SelbergEta
import Mathlib.Data.Nat.Squarefree

/-! The manuscript's coprime progression wheel and its modulus. -/
namespace BrunTitchmarsh
open Finset

def progressionWheel (k : ℕ) : ℕ := 210 / Nat.gcd 210 k

def progressionModulus (k : ℕ) : ℕ := Nat.lcm k 210

theorem progressionWheel_dvd (k : ℕ) : progressionWheel k ∣ 210 :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left 210 k)

theorem progressionWheel_pos (k : ℕ) : 0 < progressionWheel k :=
  Nat.pos_of_dvd_of_pos (progressionWheel_dvd k) (by norm_num)

theorem squarefree_210 : Squarefree (210 : ℕ) := by
  have h2 : Nat.Prime 2 := by decide
  have h3 : Nat.Prime 3 := by decide
  have h5 : Nat.Prime 5 := by decide
  have h7 : Nat.Prime 7 := by decide
  have h6 : Squarefree (6 : ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).mpr ⟨h2.squarefree,h3.squarefree⟩
  have h30 : Squarefree (30 : ℕ) :=
    (Nat.squarefree_mul (by decide : Nat.Coprime 6 5)).mpr ⟨h6,h5.squarefree⟩
  exact (Nat.squarefree_mul (by decide : Nat.Coprime 30 7)).mpr ⟨h30,h7.squarefree⟩

theorem progressionWheel_squarefree (k : ℕ) : Squarefree (progressionWheel k) :=
  squarefree_210.squarefree_of_dvd (progressionWheel_dvd k)

theorem progressionWheel_coprime {k : ℕ} (hk : 0 < k) : (progressionWheel k).Coprime k :=
  Nat.coprime_div_gcd_of_squarefree squarefree_210 hk.ne'

theorem progressionModulus_pos {k : ℕ} (hk : 0 < k) : 0 < progressionModulus k :=
  Nat.lcm_pos hk (by norm_num)

theorem dvd_progressionModulus (k : ℕ) : 210 ∣ progressionModulus k :=
  Nat.dvd_lcm_right k 210

theorem progressionModulus_eq (k : ℕ) : progressionModulus k = k * progressionWheel k := by
  unfold progressionModulus progressionWheel
  rw [Nat.lcm, Nat.gcd_comm]
  exact Nat.mul_div_assoc k (Nat.gcd_dvd_left 210 k)

theorem progression_modulus_coprime_iff (k L : ℕ) :
    L.Coprime (progressionModulus k) ↔ L.Coprime (k * progressionWheel k) := by
  rw [progressionModulus_eq]

theorem progressionWheel_count_exact {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (hcop : L.Coprime (progressionModulus k)) (a : ℤ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ((progressionWheelMultiples (progressionWheel k) k L a x y).card : ℝ) =
      density (progressionWheel k)*y/((k : ℝ)*L) +
        progressionWheelError (progressionWheel k) k L a x y ∧
      |progressionWheelError (progressionWheel k) k L a x y| <
        wheelRhoReal (progressionWheel k) :=
  progression_multiple_exact hk (progressionWheel_pos k) hL (progressionWheel_coprime hk)
    ((progression_modulus_coprime_iff k L).mp hcop) a x hy

theorem progressionWheel_count_error_210 {k L : ℕ} (hk : 0 < k) (hL : 0 < L)
    (hcop : L.Coprime (progressionModulus k)) (a : ℤ) (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    |progressionWheelError (progressionWheel k) k L a x y| < (106 : ℝ)/35 :=
  progression_multiple_discrepancy_210 hk (progressionWheel_pos k) hL (progressionWheel_coprime hk)
    ((progression_modulus_coprime_iff k L).mp hcop) (progressionWheel_dvd k) a x hy

theorem progressionModulus_eta_lower {k : ℕ} (hk : 0 < k) :
    selbergEta 210 ≤ selbergEta (progressionModulus k) := selbergEta_lcm_210 hk

end BrunTitchmarsh

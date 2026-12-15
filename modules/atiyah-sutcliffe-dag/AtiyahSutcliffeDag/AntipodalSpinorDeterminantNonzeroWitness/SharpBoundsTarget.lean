import AtiyahSutcliffeDag.Specs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

open scoped Classical
open AtiyahSutcliffeDag.Specs

namespace AtiyahSutcliffeDag.AntipodalSpinorDeterminantNonzeroWitness


theorem antipodal_spinor_det_ne0_ok : AtiyahSutcliffeDag.Specs.AntipodalSpinorDeterminantNonzeroWitnessSpec := by
  intro d hd
  dsimp only
  let r := Real.sqrt (d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2)
  have hnorm : 0 ≤ d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 :=
    add_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (sq_nonneg _)
  have hr2 : r ^ 2 = d 0 ^ 2 + d 1 ^ 2 + d 2 ^ 2 := Real.sq_sqrt hnorm
  have hr : 0 < r := by
    apply Real.sqrt_pos.2
    obtain ⟨a, ha⟩ := hd
    fin_cases a
    · change d 0 ≠ 0 at ha
      nlinarith only [sq_pos_of_ne_zero ha, sq_nonneg (d 1), sq_nonneg (d 2)]
    · change d 1 ≠ 0 at ha
      nlinarith only [sq_nonneg (d 0), sq_pos_of_ne_zero ha, sq_nonneg (d 2)]
    · change d 2 ≠ 0 at ha
      nlinarith only [sq_nonneg (d 0), sq_nonneg (d 1), sq_pos_of_ne_zero ha]
  have hneg : Real.sqrt ((-d 0) ^ 2 + (-d 1) ^ 2 + (-d 2) ^ 2) = r := by
    simp [r]
  unfold SpinorDir
  dsimp only
  rw [hneg]
  by_cases hp : d 2 + r ≠ 0
  · by_cases hm : -d 2 + r ≠ 0
    · rw [ite_eq_left hp, ite_eq_left hm]
      intro h
      have hre := congrArg Complex.re h
      have him := congrArg Complex.im h
      change (d 2 + r) * (-d 0) - 0 * (-d 1) - (d 0 * (-d 2 + r) - d 1 * 0) = 0 at hre
      change (d 2 + r) * (-d 1) + 0 * (-d 0) - (d 0 * 0 + d 1 * (-d 2 + r)) = 0 at him
      have hx : d 0 = 0 := (mul_eq_zero.mp (show r * d 0 = 0 by nlinarith only [hre])).resolve_left (ne_of_gt hr)
      have hy : d 1 = 0 := (mul_eq_zero.mp (show r * d 1 = 0 by nlinarith only [him])).resolve_left (ne_of_gt hr)
      have hz : r ^ 2 = d 2 ^ 2 := by simpa [hx, hy] using hr2
      exact (mul_ne_zero hp hm) (by nlinarith only [hz])
    · rw [ite_eq_left hp, ite_eq_right hm]
      intro h
      apply hp
      have hre := congrArg Complex.re h
      change (d 2 + r) * 1 - 0 * 0 - (d 0 * 0 - d 1 * 0) = 0 at hre
      linarith only [hre]
  · by_cases hm : -d 2 + r ≠ 0
    · rw [ite_eq_right hp, ite_eq_left hm]
      intro h
      apply hm
      have hre := congrArg Complex.re h
      change 0 * (-d 0) - 0 * (-d 1) - (1 * (-d 2 + r) - 0 * 0) = 0 at hre
      linarith only [hre]
    · have hpz : d 2 + r = 0 := not_ne_iff.mp hp
      have hmz : -d 2 + r = 0 := not_ne_iff.mp hm
      exfalso
      linarith only [hr, hpz, hmz]

end AtiyahSutcliffeDag.AntipodalSpinorDeterminantNonzeroWitness

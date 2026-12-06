import BrunTitchmarsh.PrimeSieve
import BrunTitchmarsh.JArithmetic
import BrunTitchmarsh.DirichletSummatory

/-! Real sieve levels and the normalized analytic interface. -/
namespace BrunTitchmarsh
open Finset

noncomputable def normalizedJ (W : ℝ) : ℝ := (35 / 8 : ℝ) * jSum 210 W
noncomputable def normalizedUpsilon (W : ℝ) : ℝ := (35 / 8 : ℝ) * upsilonSum 210 W
noncomputable def intervalPrimeCount (x y : ℝ) : ℝ :=
  (Nat.primeCounting ⌊x + y⌋₊ - Nat.primeCounting ⌊x⌋₊ : ℕ)

theorem jSum_pos {M : ℕ} {W : ℝ} (hW : 1 ≤ W) : 0 < jSum M W :=
  selbergJ_pos (sieveSupport_one ((Nat.one_le_floor_iff _).mpr hW))

theorem upsilonSum_nonneg (M : ℕ) (W : ℝ) : 0 ≤ upsilonSum M W := by
  unfold upsilonSum sieveUpsilon
  apply sum_nonneg
  intro n hn
  apply prod_nonneg
  intro p hp
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_le
  exact div_nonneg (by positivity) (by linarith)

theorem normalizedJ_pos {W : ℝ} (hW : 1 ≤ W) : 0 < normalizedJ W :=
  mul_pos (by norm_num) (jSum_pos hW)

theorem normalizedUpsilon_nonneg (W : ℝ) : 0 ≤ normalizedUpsilon W :=
  mul_nonneg (by norm_num) (upsilonSum_nonneg 210 W)

theorem primeCounting_selberg_real {W x y : ℝ} (hW : 7 ≤ W)
    (hx : W ≤ x) (hy : 0 ≤ y) :
    intervalPrimeCount x y ≤ y / normalizedJ W +
      (106 / 35 : ℝ) * (normalizedUpsilon W / normalizedJ W) ^ 2 := by
  have hn : 7 ≤ ⌊W⌋₊ := (Nat.le_floor_iff (by linarith : 0 ≤ W)).mpr (by exact_mod_cast hW)
  have h := primeCounting_selberg_bound hn
    ((Nat.floor_le (by linarith : 0 ≤ W)).trans hx) hy
  change intervalPrimeCount x y ≤ (8 / 35 : ℝ) * y / jSum 210 W +
    (106 / 35 : ℝ) * (upsilonSum 210 W / jSum 210 W)^2 at h
  have hj := (jSum_pos (M := 210) (by linarith : 1 ≤ W)).ne'
  convert h using 1
  unfold normalizedJ normalizedUpsilon
  field_simp <;> ring

/-- Any positive lower denominator and upper numerator can be substituted. -/
theorem primeCounting_analytic_transfer {W x y L U : ℝ} (hW : 7 ≤ W)
    (hx : W ≤ x) (hy : 0 ≤ y) (hL : 0 < L)
    (hJ : L ≤ normalizedJ W) (hU : normalizedUpsilon W ≤ U) :
    intervalPrimeCount x y ≤ y / L + (106 / 35 : ℝ) * (U / L)^2 := by
  have hj := normalizedJ_pos (W := W) (by linarith)
  have hu := normalizedUpsilon_nonneg W
  have hr : normalizedUpsilon W / normalizedJ W ≤ U / L :=
    div_le_div₀ (hu.trans hU) hU hL hJ
  have hr0 : 0 ≤ normalizedUpsilon W / normalizedJ W := div_nonneg hu hj.le
  have hs : (normalizedUpsilon W / normalizedJ W)^2 ≤ (U/L)^2 := by
    nlinarith
  exact (primeCounting_selberg_real hW hx hy).trans
    (add_le_add (div_le_div_of_nonneg_left hy hL hJ)
      (mul_le_mul_of_nonneg_left hs (by norm_num)))

end BrunTitchmarsh

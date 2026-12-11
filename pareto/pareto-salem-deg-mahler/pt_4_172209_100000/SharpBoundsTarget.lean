import Mathlib.RingTheory.Polynomial.Cyclotomic.Factorization
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Salem Number Frontier: Degree d vs. Minimal Mahler Measure M(P) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  4 ≤ x ∧ 1 < y ∧ ∃ (d : ℕ) (P : Polynomial ℤ) (r : ℝ), 4 ≤ d ∧ (d : ℝ) ≤ x ∧ P.Monic ∧ P.natDegree = d ∧ Irreducible P ∧ (∀ k ≤ d, P.coeff k = P.coeff (d - k)) ∧ 1 < r ∧ r ≤ y ∧ Polynomial.aeval r P = 0 ∧ ∀ z : ℂ, Polynomial.aeval z P = 0 → (z : ℂ) ≠ r → ‖z‖ ≤ 1

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

open Polynomial

private noncomputable def salemQuartic : Polynomial ℤ := X^4 - X^3 - X^2 - X + 1

private theorem salem_degree : salemQuartic.natDegree = 4 := by
  unfold salemQuartic
  compute_degree!

private theorem salem_monic : salemQuartic.Monic := by
  rw [Monic, leadingCoeff, salem_degree]
  norm_num [salemQuartic, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]

private theorem salem_irreducible : Irreducible salemQuartic := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  letI : Fact (Nat.Prime 5) := ⟨by decide⟩
  let φ : ℤ →+* ZMod 2 := Int.castRingHom _
  apply Polynomial.Monic.irreducible_of_irreducible_map φ salemQuartic salem_monic
  have hmap : salemQuartic.map φ = cyclotomic 5 (ZMod 2) := by
    have hz : (2 : Polynomial (ZMod 2)) = 0 := by
      rw [← C_ofNat, show (2 : ZMod 2) = 0 by decide, C_0]
    have neg (p : Polynomial (ZMod 2)) : -p = p := by
      rw [neg_eq_iff_add_eq_zero, ← two_mul, hz, zero_mul]
    simp only [salemQuartic, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_neg, map_X, Polynomial.map_one, sub_eq_add_neg, neg, cyclotomic_prime, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, pow_zero, pow_one]
    ring
  apply ZMod.irreducible_of_dvd_cyclotomic_of_natDegree (n := 5) (by decide)
  · simp only [hmap, dvd_refl]
  · rw [salem_monic.natDegree_map, salem_degree, ← orderOf_units]
    change 4 = orderOf (2 : ZMod 5)
    symm
    apply (orderOf_eq_iff (by decide)).mpr
    refine ⟨by decide, ?_⟩
    intro m hm hp
    interval_cases m <;> decide

theorem target_point : pareto_pred 4 (172209/100000 : ℝ) := by
  let U : ℝ := (1 + Real.sqrt 13) / 2
  let V : ℝ := (1 - Real.sqrt 13) / 2
  have hUV : U + V = 1 := by dsimp [U, V]; ring
  have hUVmul : U * V = -3 := by
    dsimp [U, V]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 13)]
  have hU : 2 < U := by
    have h : 3 < Real.sqrt 13 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    dsimp [U]
    linarith
  let D : ℝ := Real.sqrt (U^2 - 4)
  let r : ℝ := (U + D) / 2
  let s : ℝ := (U - D) / 2
  have hD : D^2 = U^2 - 4 := by
    exact Real.sq_sqrt (by nlinarith [sq_nonneg (U-2)])
  have hrs : r + s = U := by dsimp [r, s]; ring
  have hrsmul : r * s = 1 := by dsimp [r, s]; nlinarith
  have hr : 1 < r := by
    dsimp [r]
    have : 0 ≤ D := Real.sqrt_nonneg _
    linarith
  have hs₀ : 0 < s := by
    by_contra! h
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ r by linarith) h
    linarith
  have hs₁ : s ≤ 1 := by nlinarith [mul_nonneg (show 0 ≤ r-1 by linarith) hs₀.le]
  let q : ℝ := 172209/100000
  have hq : 1 < q := by norm_num [q]
  have hUq : U ≤ q + 1/q := by
    have h : Real.sqrt 13 ≤ 2*(q+1/q)-1 := Real.sqrt_le_iff.mpr (by norm_num [q])
    dsimp [U]
    linarith
  have hQr : 0 ≤ (q-r)*(q-s) := by
    calc
      0 ≤ (q + 1/q - U) * q := mul_nonneg (sub_nonneg.mpr hUq) (by linarith)
      _ = (q-r)*(q-s) := by
        have hinv : 1/q*q = 1 := by norm_num [q]
        nlinarith [congrArg (fun t : ℝ => t*q) hrs]
  have hrq : r ≤ q := sub_nonneg.mp ((mul_nonneg_iff_left_nonneg_of_pos (by linarith : 0 < q-s)).mp hQr)
  let a : ℝ := V/2
  have ha : a^2 ≤ 1 := by
    have hlow : 0 ≤ Real.sqrt 13 := Real.sqrt_nonneg _
    have hhigh : Real.sqrt 13 ≤ 5 := Real.sqrt_le_iff.mpr (by norm_num)
    have h₁ : -1 ≤ a := by dsimp [a, V]; linarith
    have h₂ : a ≤ 1 := by dsimp [a, V]; linarith
    nlinarith [mul_nonneg (show 0 ≤ 1-a by linarith) (show 0 ≤ 1+a by linarith)]
  let b : ℝ := Real.sqrt (1-a^2)
  have hb : b^2 = 1-a^2 := Real.sq_sqrt (sub_nonneg.mpr ha)
  let z₁ : ℂ := ⟨a, b⟩
  let z₂ : ℂ := ⟨a, -b⟩
  have hzsum : z₁ + z₂ = (V : ℂ) := by
    apply Complex.ext <;> simp [z₁, z₂, a] <;> ring
  have hzprod : z₁ * z₂ = 1 := by
    apply Complex.ext <;> simp [z₁, z₂, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hz₁ : ‖z₁‖ = 1 := by
    rw [Complex.norm_def, show Complex.normSq z₁ = 1 by
      simp [Complex.normSq_apply, z₁]; nlinarith, Real.sqrt_one]
  have hz₂ : ‖z₂‖ = 1 := by
    rw [Complex.norm_def, show Complex.normSq z₂ = 1 by
      simp [Complex.normSq_apply, z₂]; nlinarith, Real.sqrt_one]
  have factor (z : ℂ) :
      aeval z salemQuartic = (z-(r:ℂ))*(z-(s:ℂ))*((z-z₁)*(z-z₂)) := by
    have hsum' : (r : ℂ) + (s : ℂ) = (U : ℂ) := by exact_mod_cast hrs
    have hprod' : (r : ℂ) * (s : ℂ) = 1 := by exact_mod_cast hrsmul
    have ht₁ : (U : ℂ) + (V : ℂ) = 1 := by exact_mod_cast hUV
    have ht₂ : (U : ℂ) * (V : ℂ) = -3 := by exact_mod_cast hUVmul
    calc
      _ = (z^2 - (U:ℂ)*z + 1) * (z^2 - (V:ℂ)*z + 1) := by
        simp only [salemQuartic, map_add, map_sub, map_pow, aeval_X, map_one]
        linear_combination (z^3+z)*ht₁ - z^2*ht₂
      _ = _ := by
        have h₁ : (z-(r:ℂ))*(z-(s:ℂ)) = z^2-(U:ℂ)*z+1 := by
          linear_combination -z*hsum' + hprod'
        have h₂ : (z-z₁)*(z-z₂) = z^2-(V:ℂ)*z+1 := by
          linear_combination -z*hzsum + hzprod
        rw [h₁, h₂]
  refine ⟨by norm_num, by norm_num, 4, salemQuartic, r, by norm_num, by norm_num,
    salem_monic, salem_degree, salem_irreducible, ?_, hr, hrq, ?_, ?_⟩
  · intro k hk
    interval_cases k <;> norm_num [salemQuartic, coeff_add, coeff_sub, coeff_X_pow, coeff_X, coeff_one]
  · have hc : aeval (r : ℂ) salemQuartic = 0 := by rw [factor, sub_self, zero_mul, zero_mul]
    simp only [salemQuartic, map_add, map_sub, map_pow, aeval_X, map_one] at hc ⊢
    exact_mod_cast hc
  · intro z hz hne
    rw [factor] at hz
    rcases mul_eq_zero.mp hz with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact (hne (sub_eq_zero.mp h)).elim
      · rw [sub_eq_zero.mp h, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs₀]
        exact hs₁
    · rcases mul_eq_zero.mp h with h | h
      · rw [sub_eq_zero.mp h, hz₁]
      · rw [sub_eq_zero.mp h, hz₂]

end CrowdSharp.Pareto

#print axioms CrowdSharp.Pareto.target_point

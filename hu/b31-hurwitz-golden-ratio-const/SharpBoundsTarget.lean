import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (c : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hu/b31-hurwitz-golden-ratio-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Sharp Lagrange–Hurwitz constant `c` (`1 / √5` exact) for the golden ratio `φ = (1 + √5) / 2`. -/
def target_pred (c : ℝ) : Prop :=
  0 < c ∧ ∀ ε : ℝ, 0 < ε → ∃ Q₀ : ℕ, 1 ≤ Q₀ ∧ ∀ (q : ℕ) (p : ℤ), Q₀ ≤ q →
    c - ε ≤ (q : ℝ) * |(q : ℝ) * ((1 + Real.sqrt 5) / 2) - (p : ℝ)|

theorem target_bound : target_pred (447213595499/1000000000000) := by
  refine ⟨by norm_num, ?_⟩
  intro ε hε
  refine ⟨1000000, by decide, ?_⟩
  intro q p hq
  let r : ℝ := q
  let z : ℝ := p
  let φ := Real.goldenRatio
  let ψ := Real.goldenConj
  have hr : (1000000 : ℝ) ≤ r := by dsimp only [r]; exact_mod_cast hq
  have hr₀ : 0 < r := by linarith only [hr]
  rw [show (447213595499/1000000000000 : ℝ) = 0.447213595499 by norm_num]
  change 0.447213595499 - ε ≤ r * |r*φ - z|
  suffices hmain : (0.447213595499 : ℝ) ≤ r * |r*φ - z| by linarith only [hmain,hε]
  by_contra! hn
  let u := |r*φ-z|
  have hu : 0 ≤ u := abs_nonneg _
  have hsmall : u ≤ 1/1000000 := by
    have h := mul_le_mul_of_nonneg_right hr hu
    change r*u < (0.447213595499 : ℝ) at hn
    linarith only [h,hn]
  have hsq : u^2 ≤ (1/1000000 : ℝ)^2 := pow_le_pow_left₀ hu hsmall 2
  have hprod : (r*φ-z)*(r*ψ-z) = ((p*p - (q : ℤ)*p - (q : ℤ)^2 : ℤ) : ℝ) := by
    push_cast
    change _ = z*z-r*z-r^2
    have hp := Real.goldenRatio_mul_goldenConj
    have hs := Real.goldenRatio_add_goldenConj
    change φ*ψ = -1 at hp
    change φ+ψ = 1 at hs
    calc
      _ = r^2*(φ*ψ)-r*z*(φ+ψ)+z*z := by ring
      _ = _ := by rw [hp,hs]; ring
  have hnφ : r*φ-z ≠ 0 := by
    intro he
    apply Real.goldenRatio_irrational.ne_rat ((p : ℚ)/q)
    push_cast
    apply (eq_div_iff hr₀.ne').2
    change φ*r = z
    linarith only [he]
  have hnψ : r*ψ-z ≠ 0 := by
    intro he
    apply Real.goldenConj_irrational.ne_rat ((p : ℚ)/q)
    push_cast
    apply (eq_div_iff hr₀.ne').2
    change ψ*r = z
    linarith only [he]
  let J : ℤ := p*p-(q : ℤ)*p-(q : ℤ)^2
  have hJn : J ≠ 0 := by
    intro hJ
    have he : (r*φ-z)*(r*ψ-z) = 0 := by rw [hprod, show p*p-(q:ℤ)*p-(q:ℤ)^2 = 0 from hJ, Int.cast_zero]
    exact mul_ne_zero hnφ hnψ he
  have hJ : (1 : ℤ) ≤ |J| := by
    have hp := abs_pos.mpr hJn
    omega
  have hJr : (1 : ℝ) ≤ |(J : ℝ)| := by exact_mod_cast hJ
  have hdiff : r*ψ-z = (r*φ-z)-r*Real.sqrt 5 := by
    have he : φ - ψ = Real.sqrt 5 := Real.goldenRatio_sub_goldenConj
    linear_combination -r*he
  have hbound : |r*ψ-z| ≤ u+r*Real.sqrt 5 := by
    rw [hdiff]
    simpa only [u, abs_of_nonneg (mul_nonneg hr₀.le (Real.sqrt_nonneg (5:ℝ)))] using
      abs_sub (r*φ-z) (r*Real.sqrt 5)
  have hroot : Real.sqrt 5 ≤ 2.236067977499790 := by
    nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5),Real.sqrt_nonneg (5:ℝ)]
  have hmain := mul_le_mul_of_nonneg_left hbound hu
  have hrul := mul_le_mul_of_nonneg_right hn.le (Real.sqrt_nonneg (5:ℝ))
  have hπul := mul_le_mul_of_nonneg_left hroot (by norm_num : (0:ℝ) ≤ 0.447213595499)
  rw [show (J : ℝ) = (r*φ-z)*(r*ψ-z) from hprod.symm, abs_mul] at hJr
  change (1:ℝ) ≤ u*|r*ψ-z| at hJr
  nlinarith only [hJr,hmain,hrul,hπul,hsq]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

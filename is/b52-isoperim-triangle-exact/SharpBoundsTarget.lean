import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under is/b52-isoperim-triangle-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Triangle Isoperimetric Inequality:
    for all triangle side lengths `a, b, c > 0`, `Area ≤ C · (a + b + c)²` (sharp `1 / (12 √3)`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ a b c : ℝ,
    0 < a → 0 < b → 0 < c → a + b > c → b + c > a → c + a > b →
    let s := (a + b + c) / 2
    s * (s - a) * (s - b) * (s - c) ≤ C ^ 2 * (a + b + c) ^ 4

theorem target_bound : target_pred (0.048113) := by
  refine ⟨by norm_num,?_⟩
  intro a b c ha hb hc hab hbc hca
  let s := (a+b+c)/2
  let x := s-a
  let y := s-b
  let z := s-c
  have hx : 0 ≤ x := by dsimp [x,s]; linarith only [hbc]
  have hy : 0 ≤ y := by dsimp [y,s]; linarith only [hca]
  have hz : 0 ≤ z := by dsimp [z,s]; linarith only [hab]
  have hs : 0 ≤ s := by dsimp [s]; linarith only [ha,hb,hc]
  have hsum : x+y+z = s := by dsimp [x,y,z,s]; ring
  have hxyz : x*y*z ≤ (s/3)^3 := by
    have h := Real.geom_mean_le_arith_mean3_weighted
      (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 1/3)
      hx hy hz (by norm_num)
    rw [← Real.mul_rpow hx hy,← Real.mul_rpow (mul_nonneg hx hy) hz] at h
    have ht : (x*y*z)^((1:ℝ)/3) ≤ s/3 := by linarith only [h,hsum]
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (mul_nonneg (mul_nonneg hx hy) hz) _) ht 3
    rw [← Real.rpow_mul_natCast (mul_nonneg (mul_nonneg hx hy) hz),
      show (1:ℝ)/3*(↑(3:ℕ):ℝ)=1 by norm_num,Real.rpow_one] at hpow
    exact hpow
  change s*x*y*z ≤ (0.048113:ℝ)^2 * (a+b+c)^4
  calc
    _ = s*(x*y*z) := by ring
    _ ≤ s*(s/3)^3 := mul_le_mul_of_nonneg_left hxyz hs
    _ = (1/432:ℝ)*(a+b+c)^4 := by dsimp [s]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

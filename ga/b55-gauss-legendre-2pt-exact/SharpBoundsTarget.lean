import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.Real.Sqrt

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ga/b55-gauss-legendre-2pt-exact/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2-Point Gauss–Legendre Quadrature Exactness on Cubics:
    for all `a b c d : ℝ`, `|∫_{-1}^1 (a x³ + b x² + c x + d) dx - (f(-1/√3) + f(1/√3))| ≤ C` (exact `C = 0`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a b c d : ℝ,
    let f : ℝ → ℝ := fun x => a * x ^ 3 + b * x ^ 2 + c * x + d
    |(∫ x in (-1 : ℝ)..(1 : ℝ), f x) - (f (-1 / Real.sqrt 3) + f (1 / Real.sqrt 3))| ≤ C

theorem target_bound : target_pred (0) := by
  intro a b c d f
  let F : ℝ → ℝ := fun x => a * x ^ 4 / 4 + b * x ^ 3 / 3 + c * x ^ 2 / 2 + d * x
  have hderiv (x : ℝ) : HasDerivAt F (f x) x := by
    have hid := hasDerivAt_id x
    have h := ((((hid.pow 4).const_mul a).div_const 4).add
      (((hid.pow 3).const_mul b).div_const 3)).add
      (((hid.pow 2).const_mul c).div_const 2) |>.add (hid.const_mul d)
    convert h using 1
    · funext y
      simp only [F, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq] <;> ring
    · norm_num [f, id] <;> ring
  have hf : Continuous f := by dsimp only [f]; fun_prop
  have hint : (∫ x in (-1 : ℝ)..(1 : ℝ), f x) = 2 * b / 3 + 2 * d := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hf.intervalIntegrable (-1) 1)]
    dsimp only [F]
    ring
  have hsq : (1 / Real.sqrt 3 : ℝ) ^ 2 = 1 / 3 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  have hnodes : f (-1 / Real.sqrt 3) + f (1 / Real.sqrt 3) = 2 * b / 3 + 2 * d := by
    have h : -(1 / Real.sqrt (3 : ℝ)) = -1 / Real.sqrt 3 := (neg_div _ _).symm
    rw [← h]
    dsimp only [f]
    rw [neg_sq, hsq]
    ring
  rw [hint, hnodes, sub_self, abs_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

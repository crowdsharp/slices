import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under le/b55-legendre-l2-norm-p2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Legendre Polynomial `P_2` Exact `L²[-1,1]` Integral:
    `∫ x in (-1)..1, (P_2(x))² ≤ C` (exact `2 / (2·2 + 1)`). -/
def target_pred (C : ℝ) : Prop :=
  (∫ x in (-1 : ℝ)..(1 : ℝ), ((3 * x ^ 2 - 1) / 2) ^ 2) ≤ C

theorem target_bound : target_pred (2/5) := by
  unfold target_pred
  let f : ℝ → ℝ := fun x => ((3 * x ^ 2 - 1) / 2) ^ 2
  let F : ℝ → ℝ := fun x => (9 / 20 : ℝ) * x ^ 5 - x ^ 3 / 2 + x / 4
  have hderiv (x : ℝ) : HasDerivAt F (f x) x := by
    have hid := hasDerivAt_id x
    have h := (((hid.pow 5).const_mul (9 / 20 : ℝ)).sub ((hid.pow 3).div_const 2)).add (hid.div_const 4)
    convert h using 1
    · funext y
      simp only [F, Pi.add_apply, Pi.sub_apply, Pi.pow_apply, id_eq] <;> ring
    · norm_num [f, id] <;> ring
  have hf : Continuous f := by dsimp only [f]; fun_prop
  rw [show (∫ x in (-1 : ℝ)..(1 : ℝ), f x) = F 1 - F (-1) from
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x) (hf.intervalIntegrable (-1) 1)]
  norm_num [F]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

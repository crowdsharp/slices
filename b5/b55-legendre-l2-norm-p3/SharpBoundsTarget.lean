module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FunProp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b55-legendre-l2-norm-p3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Legendre Polynomial `P_3` Exact `L²[-1,1]` Integral:
    `∫ x in (-1)..1, (P_3(x))² ≤ C` (exact `2 / (2·3 + 1)`). -/
def target_pred (C : ℝ) : Prop :=
  (∫ x in (-1 : ℝ)..(1 : ℝ), ((5 * x ^ 3 - 3 * x) / 2) ^ 2) ≤ C

theorem target_bound : target_pred (2 / 7) := by
  unfold target_pred
  let F (x : ℝ) := 25 * x ^ 7 / 28 - 3 * x ^ 5 / 2 + 3 * x ^ 3 / 4
  have h : (∫ x in (-1 : ℝ)..1, ((5 * x ^ 3 - 3 * x) / 2) ^ 2) = 2 / 7 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := F)]
    · norm_num [F]
    · intro x _
      dsimp only [F]
      convert ((((hasDerivAt_pow 7 x).const_mul 25).div_const 28).sub (((hasDerivAt_pow 5 x).const_mul 3).div_const 2)).add (((hasDerivAt_pow 3 x).const_mul 3).div_const 4) using 1 <;> ring
    · exact (show Continuous (fun x : ℝ => ((5 * x ^ 3 - 3 * x) / 2) ^ 2) from by fun_prop).intervalIntegrable _ _
  rw [h]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

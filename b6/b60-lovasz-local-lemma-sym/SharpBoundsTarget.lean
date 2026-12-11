module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lo/b60-lovasz-local-lemma-sym/ (exclude .lake/) -/


namespace SharpBounds

/-- Core analytic inequality behind the symmetric Lovász Local Lemma: `∀ d ≥ 1, C / Real.exp 1 ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d →
    C / Real.exp 1 ≤ (1 - 1 / ((d : ℝ) + 1)) ^ d

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro d hd
  have hdR : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have base : 1 - 1 / ((d : ℝ) + 1) = (1 + 1 / (d : ℝ))⁻¹ := by
    field_simp [hdR.ne', show (d : ℝ) + 1 ≠ 0 by positivity]
    ring
  have hb : (1 + 1 / (d : ℝ)) ^ d ≤ Real.exp 1 := calc
    _ ≤ Real.exp (1 / (d : ℝ)) ^ d :=
      pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp (1 / (d : ℝ))) _
    _ = _ := by
      rw [← Real.exp_nat_mul]
      congr 1
      field_simp [hdR.ne']
  rw [base, inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) hb

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

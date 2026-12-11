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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ex/b55-exp-limit-upper/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for `(1 + x / n)^n ≤ C · exp x` for all `n ≥ 1`, `x ≥ 0` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (x : ℝ), 1 ≤ n → 0 ≤ x → (1 + x / (n : ℝ)) ^ n ≤ C * Real.exp x

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n x hn hx
  have hN : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  simp only [one_mul]
  calc
    _ ≤ Real.exp (x/(n : ℝ)) ^ n :=
      pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp (x/(n : ℝ))) _
    _ = _ := by rw [← Real.exp_nat_mul]; congr 1; field_simp [hN.ne']

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

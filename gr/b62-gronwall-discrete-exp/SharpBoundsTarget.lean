module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gr/b62-gronwall-discrete-exp/ (exclude .lake/) -/


namespace SharpBounds

/-- Discrete Grönwall exponential envelope: `(1 + a)^n ≤ exp(C * a * n)` for all `a ≥ 0` and `n : ℕ` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (a : ℝ) (n : ℕ), 0 ≤ a → (1 + a) ^ n ≤ Real.exp (C * a * (n : ℝ))

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro a n ha
  rw [one_mul, mul_comm a, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by positivity) (by simpa only [add_comm] using Real.add_one_le_exp a) n

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

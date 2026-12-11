module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorial.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ge/b55-geometric-series-e/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Fourier's Exponential Tail Bound (Irrationality of `e`):
    for all `n ≥ 1`, `exp 1 - ∑_{k=0}^n 1/k! ≤ C / (n · n!)` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    Real.exp 1 - (∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (Nat.factorial k : ℝ)) ≤
      C / ((n : ℝ) * (Nat.factorial n : ℝ))

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro n hn
  have hnR : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hf : (0 : ℝ) < (n.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hb0 := (abs_le.mp (Real.exp_bound (x := 1) (by norm_num) (Nat.succ_pos n))).2
  have hb : Real.exp 1 - (∑ k ∈ Finset.range (n + 1), (1 : ℝ) / (k.factorial : ℝ)) ≤
      ((n : ℝ) + 1 + 1) / (((n : ℝ) + 1) * (n.factorial : ℝ) * ((n : ℝ) + 1)) := by
    simpa only [abs_one, one_pow, one_mul, Nat.cast_succ, Nat.factorial_succ, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one] using hb0
  exact hb.trans ((div_le_div_iff₀ (by positivity) (by positivity)).mpr (by nlinarith only [hf.le]))

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

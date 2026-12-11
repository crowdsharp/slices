module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ma/b53-markov-limit-3/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for the First Accumulation Point of the Markov Spectrum:
    for all positive integers `m ≥ 1`, `√(9 m² - 4) / m < C` (exact `C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m : ℕ, 1 ≤ m → Real.sqrt (9 * (m : ℝ) ^ 2 - 4) / (m : ℝ) < C

theorem target_bound : target_pred (3) := by
  unfold target_pred
  intro m hm
  have hm1 : (1:ℝ) ≤ m := by exact_mod_cast hm
  apply (div_lt_iff₀ (by positivity : (0:ℝ)<m)).mpr
  apply (sq_lt_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
  rw [Real.sq_sqrt (by nlinarith only [hm1,sq_nonneg ((m:ℝ)-1)])]
  nlinarith only []

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

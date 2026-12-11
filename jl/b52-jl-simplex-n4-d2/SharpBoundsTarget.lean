module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/jl/b52-jl-simplex-n4-d2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Embedding `K_4` (4 equidistant points) into `ℝ²`:
    existence of 4 points in `ℝ²` with `1 ≤ ‖P_i - P_j‖² ≤ C²` for all `i ≠ j` (exact `C = √2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∃ P : Fin 4 → ℝ × ℝ,
    ∀ i j : Fin 4, i ≠ j →
      1 ≤ ((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2 ∧
      ((P i).1 - (P j).1) ^ 2 + ((P i).2 - (P j).2) ^ 2 ≤ C ^ 2

theorem target_bound : target_pred (707107 / 500000) := by
  unfold target_pred
  let P (i : Fin 4) : ℝ × ℝ := if i=0 then (0,0) else if i=1 then (0,1) else if i=2 then (1,0) else (1,1)
  refine ⟨by norm_num, P, ?_⟩
  intro i j h
  fin_cases i <;> fin_cases j <;> norm_num [P] at *

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

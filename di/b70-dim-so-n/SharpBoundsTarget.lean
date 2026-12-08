module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b70-dim-so-n/ (exclude .lake/) -/


namespace SharpBounds

/-- Dimension of `so_n` at `n = 4`: `n * (n - 1) / 2 ≥ C` (`C = 6`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let pairs := (Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2)
  C ≤ (pairs.card : ℝ)

theorem target_bound : target_pred (6) := by
  dsimp only [target_pred]
  exact_mod_cast (show 6 ≤ ((Finset.univ : Finset (Fin 4 × Fin 4)).filter (fun p => p.1 < p.2)).card by decide)

end SharpBounds

#print axioms SharpBounds.target_bound

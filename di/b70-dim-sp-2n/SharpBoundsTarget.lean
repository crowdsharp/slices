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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b70-dim-sp-2n/ (exclude .lake/) -/


namespace SharpBounds

/-- Dimension of `sp_{2n}` at `n = 3`: `n * (2*n + 1) ≥ C` (`C = 21`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let symPairs := (Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 ≤ p.2)
  C ≤ ((3 * 3 + 2 * symPairs.card : ℕ) : ℝ)

theorem target_bound : target_pred (21) := by
  dsimp only [target_pred]
  exact_mod_cast (show 21 ≤ (3 * 3 + 2 * ((Finset.univ : Finset (Fin 3 × Fin 3)).filter (fun p => p.1 ≤ p.2)).card) by decide)

end SharpBounds

#print axioms SharpBounds.target_bound

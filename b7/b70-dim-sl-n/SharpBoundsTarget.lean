module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/di/b70-dim-sl-n/ (exclude .lake/) -/


namespace SharpBounds

/-- Dimension of `sl_n` at `n = 3`: `n^2 - 1 ≥ C` (`C = 8`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  let sl3 : Submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ) := LinearMap.ker (Matrix.traceLinearMap (Fin 3) ℝ ℝ)
  C ≤ (Module.finrank ℝ sl3 : ℝ)

theorem target_bound : target_pred (8) := by
  dsimp only [target_pred]
  let f := Matrix.traceLinearMap (Fin 3) ℝ ℝ
  have hf : Function.Surjective f := Matrix.trace_surjective
  have h := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_matrix] at h
  norm_num [Fintype.card_fin, Module.finrank_self] at h
  exact_mod_cast (show 8 ≤ Module.finrank ℝ f.ker by omega)

end SharpBounds

#print axioms SharpBounds.target_bound

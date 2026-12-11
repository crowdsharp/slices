module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.GroupWithZero.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ra/b97-ramanujan-threshold-d18/ (exclude .lake/) -/


namespace SharpBounds

/-- Ramanujan Spectral Threshold 2√(18-1) ≤ C for 18-Regular Expanders (≈ 8.2462) (Alon–Boppana / Ramanujan second-eigenvalue threshold at degree d = 18). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (2 : ℝ) * Real.sqrt (17 : ℝ) ≤ C

theorem target_bound : target_pred (8247 / 1000) := by
  unfold target_pred
  have hs : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have hle : Real.sqrt 17 ≤ (8247 / 2000 : ℝ) := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp
    rw [hs] <;> norm_num
  linarith only [hle]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

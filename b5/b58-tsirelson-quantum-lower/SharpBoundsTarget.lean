module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ts/b58-tsirelson-quantum-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Tsirelson's Quantum CHSH Achievability:
    existence of unit vectors `u0, u1, v0, v1 ∈ ℝ²` achieving CHSH correlation `≥ C` (exact `2 √2`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ u0 u1 v0 v1 : Fin 2 → ℝ,
    (∑ k : Fin 2, (u0 k) ^ 2) = 1 ∧ (∑ k : Fin 2, (u1 k) ^ 2) = 1 ∧
    (∑ k : Fin 2, (v0 k) ^ 2) = 1 ∧ (∑ k : Fin 2, (v1 k) ^ 2) = 1 ∧
    C ≤ (∑ k : Fin 2, u0 k * v0 k) + (∑ k : Fin 2, u0 k * v1 k) +
        (∑ k : Fin 2, u1 k * v0 k) - (∑ k : Fin 2, u1 k * v1 k)

theorem target_bound : target_pred (2828427 / 1000000) := by
  unfold target_pred
  have hs : (2828427 / 2000000 : ℝ) ≤ Real.sqrt 2 := by
    apply Real.le_sqrt_of_sq_le
    norm_num
  let s := Real.sqrt (2 : ℝ) / 2
  have hs₂ : s ^ 2 = 1 / 2 := by
    norm_num [s, div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  refine ⟨![1, 0], ![0, 1], ![s, s], ![s, -s], ?_, ?_, ?_, ?_, ?_⟩
  all_goals norm_num [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.vecHead,
    Matrix.vecTail, hs₂]
  dsimp only [s]
  linarith only [hs]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

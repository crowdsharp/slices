module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gr/b118-grover-queries-2pow28/ (exclude .lake/) -/


namespace SharpBounds

/-- Grover Quantum Search Queries on N = 2^{28}: (π/4)√(2^{28}) ≤ C (≈ 12867.96) (Optimal Grover query count on an unstructured 2^28-item database). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (Real.pi / 4) * Real.sqrt ((2 ^ 28 : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (1286897 / 100) := by
  unfold target_pred
  have hp : Real.pi / 4 ≤ (314159265358979323847/400000000000000000000 : ℝ) := by linarith only [Real.pi_lt_d20]
  have hs : Real.sqrt ((2 ^ 28 : ℕ) : ℝ) ≤ (5147588000000000000000000/314159265358979323847 : ℝ) := by
    rw [Real.sqrt_le_iff]
    constructor <;> norm_num
  calc
    _ ≤ (314159265358979323847/400000000000000000000 : ℝ) * Real.sqrt ((2 ^ 28 : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_right hp (Real.sqrt_nonneg _)
    _ ≤ (314159265358979323847/400000000000000000000 : ℝ) * (5147588000000000000000000/314159265358979323847 : ℝ) := mul_le_mul_of_nonneg_left hs (by norm_num)
    _ = _ := by norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

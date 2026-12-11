module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Ring.Abs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Matrix.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/b56-hoffman-wielandt-2x2/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for 2×2 Symmetric Hoffman–Wielandt Theorem:
    the sorted eigenvalues `(λ1 ≥ λ2)` and `(μ1 ≥ μ2)` of 2×2 symmetric `A, B` satisfy
    `(λ1 - μ1)² + (λ2 - μ2)² ≤ C · ‖A - B‖_F²` (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a11 a12 a22 b11 b12 b22 : ℝ,
    let da := Real.sqrt ((a11 - a22) ^ 2 + 4 * a12 ^ 2)
    let db := Real.sqrt ((b11 - b22) ^ 2 + 4 * b12 ^ 2)
    let l1 := (a11 + a22 + da) / 2
    let l2 := (a11 + a22 - da) / 2
    let m1 := (b11 + b22 + db) / 2
    let m2 := (b11 + b22 - db) / 2
    (l1 - m1) ^ 2 + (l2 - m2) ^ 2 ≤ C * ((a11 - b11) ^ 2 + 2 * (a12 - b12) ^ 2 + (a22 - b22) ^ 2)

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro a11 a12 a22 b11 b12 b22
  let A : ℂ := ⟨a11-a22, 2*a12⟩
  let B : ℂ := ⟨b11-b22, 2*b12⟩
  have ha : ‖A‖ = Real.sqrt ((a11-a22)^2+4*a12^2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    dsimp only [A]
    ring
  have hb : ‖B‖ = Real.sqrt ((b11-b22)^2+4*b12^2) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    congr 1
    dsimp only [B]
    ring
  have hd := pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le A B) 2
  rw [sq_abs, Complex.sq_norm, Complex.normSq_apply] at hd
  simp only [Complex.sub_re, Complex.sub_im, A, B] at hd
  dsimp only
  rw [← ha, ← hb, one_mul]
  nlinarith only [hd]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/co/b71-complex-polar-re-im-sum/ (exclude .lake/) -/


namespace SharpBounds

/-- Complex `|Re z| + |Im z| ≤ √2 * ‖z‖` bound (`C = √2`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ z : ℂ, |z.re| + |z.im| ≤ C * ‖z‖

theorem target_bound : target_pred (707107 / 500000) := by
  refine ⟨by norm_num, ?_⟩
  intro z
  have h : ‖z‖^2 = |z.re|^2+|z.im|^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,sq_abs,sq_abs]
    ring
  have hb : (|z.re|+|z.im|)^2 ≤ 2*‖z‖^2 := by
    nlinarith only [h,sq_nonneg (|z.re|-|z.im|)]
  have hc : (|z.re|+|z.im|)^2 ≤ ((707107/500000:ℝ)*‖z‖)^2 := by
    nlinarith only [hb,sq_nonneg ‖z‖]
  by_contra! hn
  exact (not_lt_of_ge hc) (pow_lt_pow_left₀ hn (by positivity) (by decide))

end SharpBounds

#print axioms SharpBounds.target_bound

module

public import Mathlib.Algebra.BigOperators.Fin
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/b67-relativistic-velocity-addition/ (exclude .lake/) -/


namespace SharpBounds

/-- Relativistic velocity addition subluminality `|(u + v) / (1 + u * v)| ≤ C` on `(-1, 1)²` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ u v : ℝ, |u| < 1 → |v| < 1 → |(u + v) / (1 + u * v)| ≤ C

theorem target_bound : target_pred (1) := by
  refine ⟨by norm_num, ?_⟩
  intro u v hu hv
  have h := mul_lt_mul' hu.le hv (abs_nonneg v) (by norm_num : (0:ℝ)<1)
  rw [← abs_mul,one_mul] at h
  have hd : 0 < 1+u*v := by linarith only [(abs_lt.mp h).1]
  rw [abs_le]
  constructor
  · apply (le_div_iff₀ hd).mpr
    nlinarith only [mul_nonneg (by linarith [(abs_lt.mp hu).1] : 0 ≤ 1+u)
      (by linarith [(abs_lt.mp hv).1] : 0 ≤ 1+v)]
  · apply (div_le_iff₀ hd).mpr
    nlinarith only [mul_nonneg (by linarith [(abs_lt.mp hu).2] : 0 ≤ 1-u)
      (by linarith [(abs_lt.mp hv).2] : 0 ≤ 1-v)]

end SharpBounds

#print axioms SharpBounds.target_bound

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b60-er-giant-component-threshold/ (exclude .lake/) -/


namespace SharpBounds

/-- Subcritical Erdős–Rényi branching threshold: `∀ c ∈ (0, C], ∀ s ∈ (0, 1], 1 - exp(-c*s) < s` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ c s : ℝ, 0 < c → c ≤ C → 0 < s → s ≤ 1 →
    1 - Real.exp (-c * s) < s

theorem target_bound : target_pred (1) := by
  unfold target_pred
  refine ⟨by norm_num, ?_⟩
  intro c s hc hc1 hs hs1
  have hcs := mul_pos hc hs
  have he := Real.add_one_lt_exp (show -c * s ≠ 0 from mul_ne_zero (neg_ne_zero.mpr hc.ne') hs.ne')
  have hm := mul_le_mul_of_nonneg_right hc1 hs.le
  nlinarith only [he, hm]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

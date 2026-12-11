module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/go/b110-goldbach-pmin-332/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal Goldbach Prime Summand p_min(332) ≤ C (Exact 19) (Smallest prime p such that 332 - p is also prime). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ p : ℕ, Nat.Prime p ∧ Nat.Prime (332 - p) ∧ p ≤ 166 ∧ (p : ℝ) ≤ C

theorem target_bound : target_pred (19) := by
  unfold target_pred
  refine ⟨19, ?_, ?_, ?_, ?_⟩ <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

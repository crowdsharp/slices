module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sp/b94-sperner-max-n11/ (exclude .lake/) -/


namespace SharpBounds

/-- Sperner Maximum Antichain Width on [11] ≥ C (Exact 462) (Sperner middle-layer bound on Boolean lattice 2^[11]). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (∀ k : ℕ, k ≤ 11 → (Nat.choose 11 k : ℝ) ≤ (Nat.choose 11 5 : ℝ)) ∧
  C ≤ (Nat.choose 11 5 : ℝ)

theorem target_bound : target_pred (462) := by
  unfold target_pred
  constructor
  · intro k _
    have h : (Nat.choose 11 k : ℝ) ≤ (Nat.choose 11 (11 / 2) : ℝ) := by
      exact_mod_cast Nat.choose_le_middle k 11
    exact h
  · norm_num [Nat.choose_eq_descFactorial_div_factorial, Nat.descFactorial_succ,
      Nat.descFactorial_zero, Nat.factorial_succ, Nat.factorial_zero]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

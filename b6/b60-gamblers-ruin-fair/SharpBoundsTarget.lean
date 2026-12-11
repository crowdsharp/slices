module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ga/b60-gamblers-ruin-fair/ (exclude .lake/) -/


namespace SharpBounds

/-- Harmonicity of the fair Gambler's Ruin win probability `h(k) = k/N`: `(h(k-1) + h(k+1))/2 ≥ C * h(k)` (`C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ N k : ℕ, 1 ≤ k → k < N →
    C * ((k : ℝ) / (N : ℝ)) ≤ ((((k - 1 : ℕ) : ℝ) / (N : ℝ)) + (((k + 1 : ℕ) : ℝ) / (N : ℝ))) / 2

theorem target_bound : target_pred (1) := by
  unfold target_pred
  intro N k hk hkN
  simp only [one_mul, Nat.cast_sub hk, Nat.cast_one, Nat.cast_add]
  apply le_of_eq
  ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

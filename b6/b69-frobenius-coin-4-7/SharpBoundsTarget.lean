module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/fr/b69-frobenius-coin-4-7/ (exclude .lake/) -/


namespace SharpBounds

/-- Frobenius Coin Problem `g(4, 7) = 17` (`C = 17`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ g : ℕ, (∀ x y : ℕ, 4 * x + 7 * y ≠ g) ∧ (∀ n : ℕ, g < n → ∃ x y : ℕ, 4 * x + 7 * y = n) ∧ C ≤ (g : ℝ)

theorem target_bound : target_pred (17) := by
  unfold target_pred
  refine ⟨17, ?_, ?_, by norm_num⟩
  · intro x y h
    have hy : y ≤ 2 := by omega
    interval_cases y <;> omega
  · intro n hn
    have hm : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 2 ∨ n % 4 = 3 := by omega
    rcases hm with h | h | h | h
    · exact ⟨n / 4, 0, by omega⟩
    · exact ⟨(n - 21) / 4, 3, by omega⟩
    · exact ⟨(n - 14) / 4, 2, by omega⟩
    · exact ⟨(n - 7) / 4, 1, by omega⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

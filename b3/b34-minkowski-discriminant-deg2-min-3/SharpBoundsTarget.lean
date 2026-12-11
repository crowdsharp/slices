/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mi/b34-minkowski-discriminant-deg2-min-3/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Squarefree
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Minkowski Minimum Absolute Discriminant |Δ_K| ≥ C Across All Quadratic Number Fields [K : ℚ] = 2 (`min {|disc(Q(sqrt(d)))| : d != 0, 1 squarefree} = C = 3  (attained at d = -3)`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ d : ℤ, Squarefree d → d ≠ 0 → d ≠ 1 → C ≤ (if d % 4 = 1 then (|d| : ℝ) else 4 * (|d| : ℝ))) ∧ ∃ d : ℤ, Squarefree d ∧ d ≠ 0 ∧ d ≠ 1 ∧ (if d % 4 = 1 then (|d| : ℝ) else 4 * (|d| : ℝ)) ≤ C

theorem target_bound : target_pred 3 := by
  refine ⟨?_, -3,?_,by decide,by decide,by norm_num⟩
  · intro d _ hn ho
    by_cases h : d%4=1
    · simp only [ite_eq_left h]
      have hd : (3 : ℤ) ≤ |d| := by
        by_cases hd : 0 ≤ d
        · rw [abs_of_nonneg hd]; omega
        · rw [abs_of_neg (by omega : d<0)]; omega
      exact_mod_cast hd
    · simp only [ite_eq_right h]
      have hd : (1 : ℤ) ≤ |d| := Int.one_le_abs hn
      have hR : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast hd
      linarith only [hR]
  · rw [← Int.squarefree_natAbs]
    exact (by decide : Nat.Prime 3).squarefree

#print axioms target_bound

end SharpBounds

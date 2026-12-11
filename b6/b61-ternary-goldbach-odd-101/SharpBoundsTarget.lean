module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring

@[expose] public section

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/te/b61-ternary-goldbach-odd-101/ (exclude .lake/) -/


namespace SharpBounds

/-- Explicit Ternary Goldbach verification up to `101` (`C = 101`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 7 ≤ n → (n : ℝ) ≤ C → Odd n →
    ∃ p q r : ℕ, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ p + q + r = n

theorem target_bound : target_pred (101) := by
  intro n hlo hhi he
  have hcap : n ≤ 101 := by exact_mod_cast hhi
  obtain ⟨k,rfl⟩ := he
  have hk : 3 ≤ k := by omega
  have hK : k ≤ 50 := by omega
  interval_cases k
  · exact ⟨3,2,2,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,3,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,5,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,7,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,7,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,11,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,13,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,13,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,17,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,19,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,19,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,23,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,23,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,7,23,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,29,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,31,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,31,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,7,31,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,37,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,37,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,41,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,43,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,43,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,47,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,47,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,7,47,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,53,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,53,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,7,53,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,59,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,61,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,61,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,7,61,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,67,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,67,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,71,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,73,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,73,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,7,73,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,79,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,79,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,83,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,83,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,7,83,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,3,89,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,5,89,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,7,89,by norm_num,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨3,19,79,by norm_num,by norm_num,by norm_num,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

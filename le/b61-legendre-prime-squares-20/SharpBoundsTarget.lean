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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b61-legendre-prime-squares-20/ (exclude .lake/) -/


namespace SharpBounds

/-- Explicit Legendre conjecture check for `1 ≤ n ≤ C` (`C = 20`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ C →
    ∃ p : ℕ, Nat.Prime p ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem target_bound : target_pred (20) := by
  intro n hlo hhi
  have hcap : n ≤ 20 := by exact_mod_cast hhi
  interval_cases n
  · exact ⟨2,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨5,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨11,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨17,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨29,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨37,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨53,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨67,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨83,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨101,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨127,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨149,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨173,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨197,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨227,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨257,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨293,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨331,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨367,by norm_num,by norm_num,by norm_num⟩
  · exact ⟨401,by norm_num,by norm_num,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

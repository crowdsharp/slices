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
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/op/b61-oppermann-verified-15/ (exclude .lake/) -/


namespace SharpBounds

/-- Explicit Oppermann conjecture check for `2 ≤ n ≤ C` (`C = 15`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → (n : ℝ) ≤ C →
    (∃ p1 : ℕ, Nat.Prime p1 ∧ n ^ 2 - n < p1 ∧ p1 < n ^ 2) ∧
    (∃ p2 : ℕ, Nat.Prime p2 ∧ n ^ 2 < p2 ∧ p2 < n ^ 2 + n)

theorem target_bound : target_pred (15) := by
  intro n hlo hhi
  have hcap : n ≤ 15 := by exact_mod_cast hhi
  interval_cases n
  · exact ⟨⟨3,by norm_num,by norm_num,by norm_num⟩,⟨5,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨7,by norm_num,by norm_num,by norm_num⟩,⟨11,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨13,by norm_num,by norm_num,by norm_num⟩,⟨17,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨23,by norm_num,by norm_num,by norm_num⟩,⟨29,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨31,by norm_num,by norm_num,by norm_num⟩,⟨37,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨43,by norm_num,by norm_num,by norm_num⟩,⟨53,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨59,by norm_num,by norm_num,by norm_num⟩,⟨67,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨73,by norm_num,by norm_num,by norm_num⟩,⟨83,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨97,by norm_num,by norm_num,by norm_num⟩,⟨101,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨113,by norm_num,by norm_num,by norm_num⟩,⟨127,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨137,by norm_num,by norm_num,by norm_num⟩,⟨149,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨157,by norm_num,by norm_num,by norm_num⟩,⟨173,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨191,by norm_num,by norm_num,by norm_num⟩,⟨197,by norm_num,by norm_num,by norm_num⟩⟩
  · exact ⟨⟨211,by norm_num,by norm_num,by norm_num⟩,⟨227,by norm_num,by norm_num,by norm_num⟩⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

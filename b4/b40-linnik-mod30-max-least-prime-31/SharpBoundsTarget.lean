/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/li/b40-linnik-mod30-max-least-prime-31/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

open Classical

namespace SharpBounds

/-- Maximum Least Prime p(30, a) ≤ C Across All φ(30) = 8 Coprime Classes mod 30 (`max_{gcd(a, 30) = 1} min{p prime : p == a (mod 30)} <= C  (61 -> sharp 31 at a = 1)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ a ∈ (Finset.Icc 1 29).filter (fun a => Nat.Coprime a 30), ∃ p : ℕ, Nat.Prime p ∧ p % 30 = a ∧ (p : ℝ) ≤ C


theorem target_bound : target_pred 31 := by
  intro a ha
  obtain ⟨hrange, hcoprime⟩ := Finset.mem_filter.mp ha
  obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hrange
  interval_cases a <;> norm_num [Nat.Coprime] at hcoprime
  · exact ⟨31, by norm_num, by decide, by norm_num⟩
  · exact ⟨7, by norm_num, by decide, by norm_num⟩
  · exact ⟨11, by norm_num, by decide, by norm_num⟩
  · exact ⟨13, by norm_num, by decide, by norm_num⟩
  · exact ⟨17, by norm_num, by decide, by norm_num⟩
  · exact ⟨19, by norm_num, by decide, by norm_num⟩
  · exact ⟨23, by norm_num, by decide, by norm_num⟩
  · exact ⟨29, by norm_num, by decide, by norm_num⟩

#print axioms target_bound
end SharpBounds

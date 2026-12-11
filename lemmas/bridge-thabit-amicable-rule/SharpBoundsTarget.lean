/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-thabit-amicable-rule/ -/

import Mathlib.Algebra.Group.Nat.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

namespace CrowdSharp.Lemmas

/-- Exact algebraic sum-of-divisors identity behind Thābit ibn Qurra's amicable pair rule. -/
def bridge_thabit_amicable_algebra_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    let p := 3 * 2 ^ (n - 1) - 1
    let q := 3 * 2 ^ n - 1
    let r := 9 * 2 ^ (2 * n - 1) - 1
    (2 ^ (n + 1) - 1) * (p + 1) * (q + 1) = (2 ^ (n + 1) - 1) * (r + 1)

theorem target_lemma : bridge_thabit_amicable_algebra_spec := by
  intro n hn
  dsimp only
  have h₁ : 1 ≤ (3 * 2 ^ (n - 1) : ℕ) := Nat.succ_le_iff.mpr (by positivity)
  have h₂ : 1 ≤ (3 * 2 ^ n : ℕ) := Nat.succ_le_iff.mpr (by positivity)
  have h₃ : 1 ≤ (9 * 2 ^ (2 * n - 1) : ℕ) := Nat.succ_le_iff.mpr (by positivity)
  rw [Nat.sub_add_cancel h₁, Nat.sub_add_cancel h₂, Nat.sub_add_cancel h₃]
  rw [← show (n - 1) + n = 2 * n - 1 by omega, pow_add]
  ring

#print axioms target_lemma

end CrowdSharp.Lemmas

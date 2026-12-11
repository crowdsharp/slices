/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ca/b61-carmichael-561-smallest/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Smallest Carmichael number `561`: composite, satisfies `a^560 = 1` in `ZMod 561` for all units, and `561 ≤ C`. -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, ¬ Nat.Prime n ∧ 1 < n ∧ (∀ a : (ZMod n)ˣ, a ^ (n - 1) = 1) ∧ (n : ℝ) ≤ C

theorem target_bound : target_pred 561 := by
  have h := Nat.isCarmichael_561
  exact ⟨561, h.not_prime, by decide, fun a => h.zmod_unit_pow_sub_one a, by norm_num⟩

#print axioms target_bound

end SharpBounds

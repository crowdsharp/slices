/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ro/b29-romanoff-small-odd-coverage/ (exclude .lake/) -/

import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Maximal odd prefix `[5, C]` where every odd integer is `p + 2^k` (`p` prime, `k ≥ 1`; `C = 125` exact before `127`). -/
def target_pred (C : ℝ) : Prop :=
  5 ≤ C ∧ ∀ n : ℕ, 5 ≤ n → (n : ℝ) ≤ C → Odd n →
    ∃ (p k : ℕ), Nat.Prime p ∧ 1 ≤ k ∧ p + 2 ^ k = n

private theorem covered :
    ∀ n : Fin 126, 5 ≤ n.val → n.val % 2 = 1 →
      ∃ k : Fin 8, 1 ≤ k.val ∧ 2 ^ k.val ≤ n.val ∧ Nat.Prime (n.val - 2 ^ k.val) := by
  decide +kernel

theorem target_bound : target_pred 125 := by
  refine ⟨by norm_num, ?_⟩
  intro n hn hmax hodd
  have hb : n < 126 := by exact_mod_cast (show (n : ℝ) < 126 by linarith)
  have hm : n % 2 = 1 := by
    obtain ⟨j, hj⟩ := hodd
    omega
  obtain ⟨k, hk, hle, hp⟩ := covered ⟨n, hb⟩ hn hm
  exact ⟨n - 2 ^ k.val, k.val, hp, hk, Nat.sub_add_cancel hle⟩

#print axioms target_bound

end SharpBounds

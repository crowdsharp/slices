import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under de/b42-dedekind-s4-quartic-3cycle-prime-7/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Smallest Odd Unramified Prime p ≤ C Giving a (1)(3) Frobenius 3-Cycle on x⁴ − x − 1 (Gal = S₄) (`min{p >= 3 prime, p != 283 : |{x in F_p : x^4 - x - 1 == 0}| = 1} <= C  (13 -> sharp 7)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p : ℕ, 3 ≤ p ∧ Nat.Prime p ∧ p ≠ 283 ∧ (((Finset.Icc 0 (p - 1)).filter (fun x => (x ^ 4) % p = (x + 1) % p)).card = 1) ∧ (p : ℝ) ≤ C

theorem target_bound : target_pred (7) := by
  exact ⟨7, by decide, by decide, by decide, by decide, le_rfl⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

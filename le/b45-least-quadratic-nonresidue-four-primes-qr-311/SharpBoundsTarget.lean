import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/le/b45-least-quadratic-nonresidue-four-primes-qr-311/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Odd Prime p ≤ C With {2, 3, 5, 7} All Quadratic Residues Modulo p (Forcing n₂(p) ≥ 11: p = 311) (`min{p >= 11 prime : forall q in {2, 3, 5, 7}, q^((p-1)/2) == 1 (mod p)} <= C  (479 -> sharp 311)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ p ∈ Finset.Icc 11 500, Nat.Prime p ∧ (∀ q ∈ ({2, 3, 5, 7} : Finset ℕ), (q ^ ((p - 1) / 2)) % p = 1) ∧ ((p : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred (311) := by
  refine ⟨311, by decide, by norm_num, ?_, by norm_num⟩
  intro q hq
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq
  rcases hq with rfl | rfl | rfl | rfl <;> rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

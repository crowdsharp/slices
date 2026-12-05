/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (Active Frontier, preferred) or v4.19.0 (Archive)
   Required Export:  SharpBounds.target_bound (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit PR to:     https://github.com/crowdsharp/slices under slices/b24-wieferich-1093-3511-witness/ (exclude .lake/) -/

import Mathlib.Tactic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
namespace SharpBounds

/-- Airtight Mathlib-bound spec: at least `K` distinct Wieferich primes `p` (`p² ∣ 2^{p-1} - 1`;
    only `K = 2` are known: `1093` and `3511`). -/
def B24Wieferich10933511WitnessBound (K : ℝ) : Prop :=
  ∃ S : Finset ℕ, K ≤ (S.card : ℝ) ∧
    ∀ p ∈ S, p.Prime ∧ p ^ 2 ∣ (2 ^ (p - 1) - 1)

end SharpBounds

theorem SharpBounds.target_bound : SharpBounds.B24Wieferich10933511WitnessBound (2 : ℝ) := by
  refine ⟨({1093, 3511} : Finset ℕ), ?_, ?_⟩
  · have hc : ({1093, 3511} : Finset ℕ).card = 2 := by decide
    rw [hc]
    norm_num
  · intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl
    all_goals constructor <;> decide

#print axioms SharpBounds.target_bound

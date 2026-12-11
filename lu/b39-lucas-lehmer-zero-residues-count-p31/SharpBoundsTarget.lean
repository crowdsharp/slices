import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

set_option maxRecDepth 4096

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lu/b39-lucas-lehmer-zero-residues-count-p31/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Odd Primes 3 ≤ p ≤ 31 Passing the Lucas–Lehmer Test s_{p−2} ≡ 0 (mod 2^p − 1): ≥ C (`|{3 <= p <= 31 prime : s_{p-2} % (2^p - 1) = 0, s_0=4, s_{k+1}=s_k^2-2}| >= C  (exact count = 7)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 3 31).filter (fun p => Nat.Prime p ∧ (Nat.iterate (fun s => (s ^ 2 + (2 ^ p - 1) - 2 % (2 ^ p - 1)) % (2 ^ p - 1)) (p - 2) 4) = 0)).card : ℕ) : ℝ)

theorem target_bound : target_pred (7) := by
  let S : Finset ℕ := {3, 5, 7, 13, 17, 19, 31}
  have hS : S ⊆ (Finset.Icc 3 31).filter (fun p => Nat.Prime p ∧ (Nat.iterate (fun s => (s ^ 2 + (2 ^ p - 1) - 2 % (2 ^ p - 1)) % (2 ^ p - 1)) (p - 2) 4) = 0) := by
    intro p hp
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (refine Finset.mem_filter.mpr ⟨by decide, by norm_num, ?_⟩; rfl)
  have hCard : S.card = 7 := by decide
  have h := Finset.card_le_card hS
  rw [hCard] at h
  unfold target_pred
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

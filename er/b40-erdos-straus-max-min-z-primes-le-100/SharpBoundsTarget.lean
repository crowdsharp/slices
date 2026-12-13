import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Insert

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/b40-erdos-straus-max-min-z-primes-le-100/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Uniform Ceiling max_{p≤100 Prime} min{z : 4/p = 1/x + 1/y + 1/z} ≤ C Across All Primes p ≤ 100 (`max_{p <= 100 prime} min{z : exists 1 <= x <= y <= z, 4/p = 1/x + 1/y + 1/z} <= C  (5000 -> sharp 2716 at p = 97)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ p ∈ (Finset.Icc 2 100).filter Nat.Prime, ∃ x y z : ℕ, 1 ≤ x ∧ x ≤ y ∧ y ≤ z ∧ 4 * x * y * z = p * (y * z + x * z + x * y) ∧ (z : ℝ) ≤ C

theorem target_bound : target_pred (2716) := by
  intro p hp
  have hs : (Finset.Icc 2 100).filter Nat.Prime = ({2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97} : Finset ℕ) := of_decide_eq_true rfl
  rw [hs] at hp
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨1, 2, 2, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 2, 3, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨2, 5, 10, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 4, 14, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 6, 33, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨4, 26, 52, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 17, 102, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨6, 38, 57, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 12, 138, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨8, 116, 232, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨16, 16, 248, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨10, 185, 370, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 123, 164, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨12, 172, 258, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 94, 329, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨14, 371, 742, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨30, 30, 885, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 122, 549, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨18, 402, 603, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 284, 355, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨20, 292, 730, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨21, 474, 1106, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨42, 42, 1743, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨24, 534, 712, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩
  · exact ⟨28, 194, 2716, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

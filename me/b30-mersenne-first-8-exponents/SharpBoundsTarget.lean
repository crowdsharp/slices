import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under me/b30-mersenne-first-8-exponents/ (exclude .lake/) -/


namespace SharpBounds

/-- Certified count `≥ C` of exponents `p ≤ 31` yielding a Mersenne prime `2^p - 1` (`C = 8` exact). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ (((Finset.Icc 2 31).filter (fun p => Nat.Prime (2 ^ p - 1))).card : ℝ)

private theorem prime_mersenne_list {p : ℕ} (h : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 ∨ p = 17 ∨ p = 19 ∨ p = 31) :
    (mersenne p).Prime := by
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · norm_num [mersenne]
  all_goals exact lucas_lehmer_sufficiency _ (by decide) (by norm_num)

theorem target_bound : target_pred (8) := by
  let S : Finset ℕ := {2, 3, 5, 7, 13, 17, 19, 31}
  have hs : S ⊆ (Finset.Icc 2 31).filter (fun p => (2 ^ p - 1).Prime) := by
    intro p hp
    have hl : p ∈ Finset.Icc 2 31 := by
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hp
      rw [Finset.mem_Icc]
      omega
    exact Finset.mem_filter.mpr ⟨hl, prime_mersenne_list (by
      simpa only [S, Finset.mem_insert, Finset.mem_singleton] using hp)⟩
  have he : S.card = 8 := by decide
  have h := Finset.card_le_card hs
  rw [he] at h
  unfold target_pred
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

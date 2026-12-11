import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Pow
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under su/b38-sums-three-nonneg-cubes-count-200-lower/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Count of Integers n ∈ [1, 200] Representable as a³ + b³ + c³ (a, b, c ≥ 0): ≥ C (`|{1 <= n <= 200 : exists a, b, c >= 0, a^3 + b^3 + c^3 = n}| >= C  (exact count = 47)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 200).filter (fun n => ∃ a ∈ Finset.Icc 0 6, ∃ b ∈ Finset.Icc 0 6, ∃ c ∈ Finset.Icc 0 6, a ^ 3 + b ^ 3 + c ^ 3 = n)).card : ℕ) : ℝ)

theorem target_bound : target_pred (47) := by
  let S : Finset ℕ := {1, 2, 3, 8, 9, 10, 16, 17, 24, 27, 28, 29, 35, 36, 43, 54, 55, 62, 64, 65, 66, 72, 73, 80, 81, 91, 92, 99, 118, 125, 126, 127, 128, 129, 133, 134, 136, 141, 152, 153, 155, 160, 179, 189, 190, 192, 197}
  let Q (n : ℕ) : Prop :=
    ∃ a ∈ Finset.Icc 0 6, ∃ b ∈ Finset.Icc 0 6, ∃ c ∈ Finset.Icc 0 6,
      a ^ 3 + b ^ 3 + c ^ 3 = n
  letI : DecidablePred Q := Classical.decPred Q
  have hS : S ⊆ (Finset.Icc 1 200).filter Q := by
    intro n hn
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 0, by decide, 1, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 1, by decide, 1, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 1, by decide, 1, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 0, by decide, 2, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 1, by decide, 2, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 1, by decide, 2, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 2, by decide, 2, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 2, by decide, 2, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 2, by decide, 2, by decide, 2, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 0, by decide, 3, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 1, by decide, 3, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 1, by decide, 3, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 2, by decide, 3, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 2, by decide, 3, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 2, by decide, 2, by decide, 3, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 3, by decide, 3, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 3, by decide, 3, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 2, by decide, 3, by decide, 3, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 0, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 1, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 1, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 2, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 2, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 2, by decide, 2, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 3, by decide, 3, by decide, 3, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 3, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 3, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 2, by decide, 3, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 3, by decide, 3, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 0, by decide, 5, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 1, by decide, 5, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 1, by decide, 5, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 4, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 4, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 2, by decide, 5, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 2, by decide, 5, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 2, by decide, 4, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 2, by decide, 2, by decide, 5, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 3, by decide, 5, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 3, by decide, 5, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 3, by decide, 4, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 2, by decide, 3, by decide, 5, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 3, by decide, 3, by decide, 5, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 0, by decide, 4, by decide, 5, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 1, by decide, 4, by decide, 5, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 4, by decide, 4, by decide, 4, by decide, rfl⟩
    · simp only [Finset.mem_filter]; exact ⟨by decide, 2, by decide, 4, by decide, 5, by decide, rfl⟩
  have hCard : S.card = 47 := by decide
  have h := Finset.card_le_card hS
  rw [hCard] at h
  unfold target_pred
  apply (Nat.cast_le (α := ℝ)).2
  refine h.trans (Finset.card_le_card ?_)
  intro n hn
  simpa only [Finset.mem_filter, Q] using hn

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

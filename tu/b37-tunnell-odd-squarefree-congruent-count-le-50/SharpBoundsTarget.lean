import Mathlib.Data.Int.Interval
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Squarefree
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

set_option maxRecDepth 4096
open Classical

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under tu/b37-tunnell-odd-squarefree-congruent-count-le-50/ (exclude .lake/) -/


namespace SharpBounds

/-- Count of Odd Squarefree Tunnell-Criterion Congruent Candidates n ≤ 50: #{2 A(n) = B(n)} ≥ C (`|{1 <= n <= 50 odd squarefree : 2 * #{2x^2+y^2+32z^2=n} = #{2x^2+y^2+8z^2=n}}| >= C  (exact count = 12)`). -/
def target_pred (C : ℝ) : Prop :=
  C ≤ ((((Finset.Icc 1 50).filter (fun n => n % 2 = 1 ∧ Squarefree n ∧ 2 * (((Finset.Icc (-6 : ℤ) 6 ×ˢ (Finset.Icc (-8 : ℤ) 8 ×ˢ Finset.Icc (-2 : ℤ) 2)).filter (fun t => 2 * t.1 ^ 2 + t.2.1 ^ 2 + 32 * t.2.2 ^ 2 = (n : ℤ))).card) = (((Finset.Icc (-6 : ℤ) 6 ×ˢ (Finset.Icc (-8 : ℤ) 8 ×ˢ Finset.Icc (-3 : ℤ) 3)).filter (fun t => 2 * t.1 ^ 2 + t.2.1 ^ 2 + 8 * t.2.2 ^ 2 = (n : ℤ))).card))).card : ℕ) : ℝ)

private def countA (n : ℤ) :=
  ((Finset.Icc (-6 : ℤ) 6 ×ˢ (Finset.Icc (-8 : ℤ) 8 ×ˢ Finset.Icc (-2 : ℤ) 2)).filter
      (fun t => 2 * t.1 ^ 2 + t.2.1 ^ 2 + 32 * t.2.2 ^ 2 = n)).card

private def countB (n : ℤ) :=
  ((Finset.Icc (-6 : ℤ) 6 ×ˢ (Finset.Icc (-8 : ℤ) 8 ×ˢ Finset.Icc (-3 : ℤ) 3)).filter
      (fun t => 2 * t.1 ^ 2 + t.2.1 ^ 2 + 8 * t.2.2 ^ 2 = n)).card

private theorem a5 : countA 5 = 0 := rfl
private theorem b5 : countB 5 = 0 := rfl
private theorem a7 : countA 7 = 0 := rfl
private theorem b7 : countB 7 = 0 := rfl
private theorem a13 : countA 13 = 0 := rfl
private theorem b13 : countB 13 = 0 := rfl
private theorem a15 : countA 15 = 0 := rfl
private theorem b15 : countB 15 = 0 := rfl
private theorem a21 : countA 21 = 0 := rfl
private theorem b21 : countB 21 = 0 := rfl
private theorem a23 : countA 23 = 0 := rfl
private theorem b23 : countB 23 = 0 := rfl
private theorem a29 : countA 29 = 0 := rfl
private theorem b29 : countB 29 = 0 := rfl
private theorem a31 : countA 31 = 0 := rfl
private theorem b31 : countB 31 = 0 := rfl
private theorem a37 : countA 37 = 0 := rfl
private theorem b37 : countB 37 = 0 := rfl
private theorem a39 : countA 39 = 0 := rfl
private theorem b39 : countB 39 = 0 := rfl
private theorem a41 : countA 41 = 16 := rfl
private theorem b41 : countB 41 = 32 := rfl
private theorem a47 : countA 47 = 0 := rfl
private theorem b47 : countB 47 = 0 := rfl

theorem target_bound : target_pred (12) := by
  let W : Finset ℤ := {5, 7, 13, 15, 21, 23, 29, 31, 37, 39, 41, 47}
  have hcard : W.card = 12 := rfl
  unfold target_pred
  have hsub : W ⊆ (Finset.Icc 1 50).filter
      (fun n => n % 2 = 1 ∧ Squarefree n ∧ 2 * countA n = countB n) := by
    intro n hn
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hn
    rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨by decide, by decide, by rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 5 by norm_num).squarefree, by rw [a5, b5]⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide, by rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 7 by norm_num).squarefree, by rw [a7, b7]⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide, by rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 13 by norm_num).squarefree, by rw [a13, b13]⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide, by rw [← Int.squarefree_natAbs]; exact (Nat.squarefree_mul (m := 3) (n := 5) (by decide)).mpr ⟨(show Nat.Prime 3 by norm_num).squarefree, (show Nat.Prime 5 by norm_num).squarefree⟩, by rw [a15, b15]⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide, by rw [← Int.squarefree_natAbs]; exact (Nat.squarefree_mul (m := 3) (n := 7) (by decide)).mpr ⟨(show Nat.Prime 3 by norm_num).squarefree, (show Nat.Prime 7 by norm_num).squarefree⟩, by rw [a21, b21]⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide, by rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 23 by norm_num).squarefree, by rw [a23, b23]⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide, by rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 29 by norm_num).squarefree, by rw [a29, b29]⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide, by rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 31 by norm_num).squarefree, by rw [a31, b31]⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide, by rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 37 by norm_num).squarefree, by rw [a37, b37]⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide, by rw [← Int.squarefree_natAbs]; exact (Nat.squarefree_mul (m := 3) (n := 13) (by decide)).mpr ⟨(show Nat.Prime 3 by norm_num).squarefree, (show Nat.Prime 13 by norm_num).squarefree⟩, by rw [a39, b39]⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide, by rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 41 by norm_num).squarefree, by rw [a41, b41]⟩
    · exact Finset.mem_filter.mpr ⟨by decide, by decide, by rw [← Int.squarefree_natAbs]; exact (show Nat.Prime 47 by norm_num).squarefree, by rw [a47, b47]⟩
  exact_mod_cast hcard ▸ Finset.card_le_card hsub

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

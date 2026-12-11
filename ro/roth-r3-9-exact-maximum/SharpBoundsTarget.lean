import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Exact Maximum 3-AP-Free Subset Size in {1,…,9} (r₃(9) = C = 5) (`roth-r3-9-exact-maximum`):
    Exact value r₃(9) = 5 attained by {1, 2, 6, 7, 9}. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ A : Finset ℕ, (∀ x ∈ A, 1 ≤ x ∧ x ≤ 9) →
    (∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, a + c = 2 * b → a = b) →
    (A.card : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
set_option maxHeartbeats 1600000 in
theorem target_bound : target_pred (5) := by
  classical
  refine ⟨by norm_num, ?_⟩
  intro A range free
  let f (n : ℕ) : ℕ := if n ∈ A then 1 else 0
  have fb (n : ℕ) : f n ≤ 1 := by
    dsimp [f]
    split_ifs <;> omega
  have trip (a b c : ℕ) (e : a+c=2*b) (ne : a≠b) :
      f a+f b+f c ≤ 2 := by
    dsimp [f]
    split_ifs with ha hb hc
    · exact False.elim (ne (free a ha b hb c hc e))
    all_goals omega
  have hcount : A.card = ∑ n ∈ Finset.Icc 1 9, f n := by
    rw [← Finset.card_filter]
    congr 1
    ext i
    simp only [Finset.mem_filter,Finset.mem_Icc]
    exact ⟨fun hi => ⟨range i hi, hi⟩,And.right⟩
  have i9 : Finset.Icc 1 9 = ({1,2,3,4,5,6,7,8,9}:Finset ℕ) := by decide
  have e : A.card = f 1+f 2+f 3+f 4+f 5+f 6+f 7+f 8+f 9 := by
    rw [hcount,i9]
    norm_num [Finset.sum_insert]
    ring
  apply (Nat.cast_le (α:=ℝ)).2
  change A.card ≤ 5
  have b1 := fb 1
  have b2 := fb 2
  have b3 := fb 3
  have b4 := fb 4
  have b5 := fb 5
  have b6 := fb 6
  have b7 := fb 7
  have b8 := fb 8
  have b9 := fb 9
  have p1_2_3 := trip 1 2 3 (by decide) (by decide)
  have p2_3_4 := trip 2 3 4 (by decide) (by decide)
  have p1_3_5 := trip 1 3 5 (by decide) (by decide)
  have p3_4_5 := trip 3 4 5 (by decide) (by decide)
  have p2_4_6 := trip 2 4 6 (by decide) (by decide)
  have p1_4_7 := trip 1 4 7 (by decide) (by decide)
  have p4_5_6 := trip 4 5 6 (by decide) (by decide)
  have p3_5_7 := trip 3 5 7 (by decide) (by decide)
  have p2_5_8 := trip 2 5 8 (by decide) (by decide)
  have p1_5_9 := trip 1 5 9 (by decide) (by decide)
  have p5_6_7 := trip 5 6 7 (by decide) (by decide)
  have p4_6_8 := trip 4 6 8 (by decide) (by decide)
  have p3_6_9 := trip 3 6 9 (by decide) (by decide)
  have p6_7_8 := trip 6 7 8 (by decide) (by decide)
  have p5_7_9 := trip 5 7 9 (by decide) (by decide)
  have p7_8_9 := trip 7 8 9 (by decide) (by decide)
  omega
end SharpBounds

#print axioms SharpBounds.target_bound

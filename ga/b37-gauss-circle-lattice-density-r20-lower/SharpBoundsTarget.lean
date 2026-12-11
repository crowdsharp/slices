import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Gauss Circle Lattice-Point Ratio #{(x, y) ∈ ℤ² : x² + y² ≤ 400} / 400 ≥ C (`|{(x, y) in Z^2 : x^2 + y^2 <= 20^2}| / 400 >= C  (1257 / 400 = 3.1425)`). -/
def target_pred (C : ℝ) : Prop :=
  C * 400 ≤ ((((Finset.Icc (-20 : ℤ) 20 ×ˢ Finset.Icc (-20 : ℤ) 20).filter (fun xy => xy.1 ^ 2 + xy.2 ^ 2 ≤ 400)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private def rowRadius (x : ℤ) : ℤ :=
  if x = -20 then 0 else
  if x = -19 then 6 else
  if x = -18 then 8 else
  if x = -17 then 10 else
  if x = -16 then 12 else
  if x = -15 then 13 else
  if x = -14 then 14 else
  if x = -13 then 15 else
  if x = -12 then 16 else
  if x = -11 then 16 else
  if x = -10 then 17 else
  if x = -9 then 17 else
  if x = -8 then 18 else
  if x = -7 then 18 else
  if x = -6 then 19 else
  if x = -5 then 19 else
  if x = -4 then 19 else
  if x = -3 then 19 else
  if x = -2 then 19 else
  if x = -1 then 19 else
  if x = 0 then 20 else
  if x = 1 then 19 else
  if x = 2 then 19 else
  if x = 3 then 19 else
  if x = 4 then 19 else
  if x = 5 then 19 else
  if x = 6 then 19 else
  if x = 7 then 18 else
  if x = 8 then 18 else
  if x = 9 then 17 else
  if x = 10 then 17 else
  if x = 11 then 16 else
  if x = 12 then 16 else
  if x = 13 then 15 else
  if x = 14 then 14 else
  if x = 15 then 13 else
  if x = 16 then 12 else
  if x = 17 then 10 else
  if x = 18 then 8 else
  if x = 19 then 6 else 0
private def fiber (x : ℤ) : Finset (ℤ × ℤ) :=
  ({x} : Finset ℤ) ×ˢ Finset.Icc (-rowRadius x) (rowRadius x)

private theorem fiberCard :
    (∑ x ∈ Finset.Icc (-20 : ℤ) 20, (fiber x).card) = 1257 := by decide +kernel

private theorem fiberBound (x : ℤ) (hx : x ∈ Finset.Icc (-20) 20) :
    0 ≤ rowRadius x ∧ rowRadius x ≤ 20 ∧ x^2 + (rowRadius x)^2 ≤ 400 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hx
  interval_cases x <;> norm_num [rowRadius]


set_option maxHeartbeats 800000 in
theorem target_bound : target_pred (1257/400 : ℝ) := by
  let F := (Finset.Icc (-20 : ℤ) 20).biUnion fiber
  have hdis : (↑(Finset.Icc (-20 : ℤ) 20) : Set ℤ).PairwiseDisjoint fiber := by
    intro i _ j _ hij
    refine Finset.disjoint_left.mpr ?_
    intro p hip hjp
    have hi := Finset.mem_singleton.mp (Finset.mem_product.mp hip).1
    have hj := Finset.mem_singleton.mp (Finset.mem_product.mp hjp).1
    exact hij (hi.symm.trans hj)
  have hcard : F.card = 1257 := by
    unfold F
    rw [Finset.card_biUnion hdis, fiberCard]
  unfold target_pred
  have hsub : F ⊆ (Finset.Icc (-20 : ℤ) 20 ×ˢ Finset.Icc (-20 : ℤ) 20).filter
       (fun xy => xy.1^2 + xy.2^2 ≤ 400) := by
    intro p hp
    obtain ⟨x,hx,hxp⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨hpx,hpy⟩ := Finset.mem_product.mp hxp
    have h := Finset.mem_singleton.mp hpx
    obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hpy
    obtain ⟨hr,h20,h400⟩ := fiberBound x hx
    have hs : p.2^2 ≤ (rowRadius x)^2 := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr hu)
        (show 0 ≤ p.2 + rowRadius x by omega)]
    refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨(by simpa only [h] using hx), ?_⟩, ?_⟩
    · exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [h]
      linarith
  have hh := Finset.card_le_card hsub
  rw [hcard] at hh
  have hc := (Nat.cast_le (α := ℝ)).2 hh
  norm_num at hc ⊢
  exact hc
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

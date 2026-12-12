import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Gauss Circle Lattice-Point Ratio #{(x, y) ∈ ℤ² : x² + y² ≤ 400} / 400 ≥ C (`|{(x, y) in Z^2 : x^2 + y^2 <= 20^2}| / 400 >= C  (1257 / 400 = 3.1425)`). -/
def target_pred (C : ℝ) : Prop :=
  C * 400 ≤ ((((Finset.Icc (-20 : ℤ) 20 ×ˢ Finset.Icc (-20 : ℤ) 20).filter (fun xy => xy.1 ^ 2 + xy.2 ^ 2 ≤ 400)).card : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private def radii : List ℕ :=
  [20, 19, 19, 19, 19, 19, 19, 18, 18, 17, 17, 16, 16, 15, 14, 13, 12, 10, 8, 6, 0]

private def rowRadius (x : ℤ) : ℤ := ((radii[x.natAbs]?).getD 0 : ℕ)

private def fiber (x : ℤ) : Finset (ℤ × ℤ) :=
  ({x} : Finset ℤ) ×ˢ Finset.Icc (-rowRadius x) (rowRadius x)

private theorem fiberCard :
    (∑ x ∈ Finset.Icc (-20 : ℤ) 20, (fiber x).card) = 1257 := by
  simp_rw [fiber, Finset.card_product, Finset.card_singleton, one_mul, Int.card_Icc]
  decide +kernel

private theorem fiberBound (x : ℤ) (hx : x ∈ Finset.Icc (-20) 20) :
    0 ≤ rowRadius x ∧ rowRadius x ≤ 20 ∧ x^2 + (rowRadius x)^2 ≤ 400 := by
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hx
  interval_cases x <;> norm_num [rowRadius, radii]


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

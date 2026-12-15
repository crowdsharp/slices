import GaussCircleDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace GaussCircleDag.FourQuadrantSymmetryMod4Witness


private theorem sum_reflected (R : ℕ) (g : ℤ → ℕ) (hg : ∀ a, g (-a) = g a) :
    ∑ a ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), g a =
      g 0 + 2 * ∑ a ∈ Finset.Icc (1 : ℤ) (R : ℤ), g a := by
  let P := Finset.Icc (1 : ℤ) (R : ℤ)
  let e : ℤ ↪ ℤ := ⟨fun a => -a, fun _ _ h => neg_injective h⟩
  have hneg (a : ℤ) : a ∈ P.map e ↔ -(R : ℤ) ≤ a ∧ a < 0 := by
    constructor
    · intro ha
      obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp ha
      have hh := Finset.mem_Icc.mp hb
      change -(R : ℤ) ≤ -b ∧ -b < 0
      omega
    · intro ha
      refine Finset.mem_map.mpr ⟨-a, Finset.mem_Icc.mpr ?_, ?_⟩
      · omega
      · change -(-a) = a
        simp
  have hP0 : (0 : ℤ) ∉ P := by simp [P]
  have hI : Finset.Icc (-(R : ℤ)) (R : ℤ) = insert 0 P ∪ P.map e := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_insert, hneg, P]
    have : (0 : ℤ) ≤ R := by positivity
    omega
  have hD : Disjoint (insert 0 P) (P.map e) := by
    apply Finset.disjoint_left.mpr
    intro a ha hb
    have hnon : 0 ≤ a := by
      rcases Finset.mem_insert.mp ha with rfl | hh
      · exact le_rfl
      · exact le_trans (by norm_num) (Finset.mem_Icc.mp hh).1
    exact (not_lt_of_ge hnon) (hneg a |>.mp hb).2
  rw [hI, Finset.sum_union hD, Finset.sum_insert hP0, Finset.sum_map]
  have hr : (∑ x ∈ P, g (e x)) = ∑ x ∈ P, g x := Finset.sum_congr rfl (fun x _ => hg x)
  rw [hr]
  change g 0 + (∑ x ∈ P, g x) + (∑ x ∈ P, g x) = g 0 + 2 * (∑ x ∈ P, g x)
  omega

private def circleIndicator (R : ℕ) (x y : ℤ) : ℕ :=
  if x ^ 2 + y ^ 2 ≤ (R : ℤ) ^ 2 then 1 else 0

private theorem card_as_sum (R : ℕ) (I : Finset ℤ) :
    ((I ×ˢ I).filter (fun p => p.1 ^ 2 + p.2 ^ 2 ≤ (R : ℤ) ^ 2)).card =
    ∑ x ∈ I, ∑ y ∈ I, circleIndicator R x y := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, Finset.sum_product]
  rfl

private theorem y_sum_reflected (R : ℕ) (x : ℤ) :
    ∑ y ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), circleIndicator R x y =
    circleIndicator R x 0 + 2 * ∑ y ∈ Finset.Icc (1 : ℤ) (R : ℤ), circleIndicator R x y := by
  exact sum_reflected R _ (by intro y; simp [circleIndicator, pow_two])

theorem four_quadrant_gauss_circle_ok : GaussCircleDag.Specs.FourQuadrantSymmetryMod4WitnessSpec := by
  intro R
  let I := Finset.Icc (-(R : ℤ)) (R : ℤ)
  let P := Finset.Icc (1 : ℤ) (R : ℤ)
  have hcard : P.card = R := by simp [P]
  have ha (x : ℤ) (hx : x ∈ P) : circleIndicator R x 0 = 1 := by
    have h := Finset.mem_Icc.mp hx
    have hs : x ^ 2 ≤ (R : ℤ) ^ 2 := by
      rw [pow_two, pow_two]
      exact mul_le_mul h.2 h.2 (by omega) (by positivity)
    simp [circleIndicator, hs]
  have hb (y : ℤ) (hy : y ∈ P) : circleIndicator R 0 y = 1 := by
    simpa [circleIndicator, add_comm] using ha y hy
  have hx : (∑ x ∈ I, ∑ y ∈ I, circleIndicator R x y) =
      (∑ y ∈ I, circleIndicator R 0 y) +
      2 * (∑ x ∈ P, ∑ y ∈ I, circleIndicator R x y) :=
    sum_reflected R _ (by intro x; simp [circleIndicator, pow_two])
  have hZero : (∑ y ∈ I, circleIndicator R 0 y) = 1 + 2 * R := by
    change (∑ y ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), _) = _
    rw [y_sum_reflected, Finset.sum_congr rfl hb]
    simp [circleIndicator, P, hcard]
  have hPos : (∑ x ∈ P, ∑ y ∈ I, circleIndicator R x y) =
      R + 2 * ∑ x ∈ P, ∑ y ∈ P, circleIndicator R x y := by
    simp only [I, y_sum_reflected, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [Finset.sum_congr (s₁ := P) rfl ha]
    simp [hcard, P]
  unfold Specs.circleLatticeCount
  rw [card_as_sum, card_as_sum]
  change (∑ x ∈ I, ∑ y ∈ I, circleIndicator R x y) =
    1 + 4 * R + 4 * ∑ x ∈ P, ∑ y ∈ P, circleIndicator R x y
  rw [hx, hZero, hPos]
  omega

end GaussCircleDag.FourQuadrantSymmetryMod4Witness

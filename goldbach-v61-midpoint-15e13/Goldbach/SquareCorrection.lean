import Goldbach.CompactOverlap

/-! Exact cancellation turns the unrestricted-cofactor expression into a
square-dilation correction. The correction depends on squared weights only. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP

/-- A finite product of commuting dilation operators. -/
def dilationSum (B : Finset ℕ) (w t : ℕ → ℝ) (F : ℝ → ℝ) (W : ℝ) : ℝ :=
  ∑ d ∈ B.powerset, (∏ p ∈ d, w p) * F (W/(∏ p ∈ d, t p))

theorem dilationSum_empty (w t : ℕ → ℝ) (F : ℝ → ℝ) (W : ℝ) :
    dilationSum ∅ w t F W = F W := by simp [dilationSum]

theorem dilationSum_insert {B : Finset ℕ} {p : ℕ} (hp : p ∉ B)
    (w t : ℕ → ℝ) (F : ℝ → ℝ) (W : ℝ) :
    dilationSum (insert p B) w t F W =
      dilationSum B w t F W + w p * dilationSum B w t F (W/t p) := by
  unfold dilationSum
  rw [Finset.sum_powerset_insert hp, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro d hd
  have hpd : p ∉ d := fun hm => hp (Finset.mem_powerset.mp hd hm)
  rw [Finset.prod_insert hpd, Finset.prod_insert hpd, div_div]
  ring

/-- Dilation commutes with every finite subset transform. -/
theorem dilationSum_add_dilate (B : Finset ℕ) (w t : ℕ → ℝ)
    (F : ℝ → ℝ) (c a W : ℝ) :
    dilationSum B w t (fun x => F x + c*F (x/a)) W =
      dilationSum B w t F W + c*dilationSum B w t F (W/a) := by
  unfold dilationSum
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d hd
  dsimp only
  rw [div_div, div_div, mul_comm (∏ p ∈ d, t p) a]
  ring

theorem unrestrictedIE_eq_dilation (P B : Finset ℕ) (h : ℕ → ℝ) (W : ℝ) :
    unrestrictedIE P B h W =
      dilationSum B (fun p => -h p) (fun p => (p : ℝ)) (supportSum P h) W := by
  unfold unrestrictedIE dilationSum
  simp only [Finset.prod_neg]

/-- (1-h D_p)(1+h D_p)=1-h^2 D_(p^2), for every removed prime.
This is an exact finite identity, including all repeated-prime corrections. -/
theorem unrestrictedIE_union_square (P B : Finset ℕ) (hdis : Disjoint P B)
    (hpos : ∀ p ∈ P ∪ B, 0 < p) (h : ℕ → ℝ) (W : ℝ) :
    unrestrictedIE (P ∪ B) B h W =
      dilationSum B (fun p => -(h p)^2) (fun p => (p : ℝ)^2) (supportSum P h) W := by
  induction B using Finset.induction_on generalizing W with
  | empty => simp [unrestrictedIE, dilationSum]
  | @insert p B hp ih =>
    have hdisB : Disjoint P B := hdis.mono_right (Finset.subset_insert _ _)
    have hpP : p ∉ P := fun hpm => Finset.disjoint_left.mp hdis hpm (by simp)
    have hpPB : p ∉ P ∪ B := by simp [hpP,hp]
    have hp0 : 0 < p := hpos p (by simp)
    have hposB : ∀ q ∈ P ∪ B, 0 < q := by
      intro q hq
      exact hpos q (by simpa only [Finset.mem_union, Finset.mem_insert] using
        (show q ∈ P ∨ q=p ∨ q ∈ B from (Finset.mem_union.mp hq).imp_right Or.inr))
    have hfun : supportSum (P ∪ insert p B) h =
        fun x => supportSum (P ∪ B) h x + h p*supportSum (P ∪ B) h (x/(p : ℝ)) := by
      funext x
      rw [Finset.union_insert, supportSum_insert hpPB hp0]
    have hih : dilationSum B (fun q => -h q) (fun q => (q : ℝ)) (supportSum (P ∪ B) h) =
        dilationSum B (fun q => -(h q)^2) (fun q => (q : ℝ)^2) (supportSum P h) := by
      funext x
      rw [← unrestrictedIE_eq_dilation]
      exact ih hdisB hposB x
    rw [unrestrictedIE_eq_dilation, dilationSum_insert hp, hfun,
      dilationSum_add_dilate, dilationSum_add_dilate, hih, dilationSum_insert hp]
    rw [div_div, ← pow_two]
    ring

/-- The unrestricted expression equals a square correction of the desired sum. -/
theorem unrestrictedIE_square_identity {P B : Finset ℕ} (hB : B ⊆ P)
    (hp : ∀ p ∈ P, 0 < p) (h : ℕ → ℝ) (W : ℝ) :
    unrestrictedIE P B h W =
      dilationSum B (fun p => -(h p)^2) (fun p => (p : ℝ)^2) (supportSum (P \ B) h) W := by
  have he : (P \ B) ∪ B = P := Finset.sdiff_union_of_subset hB
  have hpos : ∀ p ∈ (P \ B) ∪ B, 0 < p := by simpa only [he] using hp
  have hi := unrestrictedIE_union_square (P \ B) B Finset.sdiff_disjoint hpos h W
  simpa only [he] using hi

end LogDP
end Goldbach

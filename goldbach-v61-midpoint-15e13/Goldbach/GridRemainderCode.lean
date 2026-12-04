import Goldbach.GridQuotientTicks
import Goldbach.GridNormalizedRemainder

/-! Outward interval evaluation in the source's multiplication order,
followed by division by a positive global density lower certificate. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace LogGridDP
open FixedPoint LogDP ArithmeticSupports

def remainderCode (s v r k : ℤ) : Interval :=
  mulCode s (mulCode s (mulCode s (exact s 2) (squareNonneg s ⟨0,v⟩)) (point r))
    (squareNonneg s ⟨0,k⟩)

theorem upper_box_contains {s a : ℤ} (hs : 0 < s) {x : ℝ} (hx : 0 ≤ x)
    (ha : x ≤ (a : ℝ)/(s : ℝ)) : Contains s ⟨0,a⟩ x := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  refine ⟨?_,?_⟩
  · simpa using mul_nonneg hsR.le hx
  · simpa only [mul_comm] using (le_div_iff₀ hsR).mp ha

theorem remainderCode_upper {s v r k : ℤ} (hs : 0 < s) {x y : ℝ}
    (hx : 0 ≤ x) (hv : x ≤ (v : ℝ)/(s : ℝ))
    (hy : 0 ≤ y) (hk : y ≤ (k : ℝ)/(s : ℝ)) :
    2*x^2*((r : ℝ)/(s : ℝ))*y^2 ≤ ((remainderCode s v r k).hi : ℝ)/(s : ℝ) := by
  have hc := mulCode_sound hs
    (mulCode_sound hs (mulCode_sound hs (exact_sound s 2)
      (squareNonneg_sound hs (by norm_num : (0 : ℤ) ≤ 0) (upper_box_contains hs hx hv)))
      (point_sound hs r))
    (squareNonneg_sound hs (by norm_num : (0 : ℤ) ≤ 0) (upper_box_contains hs hy hk))
  exact (contains_bounds hs hc).2

theorem normalized_remainder_ticks (M q : ℕ) {P T : Finset ℕ} (hPT : P ⊆ T)
    (hT : ∀ p ∈ T, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 1 ≤ W)
    {s u b v r t : ℤ} (hs : 0 < s) (hu : 0 ≤ u) (hb : 0 < b) (ht : 0 < t)
    (hB : (b : ℝ)/(s : ℝ) ≤ normalizedJ P W) (hQ : Q P W ≤ (u : ℝ)/(s : ℝ))
    (hV : sieveDensity P ≤ (v : ℝ)/(s : ℝ))
    (hR : goldbachJLoss M P ≤ (r : ℝ)/(s : ℝ))
    (hTlow : (t : ℝ)/(s : ℝ) ≤ sieveDensity T) :
    (nu M q : ℝ)*(goldbachUpsilon M P W)^2/goldbachDensity M T ≤
      ((remainderCode s v r (quotientUpper s u b)).hi : ℝ)/(t : ℝ) := by
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hP : ∀ p ∈ P, 5 ≤ p := fun p hp => (hT p (hPT hp)).2
  have hbaseP := sieveDensity_pos (fun p hp => by have := hP p hp; omega)
  have hbaseT := sieveDensity_pos (fun p hp => by have := (hT p hp).2; omega)
  have huR : (0 : ℝ) ≤ (u : ℝ)/(s : ℝ) := div_nonneg (by exact_mod_cast hu) hsR.le
  have hy : 0 ≤ ((u : ℝ)/(s : ℝ))/((b : ℝ)/(s : ℝ)) := div_nonneg huR (div_pos hbR hsR).le
  have hk := scaled_quotient_upper hs hb huR le_rfl (le_refl ((b : ℝ)/(s : ℝ)))
  have hc := remainderCode_upper (r := r) hs hbaseP.le hV hy hk
  have hR0 : 0 ≤ (r : ℝ)/(s : ℝ) := by
    have h := (one_le_goldbachJLoss M hP).trans hR
    linarith
  have hc0 : 0 ≤ ((remainderCode s v r (quotientUpper s u b)).hi : ℝ)/(s : ℝ) :=
    (by positivity : (0 : ℝ) ≤ 2*(sieveDensity P)^2*((r : ℝ)/(s : ℝ))*
      (((u : ℝ)/(s : ℝ))/((b : ℝ)/(s : ℝ)))^2).trans hc
  calc
    _ ≤ (2*(sieveDensity P)^2*((r : ℝ)/(s : ℝ))*
        (((u : ℝ)/(s : ℝ))/((b : ℝ)/(s : ℝ)))^2)/sieveDensity T :=
      normalized_selberg_remainder M q hPT hT hW (div_pos hbR hsR) hB hQ hR
    _ ≤ (((remainderCode s v r (quotientUpper s u b)).hi : ℝ)/(s : ℝ))/sieveDensity T :=
      div_le_div_of_nonneg_right hc hbaseT.le
    _ ≤ (((remainderCode s v r (quotientUpper s u b)).hi : ℝ)/(s : ℝ))/((t : ℝ)/(s : ℝ)) :=
      div_le_div_of_nonneg_left hc0 (div_pos htR hsR) hTlow
    _ = _ := by field_simp

end LogGridDP
end Goldbach

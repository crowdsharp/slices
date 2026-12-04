import Count98

namespace TwinBrunSieve.Certificate99
open Certificate76 Certificate90Fourier MeasureTheory Set
set_option maxHeartbeats 1000000

/-- A cell certificate bounds the side-count ratio for every larger log length. -/
theorem side_ratio_cell {l L s b a A B e : ℝ}
    (hL : L≤l) (hLa : 0<L+a) (hB : 0≤B) (hAB : B≤A)
    (ha : a≤0) (hs : 0<s) (hsb : s≤b) (hlog : a≤Real.log s)
    (he : 0≤e)
    (hat : b*(L*(A-B)-a*(2*L+B)) ≤ e*(L+a)*(L+a+B))
    (hder : b*(A-B-2*a) ≤ e*(2*L+2*a+B)) :
    s*l*(l+A)/((l+Real.log s)*(l+Real.log s+B)) ≤ s+e := by
  have hl : 0<l := by linarith only [hL,hLa,ha]
  have hla : 0<l+a := by linarith only [hL,hLa]
  have hls : 0<l+Real.log s := by linarith only [hla,hlog]
  have hden : 0<(l+Real.log s)*(l+Real.log s+B) := mul_pos hls (by linarith)
  have hpoly : b*(l*(A-B)-a*(2*l+B)) ≤ e*(l+a)*(l+a+B) := by
    have hh := mul_le_mul_of_nonneg_right hder (sub_nonneg.mpr hL)
    have hq := mul_nonneg he (sq_nonneg (l-L))
    nlinarith only [hat,hh,hq]
  have hcoef : 0≤l*(A-B)-a*(2*l+B) := by
    have hx := mul_nonneg hl.le (sub_nonneg.mpr hAB)
    have hy := mul_nonpos_of_nonpos_of_nonneg ha (show 0≤2*l+B by linarith)
    linarith only [hx,hy]
  have hnum : s*(l*(A-B)-Real.log s*(2*l+B)-(Real.log s)^2) ≤
      b*(l*(A-B)-a*(2*l+B)) := by
    have hh := mul_le_mul_of_nonneg_left hlog (show 0≤s*(2*l+B) by positivity)
    have hb := mul_le_mul_of_nonneg_right hsb hcoef
    have hn := mul_nonneg hs.le (sq_nonneg (Real.log s))
    nlinarith only [hh,hb,hn]
  have hcomp : (l+a)*(l+a+B) ≤ (l+Real.log s)*(l+Real.log s+B) :=
    mul_le_mul (by linarith only [hlog]) (by linarith only [hlog])
      (by linarith only [hla,hB]) hls.le
  have hfinal := mul_le_mul_of_nonneg_left hcomp he
  rw [div_le_iff₀ hden]
  nlinarith only [hnum,hpoly,hfinal]

/-- A varying side-count bound yields a varying two-sided CDF bound. -/
theorem discrepancy_at_of_sides {x y t e f : ℝ} (hx : 0≤x) (hy : 0<y)
    (ht : t∈Ioo (0:ℝ) 1) (hz : 0 < intervalMass x y)
    (hleft : intervalMass x (t*y) ≤ (t+e)*intervalMass x y)
    (hright : intervalMass (x+t*y) ((1-t)*y) ≤ (1-t+f)*intervalMass x y) :
    |twinShare x y t-t| ≤ max e f := by
  have he := intervalMass_add (x:=x) (mul_nonneg ht.1.le hy.le)
    (mul_nonneg (sub_nonneg.mpr ht.2.le) hy.le)
  rw [show t*y+(1-t)*y=y by ring] at he
  rw [twinShare_eq hx hy ⟨ht.1.le,ht.2.le⟩,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_div_iff₀ hz]
    have hm := mul_le_mul_of_nonneg_right (le_max_right e f) hz.le
    nlinarith only [he,hright,hm]
  · rw [sub_le_iff_le_add,div_le_iff₀ hz]
    have hm := mul_le_mul_of_nonneg_right (le_max_left e f) hz.le
    nlinarith only [hleft,hm]
end TwinBrunSieve.Certificate99

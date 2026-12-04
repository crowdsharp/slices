import Pass67Bands
import Pass44MeshEvaluator

namespace TwinBrunSieve.Certificate68
open Certificate43 Certificate44

/-- All quadrature boxes have six decimal places. -/
def scale : ℤ := 1000000
theorem scale_pos : 0 < scale := by decide

def divNat (X : Box) (d : ℕ) : Box := ⟨X.lo / d, ceilDiv X.hi d⟩

theorem divNat_sound {X : Box} {x : ℝ} (hx : Contains scale X x) {d : ℕ} (hd : 0 < d) :
    Contains scale (divNat X d) (x/d) := by
  have h := fracPos_contains (S := (1:ℤ)) (by decide) (q := (d:ℤ)) (by exact_mod_cast hd) X.lo
  have h' := fracPos_contains (S := (1:ℤ)) (by decide) (q := (d:ℤ)) (by exact_mod_cast hd) X.hi
  simp [Contains,fracPos] at h h'
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  change ((X.lo / (d:ℤ):ℤ):ℝ)/scale ≤ x/d ∧ x/d ≤ ((ceilDiv X.hi d:ℤ):ℝ)/scale
  obtain ⟨hx1,hx2⟩ := hx
  norm_num [scale] at hx1 hx2 ⊢
  constructor
  · apply (le_div_iff₀ hd').mpr
    have h1 := (le_div_iff₀ hd').mp h.1
    linarith only [h1,hx1]
  · apply (div_le_iff₀ hd').mpr
    have h2 := (div_le_iff₀ hd').mp h'.2
    linarith only [h2,hx2]

/-- Horner evaluation of the even Taylor polynomial (m=0) or of sin(x)/x (m=1). -/
noncomputable def poly (z : ℝ) (m j : ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => 1-z*poly z m (j+1) n / ((2*j+m+2)*(2*j+m+1) : ℕ)

def polyBox (Z : Box) (m j : ℕ) : ℕ → Box
  | 0 => point scale 1
  | n+1 => sub (point scale 1) (divNat (mul scale Z (polyBox Z m (j+1) n)) ((2*j+m+2)*(2*j+m+1)))

theorem polyBox_sound {Z : Box} {z : ℝ} (hz : Contains scale Z z) (m j n : ℕ) :
    Contains scale (polyBox Z m j n) (poly z m j n) := by
  induction n generalizing j with
  | zero => simpa [polyBox,poly] using point_contains scale_pos (1:ℤ)
  | succ n ih =>
    simpa only [polyBox,poly,Int.cast_one] using sub_contains (point_contains scale_pos (1:ℤ))
      (divNat_sound (mul_contains scale_pos hz (ih (j+1))) (by positivity : 0 < (2*j+m+2)*(2*j+m+1)))

private theorem cos_polynomial (x : ℝ) : cosTaylor 17 x = poly (x^2) 0 0 8 := by
  norm_num [cosTaylor,poly,Finset.sum_range_succ,trigCoeff,Nat.factorial]
  <;> ring

private theorem sin_polynomial (x : ℝ) : sinTaylor 18 x = x*poly (x^2) 1 0 8 := by
  norm_num [sinTaylor,poly,Finset.sum_range_succ,trigCoeff,Nat.factorial]
  <;> ring

theorem cosine_error {x : ℝ} (hx : 0 < x) (hu : x ≤ 4.5) :
    |Real.cos x - poly (x^2) 0 0 8| ≤ 1/10000 := by
  have h := cos_taylor_error 17 hx
  rw [cos_polynomial] at h
  apply h.trans
  have h18 := pow_le_pow_left₀ hx.le hu 18
  norm_num [Nat.factorial] at h18 ⊢
  linarith only [h18]

theorem sinc_error {x : ℝ} (hx : 0 < x) (hu : x ≤ 4.5) :
    |Real.sin x/x - poly (x^2) 1 0 8| ≤ 1/10000 := by
  have h := sin_taylor_error 18 hx
  rw [sin_polynomial] at h
  rw [show Real.sin x/x - poly (x^2) 1 0 8 = (Real.sin x-x*poly (x^2) 1 0 8)/x by field_simp,
    abs_div,abs_of_pos hx,(div_le_iff₀ hx)]
  apply h.trans
  have h18 := pow_le_pow_left₀ hx.le hu 18
  have h19 := mul_le_mul_of_nonneg_right h18 hx.le
  norm_num [Nat.factorial] at h19 ⊢
  nlinarith only [h19,hx]

def padded (X : Box) : Box := ⟨X.lo-100,X.hi+100⟩

theorem padded_sound {X : Box} {x y : ℝ} (hx : Contains scale X x) (hy : |y-x| ≤ 1/10000) :
    Contains scale (padded X) y := by
  obtain ⟨hl,hu⟩ := hx
  change ((X.lo-100:ℤ):ℝ)/scale ≤ y ∧ y ≤ ((X.hi+100:ℤ):ℝ)/scale
  norm_num [scale] at hl hu ⊢
  constructor <;> linarith [(abs_le.mp hy).1,(abs_le.mp hy).2]

end TwinBrunSieve.Certificate68

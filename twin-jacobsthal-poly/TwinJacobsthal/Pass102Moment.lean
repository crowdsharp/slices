import Goldbach.NormalizedJ

open scoped BigOperators
open Goldbach Goldbach.LogDP
namespace TwinJacobsthal.Pass102
noncomputable section

def mean (P : Finset ℕ) : ℝ := ∑ p ∈ P, 2/(p:ℝ)*Real.log p
def variance (P : Finset ℕ) : ℝ := ∑ p ∈ P, (2/(p:ℝ))*(1-2/(p:ℝ))*(Real.log p)^2

/-- A shifted second-moment inequality for the normalized subset-product distribution. -/
theorem shifted_tail (P : Finset ℕ) (hp : ∀ p ∈ P, 3≤p) {W : ℝ} (hW : 0<W)
    (b : ℝ) : (1-normalizedJ P W)*(max 0 (Real.log W-b))^2 ≤
      variance P+(mean P-b)^2 := by
  classical
  induction P using Finset.induction_on generalizing W b with
  | empty =>
    by_cases h : 1≤W
    · simp [normalizedJ,LogDP.sieveDensity,supportSum,h,variance,mean] <;> positivity
    · have hl := Real.log_nonpos hW.le (le_of_not_ge h)
      have hm : max 0 (Real.log W-b) ≤ |b| := max_le (abs_nonneg _) (by linarith [neg_abs_le b])
      have hh := pow_le_pow_left₀ (le_max_left 0 _) hm 2
      simpa [normalizedJ,LogDP.sieveDensity,supportSum,h,variance,mean,sq_abs] using hh
  | @insert p P hnot ih =>
    let a := 2/(p:ℝ)
    let l := Real.log (p:ℝ)
    have hp3 := hp p (by simp)
    have hp0 : (0:ℝ)<p := by exact_mod_cast (show 0<p by omega)
    have ha : 0≤a := by dsimp [a]; positivity
    have hd : 0≤1-a := (density_factor_pos hp3).le
    have hP : ∀ r∈P, 3≤r := fun r hr => hp r (Finset.mem_insert_of_mem hr)
    have hA := ih hP hW b
    have hB := ih hP (div_pos hW hp0) (b-l)
    rw [Real.log_div hW.ne' hp0.ne',show Real.log W-Real.log p-(b-l)=Real.log W-b by dsimp [l]; ring] at hB
    have hrec : normalizedJ (insert p P) W =
        (1-a)*normalizedJ P W+a*normalizedJ P (W/p) := by
      rw [normalizedJ_insert hnot hp3]
      unfold normalizedJ a
      ring
    rw [hrec,variance,mean,Finset.sum_insert hnot,Finset.sum_insert hnot]
    change _ ≤ a*(1-a)*l^2+variance P+(a*l+mean P-b)^2
    convert add_le_add (mul_le_mul_of_nonneg_left hA hd) (mul_le_mul_of_nonneg_left hB ha) using 1 <;> ring

/-- Cantelli's inequality in a division-free form, including zero variance. -/
theorem cantelli (P : Finset ℕ) (hp : ∀ p ∈ P, 3≤p) {W : ℝ} (hW : 0<W)
    (habove : mean P<Real.log W) :
    (1-normalizedJ P W)*((Real.log W-mean P)^2+variance P) ≤ variance P := by
  let d := Real.log W-mean P
  let v := variance P
  have hd : 0<d := sub_pos.mpr habove
  have hv : 0≤v := Finset.sum_nonneg (fun p h => mul_nonneg
    (mul_nonneg (by positivity) (density_factor_pos (hp p h)).le) (sq_nonneg _))
  have ht := shifted_tail P hp hW (mean P-v/d)
  rw [show Real.log W-(mean P-v/d)=d+v/d by dsimp [d]; ring,
      max_eq_right (add_nonneg hd.le (div_nonneg hv hd.le)),show mean P-(mean P-v/d)=v/d by ring] at ht
  change (1-normalizedJ P W)*(d+v/d)^2 ≤ v+(v/d)^2 at ht
  have hmul := mul_le_mul_of_nonneg_right ht (sq_nonneg d)
  have h1 : (d+v/d)^2*d^2=(d^2+v)^2 := by field_simp; ring
  have h2 : (v+(v/d)^2)*d^2=v*(d^2+v) := by field_simp; ring
  rw [mul_assoc,h1,h2,pow_two (d^2+v),← mul_assoc] at hmul
  exact le_of_mul_le_mul_right hmul (by positivity : 0<d^2+v)

end
end TwinJacobsthal.Pass102

import JacobsthalFormal.LogarithmSoundness

namespace JacobsthalFormal
open JacobsthalLean
open scoped BigOperators
noncomputable section
theorem oddLogSum_bounds_third {w : ℝ} (hw : 0 ≤ w) (hw3 : w ≤ 1/3) :
    2*oddLogSum w 10 ≤ Real.log (1+w)-Real.log (1-w) ∧
    Real.log (1+w)-Real.log (1-w) ≤ 2*oddLogSum w 10 + 1/(1000000000:ℝ) := by
  have hw1 : |w| < 1 := by rw [abs_of_nonneg hw]; linarith
  have hn1 : |-w| < 1 := by simpa using hw1
  have hspos := Real.hasSum_pow_div_log_of_abs_lt_one hw1
  have hsneg := Real.hasSum_pow_div_log_of_abs_lt_one hn1
  have hs : HasSum (fun i : ℕ => w^(i+1)/(i+1) - (-w)^(i+1)/(i+1))
      (Real.log (1+w)-Real.log (1-w)) := by
    convert hspos.sub hsneg using 1 <;> simp <;> ring
  have hnonneg (i : ℕ) : 0 ≤ w^(i+1)/(i+1) - (-w)^(i+1)/(i+1) := by
    have hp : (-w)^(i+1) ≤ w^(i+1) := by
      calc
        (-w)^(i+1) ≤ |(-w)^(i+1)| := le_abs_self _
        _ = w^(i+1) := by simp [abs_of_nonneg hw]
    exact sub_nonneg.mpr (div_le_div_of_nonneg_right hp (by positivity))
  have hlo := hs.summable.sum_le_tsum (Finset.range 20) (fun i _ => hnonneg i)
  rw [hs.tsum_eq, Finset.sum_sub_distrib, log_polynomial_difference] at hlo
  refine ⟨hlo, ?_⟩
  have hp := Real.abs_log_sub_add_sum_range_le hw1 20
  have hn := Real.abs_log_sub_add_sum_range_le hn1 20
  simp only [abs_of_nonneg hw, abs_neg, sub_neg_eq_add] at hp hn
  have he := log_polynomial_difference w
  have hr : 2*w^21/(1-w) ≤ 1/(1000000000:ℝ) := by
    calc
      2*w^21/(1-w) ≤ 2*(1/3:ℝ)^21/(1-1/3) := by gcongr
      _ ≤ 1/(1000000000:ℝ) := by norm_num 
  have hp' := (abs_le.mp hp).1
  have hn' := (abs_le.mp hn).2
  have hr' : 2*(w^21/(1-w)) ≤ 1/(1000000000:ℝ) := by simpa only [mul_div_assoc] using hr
  norm_num only at hp' hn'
  linarith only [he,hp',hn',hr']

end

def logOneTwo (a : NIV) : Option NIV := do
  if a.lo < ivScale ∨ 2*ivScale < a.hi then none else do
  let num ← NIV.subChecked a (NIV.ofNat 1)
  let w ← NIV.divChecked num (NIV.add a (NIV.ofNat 1))
  let ser ← NIV.artanhLoop (NIV.mul w w) 1 9 w w
  pure ⟨2*ser.lo,2*ser.hi+1000000000⟩

noncomputable section

theorem encloses_logOneTwo {a out : NIV} {y : ℝ} (ha : Encloses a y)
    (he : logOneTwo a=some out) : Encloses out (Real.log y) := by
  unfold logOneTwo at he
  split at he
  next h => contradiction
  next h =>
    have hlo : ivScale≤a.lo := by omega
    have hhi : a.hi≤2*ivScale := by omega
    have hy : 1≤y ∧ y≤2 := by
      have hl : (ivScale:ℝ)≤a.lo := by exact_mod_cast hlo
      have hh : (a.hi:ℝ)≤2*ivScale := by exact_mod_cast hhi
      have hS := scale_pos
      constructor <;> nlinarith [ha.1,ha.2]
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at he
    obtain ⟨num,hn,w,hw,ser,hs,ho⟩ := he
    cases Option.some.inj ho
    have hn' := encloses_sub ha (show Encloses (NIV.ofNat 1) (1:ℝ) by simpa using encloses_ofNat 1) hn
    have hd' := encloses_add ha (show Encloses (NIV.ofNat 1) (1:ℝ) by simpa using encloses_ofNat 1)
    have hw' := encloses_div hn' hd' hw
    have hp : Encloses w (((y-1)/(y+1))^(2*0+1)) := by simpa using hw'
    have hz : Encloses w (oddLogSum ((y-1)/(y+1)) (0+1)) := by simpa [oddLogSum] using hw'
    have hser := encloses_artanhLoop (encloses_mul hw' hw') hp hz 9 hs
    have hw3 : (y-1)/(y+1)≤1/3 := (div_le_iff₀ (by linarith)).mpr (by linarith)
    have hb := oddLogSum_bounds_third hw'.nonneg hw3
    rw [log_from_ratio hy.1] at hb
    have hS := scale_pos
    have hpad : (1/(1000000000:ℝ))*(ivScale:ℝ)=1000000000 := by norm_num [ivScale]
    dsimp [Encloses] at hser ⊢
    push_cast
    constructor <;> nlinarith [hser.1,hser.2,hb.1,hb.2]


end
end JacobsthalFormal

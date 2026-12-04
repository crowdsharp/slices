import Pass72Interval
import Pass72Head
import Pass72Mesh

namespace TwinBrunSieve.Certificate72
open Certificate71

noncomputable abbrev slopeSum (z : Nat → ℝ) := head (fun p => slope p (z p))
noncomputable abbrev curveSum (z : Nat → ℝ) := head (fun p => curvature p (z p))

/-- An upper logarithm at a right endpoint controls every weight in its bin. -/
def UpperLogs (z : Nat → ℝ) : Prop := ∀ p b : Nat, 5 ≤ p → p ≤ b →
  0 ≤ z p ∧ z p ≤ (logHi b:ℝ)/1000000000000

theorem term_caps {a p : Nat} {z L : ℝ} (ha : 5 ≤ a) (hap : a ≤ p)
    (hz : 0 ≤ z) (hzL : z ≤ L) :
    slope p z ≤ 2*L/((a:ℝ)*(a-1)) ∧ curvature p z ≤ 8*L^2/((a:ℝ)-1)^2 := by
  let A : ℝ := a
  let x : ℝ := p
  have hA : 5 ≤ A := by dsimp [A]; exact_mod_cast ha
  have hAx : A ≤ x := by dsimp [A,x]; exact_mod_cast hap
  have hA0 : 0 < A := by linarith
  have hA1 : 0 < A-1 := by linarith
  have hx : 0 < x := by linarith
  have hx1 : 0 < x-1 := by linarith
  have hL := hz.trans hzL
  constructor
  · change 2*z/(x*(x-1)) ≤ 2*L/(A*(A-1))
    exact (div_le_div_of_nonneg_right (by linarith only [hzL]) (mul_nonneg hx.le hx1.le)).trans
      (div_le_div_of_nonneg_left (by positivity) (mul_pos hA0 hA1)
        (mul_le_mul hAx (by linarith) hA1.le hx.le))
  · change 2*(4*x^2-5*x+2)*z^2/(x^2*(x-1)^2) ≤ 8*L^2/(A-1)^2
    calc
      _ ≤ 8*L^2/(x-1)^2 := by
        apply (div_le_iff₀ (mul_pos (sq_pos_of_pos hx) (sq_pos_of_pos hx1))).mpr
        have eq : 8*L^2/(x-1)^2*(x^2*(x-1)^2) = 8*x^2*L^2 := by
          field_simp [hx1.ne'] <;> ring
        rw [eq]
        have coeff : 2*(4*x^2-5*x+2) ≤ 8*x^2 := by linarith
        exact (mul_le_mul_of_nonneg_right coeff (sq_nonneg z)).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hzL 2) (by positivity))
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hA1)
        (pow_le_pow_left₀ hA1.le (by linarith) 2)

theorem head_diff {a b C : Nat} (ha : 5 ≤ a) (hab : a ≤ b) (hc : countHead b ≤ countHead a+C)
    (f : Nat → ℝ) (cap : ℝ) (h0 : 0 ≤ cap) (h : ∀ p, a<p → p≤b → f p ≤ cap) :
    head f b-head f a ≤ (C:ℝ)*cap := by
  apply (sum_step_bound hab (head f) cap ?_).trans (mul_le_mul_of_nonneg_right (prime_count_cap hc) h0)
  intro n hn hb
  rw [head_step]
  have h5 : 5 ≤ n+1 := by omega
  by_cases hp : (n+1).Prime
  · simp only [if_pos hp,if_pos (And.intro h5 hp),add_sub_cancel_left]
    exact h _ (by omega) (by omega)
  · simp [hp]

theorem interval_moments {a b C s q : Nat} {z : Nat → ℝ} (hlog : UpperLogs z) (ha : 5 ≤ a) (hab : a≤b)
    (hc : countHead b ≤ countHead a+C)
    (hs : C*2*logHi b*1000 ≤ s*(a*(a-1)))
    (hq : C*8*(logHi b)^2 ≤ q*((a-1)^2*1000000000)) :
    slopeSum z b - slopeSum z a ≤ (s:ℝ)/10^15 ∧ curveSum z b-curveSum z a ≤ (q:ℝ)/10^15 := by
  let A : ℝ := a
  let L : ℝ := (logHi b:ℝ)/1000000000000
  have hA : (5:ℝ)≤A := by dsimp [A]; exact_mod_cast ha
  have hA0 : 0 < A := by linarith
  have hA1 : 0 < A-1 := by linarith
  have hL : 0 ≤ L := div_nonneg (Nat.cast_nonneg _) (by norm_num)
  have ha1 : ((a-1:Nat):ℝ)=A-1 := by simp [A,Nat.cast_sub (by omega : 1≤a)]
  have hs' : (C:ℝ)*2*(logHi b:ℝ)*1000 ≤ (s:ℝ)*(A*(A-1)) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,ha1] using (Nat.cast_le.mpr hs : (_:ℝ) ≤ _)
  have hq' : (C:ℝ)*8*(logHi b:ℝ)^2 ≤ (q:ℝ)*((A-1)^2*1000000000) := by
    simpa only [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,ha1] using (Nat.cast_le.mpr hq : (_:ℝ) ≤ _)
  constructor
  · apply (head_diff ha hab hc _ (2*L/(A*(A-1))) (by positivity) ?_).trans
    · rw [← mul_div_assoc,div_le_div_iff₀ (mul_pos hA0 hA1) (by norm_num)]
      dsimp [L]; linarith only [hs']
    · intro p hp hb
      have hz:=hlog p b (by omega) hb
      exact (term_caps ha hp.le hz.1 hz.2).1
  · apply (head_diff ha hab hc _ (8*L^2/(A-1)^2) (by positivity) ?_).trans
    · rw [← mul_div_assoc,div_le_div_iff₀ (sq_pos_of_pos hA1) (by norm_num)]
      dsimp [L]; linarith only [hq']
    · intro p hp hb
      have hz:=hlog p b (by omega) hb
      exact (term_caps ha hp.le hz.1 hz.2).2
end TwinBrunSieve.Certificate72



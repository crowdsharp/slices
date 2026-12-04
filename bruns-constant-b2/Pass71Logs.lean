import Pass71Fixed
import TwinBrunSieve.GammaEnclosure

open scoped BigOperators
namespace TwinBrunSieve.Certificate71

theorem floor_fraction {a b : ℕ} (hb : 0 < b) :
    ((a/b : ℕ):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b ≤ ((a/b+1 : ℕ):ℝ) := by
  have hb' : 0 < (b:ℝ) := by exact_mod_cast hb
  constructor
  · apply (le_div_iff₀ hb').mpr
    exact_mod_cast Nat.div_mul_le_self a b
  · apply (div_le_iff₀ hb').mpr
    exact_mod_cast (show a ≤ (a/b+1)*b by simpa [Nat.mul_comm] using (Nat.lt_mul_div_succ a hb).le)

theorem term_le (a b j : ℕ) (hb : 0 < b) :
    (term a b j:ℝ)/scale ≤ 2*(1/(2*(j:ℝ)+1))*((a:ℝ)/b)^(2*j+1) := by
  have h := (floor_fraction (a:=2*scale*a^(2*j+1)) (b:=(2*j+1)*b^(2*j+1)) (by positivity)).1
  unfold term
  apply (div_le_iff₀ (by norm_num [scale] : (0:ℝ)<scale)).mpr
  push_cast at h
  convert h using 1
  simp only [div_pow,div_eq_mul_inv,mul_inv_rev] <;> ring

theorem series_le_log_ratio {u v : ℕ} (hv : 0 < v) (hu : v ≤ u) :
    (series (u-v) (u+v) : ℝ)/scale ≤ Real.log (u:ℝ)-Real.log (v:ℝ) := by
  let z := ((u:ℝ)-v)/(u+v)
  have hv' : (0:ℝ)<v := by exact_mod_cast hv
  have hu' : (v:ℝ)≤u := by exact_mod_cast hu
  have hd : (0:ℝ)<u+v := by linarith
  have hz : 0≤z := div_nonneg (sub_nonneg.mpr hu') hd.le
  have hz1 : z<1 := (div_lt_one hd).mpr (by linarith)
  let f := fun j : ℕ => 2*(1/(2*(j:ℝ)+1))*z^(2*j+1)
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (by rwa [abs_of_nonneg hz] : |z|<1)
  have hsum := h.summable.sum_le_tsum (Finset.range 5) (fun j _ => by positivity)
  rw [h.tsum_eq] at hsum
  have he : Real.log (1+z)-Real.log (1-z)=Real.log (u:ℝ)-Real.log (v:ℝ) := by
    rw [← Real.log_div (by linarith) (by linarith), ← Real.log_div (by linarith) hv'.ne']
    congr 1
    dsimp [z]
    field_simp [hd.ne',hv'.ne']
    <;> ring
  rw [he] at hsum
  change ∑ j ∈ Finset.range 5, f j ≤ _ at hsum
  apply le_trans _ hsum
  have ht (j : ℕ) : (term (u-v) (u+v) j:ℝ)/scale ≤ f j := by
    simpa only [f,z,Nat.cast_sub hu,Nat.cast_add] using term_le (u-v) (u+v) j (by omega)
  simp only [series,Nat.cast_add,Finset.sum_range_succ,Finset.sum_range_zero,zero_add,add_div]
  linarith only [ht 0,ht 1,ht 2,ht 3,ht 4]

theorem bits_correct (fuel n : ℕ) (h : n < 2^fuel) : bits fuel n = n.log2 := by
  induction fuel generalizing n with
  | zero =>
    have h0 : n = 0 := by simpa using h
    subst n
    rw [bits,Nat.log2]; decide
  | succ k ih =>
    rw [bits, Nat.log2]
    split_ifs <;> first | omega | rfl | (congr 1; apply ih; rw [pow_succ] at h; omega)

theorem exponent_eq (p : ℕ) : exponent p = p.log2 := by
  unfold exponent
  split
  · exact bits_correct _ _ ‹_›
  · rfl

theorem log_bounds {n : ℕ} (hn : 0<n) :
    (logLo n:ℝ)/scale ≤ Real.log n ∧ Real.log n ≤ (logHi n:ℝ)/scale := by
  let k := n.log2
  have hlow := series_le_log_ratio (v:=2^k) (u:=n) (by positivity) (Nat.log2_self_le hn.ne')
  have hhigh := series_le_log_ratio (v:=n) (u:=2^(k+1)) hn (Nat.lt_log2_self.le)
  rw [add_comm n] at hlow
  rw [add_comm (2^(k+1)) n] at hhigh
  push_cast at hlow hhigh
  rw [Real.log_pow] at hlow hhigh
  have htwo := abs_le.mp Real.log_two_near_10
  have hl : (693147180450:ℝ)/1000000000000 ≤ Real.log 2 := by linarith only [htwo.1]
  have hu : Real.log 2 ≤ (693147180700:ℝ)/1000000000000 := by linarith only [htwo.2]
  have hk := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg k (α:=ℝ))
  have hk' := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (k+1) (α:=ℝ))
  simp only [logLo,logHi,exponent_eq] at ⊢
  constructor
  · change ((k*693147180450+series (n-2^k) (n+2^k):ℕ):ℝ)/scale ≤ _
    rw [Nat.add_comm n (2^k)]
    push_cast
    unfold scale at *
    linarith only [hlow,hk]
  · have hsub : (((k+1)*693147180700:ℕ):ℝ) - series (2^(k+1)-n) (2^(k+1)+n) ≤ (logHi n:ℝ) := by
      simp only [logHi,exponent_eq]
      change _ ≤ (((k+1)*693147180700 - series (2^(k+1)-n) (2^(k+1)+n) : ℕ):ℝ)
      generalize (k+1)*693147180700 = a
      generalize series (2^(k+1)-n) (2^(k+1)+n) = b
      by_cases h : b ≤ a
      · rw [Nat.cast_sub h]
      · rw [Nat.sub_eq_zero_of_le (by omega),Nat.cast_zero]
        exact sub_nonpos.mpr (by exact_mod_cast (show a ≤ b by omega))
    rw [add_comm (2^(k+1)) n] at hsub
    push_cast at hsub hk' hhigh
    unfold scale at *
    unfold logHi at hsub
    rw [exponent_eq] at hsub
    linarith only [hsub,hk',hhigh]

end TwinBrunSieve.Certificate71

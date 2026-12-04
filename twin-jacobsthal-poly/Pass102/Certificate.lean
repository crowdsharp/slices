import Pass102.Cell

namespace Subcubic.Pass102
open Pass95 Pass96 Pass99 Oppermann

structure Spec where
  scale : Fin 3
  depth : ℕ
  offset : ℚ
  weight : ℚ

def slope (t : Table) (j : ℕ) := min t.a ((5/9-t.b (j+1))/2)

def charge (v : Spec) : ℚ :=
  ((35*106/64)*v.weight^2*(factor v.scale)^2)/((56/25)*2^v.depth)

/-- A zero upper logarithm permits only a bound valid for arbitrarily large X. -/
def Fits (t : Table) (j : ℕ) (L H : ℚ) (v : Spec) : Prop :=
  let s := slope t j
  let g := 5/9-t.b (j+1)-2*s
  let m := s*L-loss v.scale
  0≤s ∧ 0≤g ∧ v.depth*(69315/100000)≤g*L ∧ 28/10≤m ∧
  (v.weight=3/10 ∨ (14≤m ∧ v.weight=247/1000)) ∧
  (v.offset=117/50 ∨ (49/10≤m ∧ v.offset=249/100) ∨ (14≤m ∧ v.offset=2533/1000)) ∧
  (t.den j≤s ∨ H≠0) ∧ max (t.den j-s) 0*H ≤ v.offset-loss v.scale-charge v

instance (t : Table) (j : ℕ) (L H : ℚ) (v : Spec) : Decidable (Fits t j L H v) := by
  unfold Fits; infer_instance

theorem verified_cell {t : Table} {i : Fin 8} {x : ℝ} {j : Fin 480} {v : Spec}
    {L H : ℚ} (hc : Certified t (windowTerms i).upperSelberg) (ha : (t.a:ℝ)=siftExponent i)
    (hx : 1≤x) (hi : inWindow i (X x)) (hL : (L:ℝ)≤Real.log (X x))
    (hH : Real.log (X x) ≤ (H:ℝ) ∨ H=0) (hH0 : 0≤H) (fit : Fits t j L H v) :
    CellBound t i x j := by
  obtain ⟨hs,hg,hk,hm,hv,hcst,ht,hr⟩ := fit
  have hs' := (Rat.cast_nonneg (K := ℝ)).mpr hs
  have hg' := (Rat.cast_nonneg (K := ℝ)).mpr hg
  have hk' := (Rat.cast_le (K := ℝ)).mpr hk
  have hm' := (Rat.cast_le (K := ℝ)).mpr hm
  have hr' := (Rat.cast_le (K := ℝ)).mpr hr
  push_cast at hs' hg' hk' hm' hr'
  let s : ℝ := (slope t j:ℝ)
  let W : ℝ := (factor v.scale:ℝ)*(X x)^s
  have hx1 : 1<X x := lt_of_lt_of_le (by norm_num [windowStart]) (window_start_le hi)
  have hp : 0<X x := by linarith
  have hw : 0<W := mul_pos (factor_range v.scale).1 (Real.rpow_pos_of_pos hp _)
  have hlog : Real.log W = Real.log (factor v.scale:ℝ) + s*Real.log (X x) := by
    rw [show W=(factor v.scale:ℝ)*(X x)^s from rfl,Real.log_mul (factor_range v.scale).1.ne'
      (Real.rpow_pos_of_pos hp _).ne',Real.log_rpow hp]
  have hbase : s*(L:ℝ)-(loss v.scale:ℝ)≤Real.log W := by
    rw [hlog]
    linarith only [mul_le_mul_of_nonneg_left hL hs',log_factor v.scale]
  have hql : s≤(t.a:ℝ) := (Rat.cast_le (K := ℝ)).mpr (min_le_left ..)
  have million (hh : (14:ℝ) ≤ s*(L:ℝ)-(loss v.scale:ℝ)) : (10:ℝ)^6≤W := by
    apply (Real.log_le_log_iff (by norm_num) hw).mp
    rw [Real.log_pow]
    norm_num only [Nat.cast_ofNat]
    linarith only [rankin_log_ten_bounds.2,hh,hbase]
  apply quotient_cell (s := s) (v := v.scale) (k := v.depth) (C := (v.offset:ℝ))
    (V := (v.weight:ℝ)) (R := (charge v:ℝ)) hc ha hx hi hql rfl
  · apply (Real.log_le_log_iff (by positivity) (Real.rpow_pos_of_pos hp _)).mp
    rw [Real.log_pow,Real.log_rpow hp]
    have htwo : Real.log 2≤(69315/100000:ℝ) := by linarith only [Window2.log_two_bounds.2]
    exact (mul_le_mul_of_nonneg_left htwo (Nat.cast_nonneg v.depth)).trans
      (hk'.trans (mul_le_mul_of_nonneg_left hL hg'))
  · simp [charge]
  · rcases hv with h | ⟨h,he⟩
    · left; rw [h]; norm_num
    right; refine ⟨?_,by rw [he]; norm_num⟩
    have hh := (Rat.cast_le (K := ℝ)).mpr h
    push_cast at hh
    exact million hh
  · exact (cutoff_from_log hw).1 (hm'.trans hbase)
  · rcases hcst with h | ⟨h,he⟩ | ⟨h,he⟩
    · left; rw [h]; norm_num
    · right; left; refine ⟨?_,by rw [he]; norm_num⟩
      have hh := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hh
      exact (cutoff_from_log hw).2 (hh.trans hbase)
    · right; right; refine ⟨?_,by rw [he]; norm_num⟩
      have hh := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hh
      exact million hh
  · change (t.den j:ℝ)*Real.log (X x)+(charge v:ℝ) ≤ Real.log W+(v.offset:ℝ)
    have hmax : ((t.den j:ℝ)-s)*Real.log (X x) ≤ max ((t.den j:ℝ)-s) 0*(H:ℝ) := by
      rcases hH with h | h
      · exact mul_le_mul (le_max_left ..) h (Real.log_pos hx1).le (le_max_right ..)
      have hh := ht.resolve_right (not_not.mpr h)
      have hd := (Rat.cast_le (K := ℝ)).mpr hh
      have hd' : (t.den j:ℝ)-s≤0 := sub_nonpos.mpr hd
      exact (mul_nonpos_of_nonpos_of_nonneg hd' (Real.log_pos hx1).le).trans
        (mul_nonneg (le_max_right ..) ((Rat.cast_nonneg (K := ℝ)).mpr hH0))
    rw [hlog]
    change (t.den j:ℝ)*_ + _ ≤ _ + (slope t j:ℝ)*_ + _
    dsimp only [s] at hmax
    linarith only [hr',hmax,log_factor v.scale]

end Subcubic.Pass102

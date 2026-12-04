import TwinJacobsthal.Pass173RoundingBudget
import BrunTitchmarsh.GlobalStrongBounds

namespace TwinJacobsthal.Pass203
open Pass173
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 6500000

private theorem rung_cut_pos {N d : ℕ} (hN : 0 < N) (hd : 0 < d) :
    0 < rungCut N d := by unfold rungCut; positivity

/-- The prime-log mass between two nonnegative endpoints. -/
theorem prime_log_before_sub {x X : ℝ} (hx : 0 ≤ x) (hle : x ≤ X) :
    Pass100.primeLogBefore (⌊X⌋₊+1)-Pass100.primeLogBefore (⌊x⌋₊+1) =
      ∑ p ∈ BrunTitchmarsh.primeInterval x (X-x), Real.log p := by
  have hX : 0 ≤ X := hx.trans hle
  let A := (⌊x⌋₊+1).primesBelow
  let B := (⌊X⌋₊+1).primesBelow
  let S := BrunTitchmarsh.primeInterval x (X-x)
  have hA : A ⊆ B := by
    intro p hp
    apply Nat.mem_primesBelow.mpr
    exact ⟨(Nat.mem_primesBelow.mp hp).1.trans_le (Nat.succ_le_succ (Nat.floor_mono hle)),
      (Nat.mem_primesBelow.mp hp).2⟩
  have hS : S = B \ A := by
    ext p
    simp only [S,A,B,BrunTitchmarsh.mem_primeInterval,add_sub_cancel,Finset.mem_sdiff,Nat.mem_primesBelow]
    constructor
    · rintro ⟨hp,hlo,hhi⟩
      refine ⟨⟨Nat.lt_succ_iff.mpr ((Nat.le_floor_iff hX).mpr hhi),hp⟩,?_⟩
      exact fun ⟨h,_⟩ => (not_le_of_gt hlo) ((Nat.le_floor_iff hx).mp (Nat.lt_succ_iff.mp h))
    · rintro ⟨⟨hb,hp⟩,ha⟩
      refine ⟨hp,?_,(Nat.le_floor_iff hX).mp (Nat.lt_succ_iff.mp hb)⟩
      exact lt_of_not_ge (fun h => ha ⟨Nat.lt_succ_iff.mpr ((Nat.le_floor_iff hx).mpr h),hp⟩)
  change (∑ p ∈ B, Real.log p)-(∑ p ∈ A, Real.log p) = ∑ p ∈ S, Real.log p
  rw [hS]
  linarith only [Finset.sum_sdiff (f:=fun p : ℕ => Real.log p) hA]

/-- Multiply the interval prime-count bound by the largest possible prime logarithm. -/
theorem prime_log_interval_le_of_ratio {x y C : ℝ} (hx : 0 ≤ x) (hy50 : 50 < y)
    (hfactor : 2*Real.log (x+y)/(Real.log y+969/400) ≤ C) :
    (∑ p ∈ BrunTitchmarsh.primeInterval x y, Real.log p) ≤ C*y := by
  have hy₀ : 0 < y := by linarith only [hy50]
  have hM := Finset.sum_le_sum (s:=BrunTitchmarsh.primeInterval x y)
    (g:=fun _ => Real.log (x+y)) (fun p hp =>
      Real.log_le_log (by exact_mod_cast (BrunTitchmarsh.mem_primeInterval.mp hp).1.pos)
        (BrunTitchmarsh.mem_primeInterval.mp hp).2.2)
  simp only [Finset.sum_const,nsmul_eq_mul,
    BrunTitchmarsh.primeInterval_card_eq_primeCounting_sub hx hy₀.le] at hM
  change _ ≤ BrunTitchmarsh.intervalPrimeCount x y*Real.log (x+y) at hM
  have hln : 0 ≤ Real.log (x+y) := by
    exact Real.log_nonneg (by linarith only [hy50,hx])
  have hBT := BrunTitchmarsh.primeCounting_24225_all_lengths hx hy50
  refine hM.trans ((mul_le_mul_of_nonneg_right hBT.le hln).trans ?_)
  calc
    _ = (2*Real.log (x+y)/(Real.log y+969/400))*y := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hfactor hy₀.le

theorem rung_mass_interval {N d e : ℕ} (hN : 0 < N)
    (hd : 0 < d) (hde : d ≤ e) :
    rungTheta N d-rungTheta N e =
      ∑ p ∈ BrunTitchmarsh.primeInterval (rungCut N e) (rungCut N d-rungCut N e), Real.log p := by
  let x := rungCut N e
  let X := rungCut N d
  have hx : 0 ≤ x := (rung_cut_pos hN (hd.trans_le hde)).le
  have hle : x ≤ X := by
    unfold x X rungCut
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by exact_mod_cast hde)
  exact prime_log_before_sub hx hle

/-- Bound each prime-log mass between the actual endpoints of its rung. -/
theorem rung_mass_brun_bound {N k j : ℕ} (hlog : 812 ≤ Real.log (N:ℝ))
    (hk : k ∈ Finset.Icc 1 48) (hj : j ∈ Finset.Icc 1 63) :
    rungTheta N (64*k+j)-rungTheta N (64*(k+1)) ≤
      (203/100:ℝ)*(rungCut N (64*k+j)-rungCut N (64*(k+1))) := by
  obtain ⟨hk₁,hk₂⟩ := Finset.mem_Icc.mp hk
  obtain ⟨hj₁,hj₂⟩ := Finset.mem_Icc.mp hj
  let d := 64*k+j
  let e := 64*(k+1)
  let x := rungCut N e
  let X := rungCut N d
  let y := X-x
  have hn := large_N (by linarith only [hlog] : 800 ≤ Real.log (N:ℝ))
  have hN : 0 < N := by omega
  have hN₀ : (0:ℝ) < N := by exact_mod_cast hN
  have hd : 0 < d := by dsimp [d]; omega
  have he : 0 < e := by dsimp [e]; omega
  have hde : d ≤ e := by dsimp [d,e]; omega
  have hd₀ : (0:ℝ) < d := by exact_mod_cast hd
  have he₀ : (0:ℝ) < e := by exact_mod_cast he
  have hx : 0 ≤ x := (rung_cut_pos hN he).le
  have hX : 0 < X := rung_cut_pos hN hd
  have hX_le : X ≤ N := by
    apply (div_le_iff₀ hd₀).mpr
    have hd' : (64:ℝ) ≤ d := by exact_mod_cast (show 64 ≤ d by dsimp [d]; omega)
    nlinarith only [mul_le_mul_of_nonneg_left hd' hN₀.le]
  have hy : (N:ℝ)/2^18 ≤ y := by
    have hd' : (d:ℝ) ≤ 3135 := by exact_mod_cast (show d ≤ 3135 by dsimp [d]; omega)
    have he' : (e:ℝ) ≤ 3136 := by exact_mod_cast (show e ≤ 3136 by dsimp [e]; omega)
    have hDiff : (d:ℝ)+1 ≤ e := by exact_mod_cast (show d+1 ≤ e by dsimp [d,e]; omega)
    have hP : (d:ℝ)*e ≤ 3135*3136 := mul_le_mul hd' he' he₀.le (by norm_num)
    have hPN := mul_le_mul_of_nonneg_left
      (show (d:ℝ)*e ≤ 64*2^18*((e:ℝ)-d) by nlinarith only [hP,hDiff]) hN₀.le
    have hY : y = 64*(N:ℝ)*((e:ℝ)-d)/((d:ℝ)*e) := by
      dsimp [y,X,x,rungCut]
      field_simp [hd₀.ne',he₀.ne']
      ring
    rw [hY]
    apply (le_div_iff₀ (mul_pos hd₀ he₀)).mpr
    norm_num at hPN ⊢
    nlinarith only [hPN]
  have hy₀ : 0 < y := (by positivity : (0:ℝ) < N/2^18).trans_le hy
  have hly := Real.log_le_log (by positivity : (0:ℝ)<N/2^18) hy
  rw [Real.log_div hN₀.ne' (by positivity),Real.log_pow] at hly
  have hlogy : Real.log (N:ℝ)-13 ≤ Real.log y := by
    norm_num at hly
    linarith only [hly,Real.log_two_lt_d9]
  have hy50 : 50 < y := by
    have h := (Real.le_log_iff_exp_le hy₀).mp (show (50:ℝ)≤Real.log y by linarith only [hlogy,hlog])
    have hb := Real.pow_div_factorial_le_exp (x:=(50:ℝ)) (by norm_num) 2
    norm_num [Nat.factorial] at hb
    linarith only [h,hb]
  have hsum := rung_mass_interval hN hd hde
  change _ = ∑ p ∈ BrunTitchmarsh.primeInterval x y, Real.log p at hsum
  rw [hsum]
  have hxy : x+y = X := by dsimp [y]; ring
  have hdpos : 0 < Real.log y+969/400 := by linarith only [hlogy,hlog]
  have hXlog := Real.log_le_log hX hX_le
  have hfactor : 2*Real.log X/(Real.log y+969/400) ≤ 203/100 := by
    apply (div_le_iff₀ hdpos).mpr
    linarith only [hXlog,hlogy,hlog]
  exact prime_log_interval_le_of_ratio hx hy50 (by rwa [hxy])

end
end TwinJacobsthal.Pass203

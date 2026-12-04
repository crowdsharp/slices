import TwinJacobsthal.EulerConstantPreciseNumerics
import TwinJacobsthal.Pass103Harmonic
open scoped BigOperators
namespace TwinJacobsthal.Pass103
noncomputable section

theorem harmonic_enclosure (n : ℕ) :
    (harmonicFloor n:ℝ) ≤ (harmonic n:ℝ)*harmonicScale ∧
    (harmonic n:ℝ)*harmonicScale ≤ harmonicFloor n+(n:ℝ) := by
  induction n with
  | zero => simp [harmonicFloor,harmonic_zero]
  | succ n ih =>
    have hn : 0<(n:ℝ)+1 := by positivity
    have L : ((harmonicScale/(n+1):ℕ):ℝ)*((n:ℝ)+1) ≤ harmonicScale := by exact_mod_cast Nat.div_mul_le_self harmonicScale (n+1)
    have U : (harmonicScale:ℝ) < (((harmonicScale/(n+1):ℕ):ℝ)+1)*((n:ℝ)+1) := by
      exact_mod_cast (show harmonicScale < (harmonicScale/(n+1)+1)*(n+1) by
        rw [Nat.mul_comm]; exact Nat.lt_mul_div_succ _ (Nat.zero_lt_succ _))
    have l := (le_div_iff₀ hn).mpr L
    have u := (div_lt_iff₀ hn).mpr U
    simp only [harmonicFloor,harmonic_succ,Rat.cast_add,Rat.cast_inv,Rat.cast_natCast,Nat.cast_add,Nat.cast_succ,Nat.cast_one]
    rw [div_eq_mul_inv] at l u
    constructor <;> linarith only [ih.1,ih.2,l,u]

theorem gamma_tight : (577215660/1000000000:ℝ) ≤ Real.eulerMascheroniConstant ∧
    Real.eulerMascheroniConstant ≤ 577215675/1000000000 := by
  have H := harmonic_enclosure 8192
  rw [floor8192] at H
  norm_num only [harmonicScale,Nat.cast_ofNat] at H
  have h := eulerMascheroniConstant_accelerated_bounds 8191
  have hl : Real.log (8192:ℝ)=13*Real.log 2 := by
    rw [show (8192:ℝ)=2^13 by norm_num, Real.log_pow]
    norm_num
  norm_num only [acceleratedEulerLower, acceleratedEulerUpper, Nat.reduceAdd,Nat.cast_ofNat] at h
  rw [hl] at h
  constructor <;> linarith only [h.1,h.2,H.1,H.2,Real.log_two_gt_d9, Real.log_two_lt_d9]

/-- Outward endpoints used by the original continuous-model mesh. -/
theorem initial_coefficient :
    (157618371465308/1000000000000000:ℝ) ≤ Real.exp (-2*Real.eulerMascheroniConstant)/2 ∧
    Real.exp (-2*Real.eulerMascheroniConstant)/2 ≤ 157618380221886/1000000000000000 := by
  have L := Real.exp_bound (x:= -(577215675/1000000000:ℝ)) (by rw [abs_neg,abs_of_nonneg (by norm_num)]; norm_num) (n:=12) (by decide)
  have U := Real.exp_bound (x:= -(577215660/1000000000:ℝ)) (by rw [abs_neg,abs_of_nonneg (by norm_num)]; norm_num) (n:=12) (by decide)
  have hL := (abs_le.mp L).1
  have hU := (abs_le.mp U).2
  norm_num [abs_div,Finset.sum_range_succ,Nat.factorial] at hL hU
  have a := Real.exp_le_exp.mpr (neg_le_neg gamma_tight.2)
  have b := Real.exp_le_exp.mpr (neg_le_neg gamma_tight.1)
  rw [show (577215675/1000000000:ℝ)=23088627/40000000 by norm_num] at a
  rw [show (577215660/1000000000:ℝ)=28860783/50000000 by norm_num] at b
  have lo : (561459477/1000000000:ℝ) ≤ Real.exp (-Real.eulerMascheroniConstant) := by linarith only [a,hL]
  have hi : Real.exp (-Real.eulerMascheroniConstant) ≤ (561459487/1000000000:ℝ) := by linarith only [b,hU]
  rw [show -2*Real.eulerMascheroniConstant= -Real.eulerMascheroniConstant + -Real.eulerMascheroniConstant by ring,Real.exp_add]
  constructor <;> nlinarith only [pow_le_pow_left₀ (by norm_num) lo 2,
    pow_le_pow_left₀ (Real.exp_pos _).le hi 2]

end
end TwinJacobsthal.Pass103

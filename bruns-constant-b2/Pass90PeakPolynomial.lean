import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

namespace TwinBrunSieve.Certificate90Fourier
open Filter Topology
open scoped BigOperators
noncomputable def cosineTerm (x : ℝ) (k : ℕ) := (-1:ℝ)^k*x^(2*k)/(2*k).factorial
noncomputable def cosineUpper (x : ℝ) := ∑ k ∈ Finset.range 25, cosineTerm x k

private theorem tail_pair_nonpos {x : ℝ} (hx : 0≤x) (h16 : x≤16) (n : ℕ) :
    cosineTerm x (25+2*n)+cosineTerm x (25+2*n+1) ≤ 0 := by
  let k := 25+2*n
  have hsign : (-1:ℝ)^k = -1 := by norm_num [k,pow_add,pow_mul]
  have hpos := Nat.factorial_pos (2*k)
  have hfac : (0:ℝ)<(2*k).factorial := by exact_mod_cast hpos
  have he : 2*(k+1) = 2*k+1+1 := by omega
  have hkl : (25:ℝ)≤k := by exact_mod_cast (show 25≤k by dsimp [k]; omega)
  change cosineTerm x k + cosineTerm x (k+1) ≤ 0
  unfold cosineTerm
  rw [pow_succ (-1:ℝ) k,hsign,he,Nat.factorial_succ,Nat.factorial_succ (2*k),
    pow_succ x (2*k+1),pow_succ x (2*k)]
  push_cast
  have hd : x*x ≤ ((2*(k:ℝ)+1)+1)*(2*k+1) := by
    nlinarith [sq_nonneg (k:ℝ),mul_nonneg (sub_nonneg.mpr h16) (show 0≤16+x by linarith)]
  have h := mul_le_mul_of_nonneg_left hd (pow_nonneg hx (2*k))
  have h1 : (2*(k:ℝ)+1)≠0 := by positivity
  have h2 : (2*(k:ℝ)+1+1)≠0 := by positivity
  field_simp [hfac.ne',h1,h2]
  apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
  nlinarith only [mul_le_mul_of_nonneg_right h hfac.le]

theorem cosine_upper_on_window {x : ℝ} (hx : 0≤x) (h16 : x≤16) : Real.cos x ≤ cosineUpper x := by
  let S (n : ℕ) := ∑ k ∈ Finset.range (25+2*n), cosineTerm x k
  have hS (n : ℕ) : S n ≤ S 0 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      have he : 25+2*(n+1)=25+2*n+1+1 := by omega
      change (∑ k ∈ Finset.range (25+2*(n+1)), cosineTerm x k) ≤ _
      rw [he,Finset.sum_range_succ,Finset.sum_range_succ]
      have hpair := tail_pair_nonpos hx h16 n
      change (∑ k ∈ Finset.range (25+2*n), cosineTerm x k) ≤ _ at ih
      linarith only [ih,hpair]
  have hh : Tendsto S atTop (𝓝 (Real.cos x)) :=
    (Real.hasSum_cos x).tendsto_sum_nat.comp (tendsto_atTop_mono (fun n : ℕ => show n≤25+2*n by omega) tendsto_id)
  exact le_of_tendsto' hh hS
end TwinBrunSieve.Certificate90Fourier

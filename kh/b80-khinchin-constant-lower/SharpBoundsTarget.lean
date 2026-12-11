import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Certified lower bound on Khinchin's constant `K₀ = 2.685452 ≥ C`. -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∃ K : ℝ,
    Filter.Tendsto (fun N : ℕ => ∏ k ∈ Finset.Icc 1 N, (1 + (1 : ℝ) / ((k * (k + 2) : ℕ) : ℝ)) ^ (Real.log (k : ℝ) / Real.log 2))
      Filter.atTop (nhds K) ∧
    C ≤ K

end SharpBounds

namespace SharpBounds

open Filter
open scoped Topology

private noncomputable def logStep (n : ℕ) : ℝ :=
  Real.log ((n:ℝ)+2) - Real.log ((n:ℝ)+1)

private noncomputable def weight (n : ℕ) : ℝ := logStep n * logStep (n+1)

private noncomputable def prefixSum (N : ℕ) : ℝ := ∑ n ∈ Finset.range N, weight n

private theorem logStep_ratio (n : ℕ) :
    logStep n = Real.log (((n:ℝ)+2)/((n:ℝ)+1)) := by
  rw [Real.log_div (by positivity) (by positivity)]
  rfl

private theorem logStep_nonneg (n : ℕ) : 0 ≤ logStep n :=
  sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))

private theorem logStep_upper (n : ℕ) : logStep n ≤ 1/((n:ℝ)+1) := by
  rw [logStep_ratio]
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans_eq (by field_simp; ring)

private theorem weight_nonneg (n : ℕ) : 0 ≤ weight n :=
  mul_nonneg (logStep_nonneg _) (logStep_nonneg _)

private theorem weight_upper (n : ℕ) :
    weight n ≤ 1/((n:ℝ)+1) - 1/((n:ℝ)+2) := by
  have h := mul_le_mul (logStep_upper n) (logStep_upper (n+1))
      (logStep_nonneg _) (by positivity : 0 ≤ 1/((n:ℝ)+1))
  refine h.trans_eq ?_
  push_cast
  field_simp
  ring

private theorem partial_succ (n : ℕ) : prefixSum (n+1) = prefixSum n + weight n :=
  Finset.sum_range_succ _ _

private theorem partial_upper (n : ℕ) : prefixSum n ≤ 1 - 1/((n:ℝ)+1) := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [partial_succ, Nat.cast_succ]
    have hw := weight_upper n
    rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    linarith only [ih, hw]

private theorem partial_converges : ∃ S : ℝ, Tendsto prefixSum atTop (𝓝 S) := by
  have hmono : Monotone prefixSum := by
    apply monotone_nat_of_le_succ
    intro n
    rw [partial_succ]
    exact le_add_of_nonneg_right (weight_nonneg n)
  have hbdd : BddAbove (Set.range prefixSum) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n,rfl⟩
    linarith [partial_upper n, show 0 ≤ (1:ℝ)/((n:ℝ)+1) by positivity]
  exact ⟨_,tendsto_atTop_ciSup hmono hbdd⟩

private theorem natPlusOneAtTop : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun n => by linarith) tendsto_natCast_atTop_atTop

private theorem boundaryVanishes :
    Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) * logStep n) atTop (𝓝 0) := by
  have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero).comp natPlusOneAtTop
  have hl (n : ℕ) : 0 ≤ Real.log ((n:ℝ)+1) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto (fun n : ℕ => Real.log ((n:ℝ)+1) / ((n:ℝ)+1)) atTop (𝓝 0) by
      simpa only [Function.comp_def,pow_one,one_mul,add_zero] using h)
  · exact fun n => mul_nonneg (hl n) (logStep_nonneg n)
  · intro n
    change Real.log ((n:ℝ)+1) * logStep n ≤ Real.log ((n:ℝ)+1) / ((n:ℝ)+1)
    rw [div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left (logStep_upper n) (hl n)

private theorem weightedTelescopes (N : ℕ) :
    (∑ n ∈ Finset.range N, Real.log ((n:ℝ)+1) * (logStep n - logStep (n+1))) =
      prefixSum N - Real.log ((N:ℝ)+1) * logStep N := by
  induction N with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,partial_succ,Nat.cast_succ]
    rw [show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
    unfold weight
    unfold logStep
    ring

private theorem factorLog (n : ℕ) :
    Real.log (1+(1:ℝ)/(((1+n)*((1+n)+2):ℕ):ℝ)) =
      logStep n - logStep (n+1) := by
  push_cast
  have hr : 1+(1:ℝ)/((1+(n:ℝ))*(1+(n:ℝ)+2)) =
      ((n:ℝ)+2)^2 / (((n:ℝ)+1)*((n:ℝ)+3)) := by field_simp; ring
  rw [hr, Real.log_div (by positivity) (by positivity), Real.log_pow,
    Real.log_mul (by positivity) (by positivity)]
  unfold logStep
  push_cast
  rw [show (n:ℝ)+1+2 = (n:ℝ)+3 by ring, show (n:ℝ)+1+1 = (n:ℝ)+2 by ring]
  ring

private theorem khinchinProduct (N : ℕ) :
    (∏ k ∈ Finset.Icc 1 N,
       (1+(1:ℝ)/((k*(k+2):ℕ):ℝ)) ^ (Real.log (k:ℝ)/Real.log 2)) =
      Real.exp ((prefixSum N - Real.log ((N:ℝ)+1)*logStep N)/Real.log 2) := by
  rw [← weightedTelescopes]
  conv_rhs => rw [div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
  rw [show Finset.Icc 1 N = Finset.Ico 1 (N+1) by ext n; simp]
  rw [Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel]
  apply Finset.prod_congr rfl
  intro n hn
  rw [Real.rpow_def_of_pos (by positivity),factorLog]
  push_cast
  rw [add_comm (1:ℝ) (n:ℝ)]
  congr 1 <;> ring

private noncomputable def z (n : ℕ) : ℝ := 1/(2*(n:ℝ)+3)

private theorem z_pos (n : ℕ) : 0 < z n := by unfold z; positivity
private theorem z_lt_one (n : ℕ) : z n < 1 := by
  unfold z
  apply (div_lt_iff₀ (by positivity : 0 < 2*(n:ℝ)+3)).mpr
  linarith [Nat.cast_nonneg (α := ℝ) n]

private theorem logStep_series (n k : ℕ) :
    2 * (∑ i ∈ Finset.range k, z n ^ (2*i+1) / (2*(i:ℝ)+1)) ≤ logStep n := by
  have hs := Real.sum_range_le_log_div (z_pos n).le (z_lt_one n) k
  have he : (1+z n)/(1-z n) = ((n:ℝ)+2)/((n:ℝ)+1) := by
    apply (div_eq_iff (sub_pos.mpr (z_lt_one n)).ne').mpr
    unfold z
    field_simp
    <;> ring
  rw [he, ← logStep_ratio n] at hs
  linarith only [hs]

private noncomputable def potential (n : ℕ) : ℝ := 2*z n + (4/9:ℝ)*z n^3

private theorem potentialDecrease (n : ℕ) :
    potential n - potential (n+1) ≤ weight n := by
  let x := z n
  let y := z (n+1)
  have hx : 0 < x := z_pos _
  have hy : 0 < y := z_pos _
  have hd : x-y = 2*x*y := by
    dsimp [x,y,z]
    push_cast
    field_simp
    ring
  have hlog (k : ℕ) : 2*z k + 2/3*z k^3 ≤ logStep k := by
    have h := logStep_series k 2
    simp only [Finset.sum_range_succ,Finset.sum_range_zero] at h
    norm_num at h
    linarith only [h]
  have h1 : 0 ≤ 2*x+2/3*x^3 := by positivity
  have h2 : 0 ≤ 2*y+2/3*y^3 := by positivity
  unfold potential weight
  change (2*x+(4/9:ℝ)*x^3) - (2*y+(4/9:ℝ)*y^3) ≤ logStep n * logStep (n+1)
  calc
    _ = (x-y)*(2+(4/9:ℝ)*(x^2+x*y+y^2)) := by ring
    _ = 2*x*y*(2+(4/9:ℝ)*(x^2+x*y+y^2)) := by rw [hd]
    _ ≤ (2*x+2/3*x^3)*(2*y+2/3*y^3) := by
      have hh := mul_nonneg (mul_nonneg hx.le hy.le) (sq_nonneg (x-y))
      have hp : 0 ≤ x^3*y^3 := by positivity
      nlinarith only [hh,hp]
    _ ≤ _ := mul_le_mul (hlog n) (hlog (n+1)) h2 (logStep_nonneg n)

private theorem potentialVanishes : Tendsto potential atTop (𝓝 0) := by
  have hden : Tendsto (fun n : ℕ => 2*(n:ℝ)+3) atTop atTop :=
    tendsto_atTop_mono (fun n => by linarith [Nat.cast_nonneg (α := ℝ) n])
      tendsto_natCast_atTop_atTop
  have hz : Tendsto z atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => 1/(2*(n:ℝ)+3)) atTop (𝓝 0)
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hden
  change Tendsto (fun n : ℕ => 2*z n+(4/9:ℝ)*z n^3) atTop (𝓝 0)
  simpa using (hz.const_mul 2).add ((hz.pow 3).const_mul (4/9:ℝ))

private theorem lowerByPartial {S : ℝ} (hS : Tendsto prefixSum atTop (𝓝 S)) (N : ℕ) :
    prefixSum N + potential N ≤ S := by
  have h (n : ℕ) (hn : N ≤ n) : prefixSum N + potential N ≤ prefixSum n + potential n := by
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      rw [partial_succ]
      linarith only [ih,potentialDecrease n]
  refine le_of_tendsto_of_tendsto tendsto_const_nhds
    (show Tendsto (fun n => prefixSum n + potential n) atTop (𝓝 S) by simpa using hS.add potentialVanishes) ?_
  exact eventually_atTop.mpr ⟨N, h⟩

private theorem step0 : (693147180559934474033/1000000000000000000000 : ℝ) ≤ logStep 0 := by
  have h := logStep_series 0 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step1 : (405465108108164381967/1000000000000000000000 : ℝ) ≤ logStep 1 := by
  have h := logStep_series 1 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step2 : (287682072451780927439/1000000000000000000000 : ℝ) ≤ logStep 2 := by
  have h := logStep_series 2 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step3 : (111571775657104877883/500000000000000000000 : ℝ) ≤ logStep 3 := by
  have h := logStep_series 3 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step4 : (182321556793954626211/1000000000000000000000 : ℝ) ≤ logStep 4 := by
  have h := logStep_series 4 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step5 : (38537669956814576073/250000000000000000000 : ℝ) ≤ logStep 5 := by
  have h := logStep_series 5 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step6 : (66765696312261311573/500000000000000000000 : ℝ) ≤ logStep 6 := by
  have h := logStep_series 6 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step7 : (58891517828191727269/500000000000000000000 : ℝ) ≤ logStep 7 := by
  have h := logStep_series 7 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step8 : (105360515657826301227/1000000000000000000000 : ℝ) ≤ logStep 8 := by
  have h := logStep_series 8 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step9 : (95310179804324860043/1000000000000000000000 : ℝ) ≤ logStep 9 := by
  have h := logStep_series 9 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step10 : (87011376989629766167/1000000000000000000000 : ℝ) ≤ logStep 10 := by
  have h := logStep_series 10 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step11 : (80042707673536425823/1000000000000000000000 : ℝ) ≤ logStep 11 := by
  have h := logStep_series 11 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step12 : (74107972153721878469/1000000000000000000000 : ℝ) ≤ logStep 12 := by
  have h := logStep_series 12 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step13 : (68992871486951451473/1000000000000000000000 : ℝ) ≤ logStep 13 := by
  have h := logStep_series 13 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step14 : (8067315142196396459/125000000000000000000 : ℝ) ≤ logStep 14 := by
  have h := logStep_series 14 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step15 : (3031231090821742129/50000000000000000000 : ℝ) ≤ logStep 15 := by
  have h := logStep_series 15 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step16 : (28579206919974305979/500000000000000000000 : ℝ) ≤ logStep 16 := by
  have h := logStep_series 16 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step17 : (54067221270275767801/1000000000000000000000 : ℝ) ≤ logStep 17 := by
  have h := logStep_series 17 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step18 : (25646647193775266713/500000000000000000000 : ℝ) ≤ logStep 18 := by
  have h := logStep_series 18 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step19 : (9758032833886400613/200000000000000000000 : ℝ) ≤ logStep 19 := by
  have h := logStep_series 19 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step20 : (23260007817446428489/500000000000000000000 : ℝ) ≤ logStep 20 := by
  have h := logStep_series 20 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step21 : (44451762570833837327/1000000000000000000000 : ℝ) ≤ logStep 21 := by
  have h := logStep_series 21 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step22 : (1063990360469898221/25000000000000000000 : ℝ) ≤ logStep 22 := by
  have h := logStep_series 22 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step23 : (20410997260127564777/500000000000000000000 : ℝ) ≤ logStep 23 := by
  have h := logStep_series 23 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step24 : (39220713153281296269/1000000000000000000000 : ℝ) ≤ logStep 24 := by
  have h := logStep_series 24 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step25 : (7548065596569405743/200000000000000000000 : ℝ) ≤ logStep 25 := by
  have h := logStep_series 25 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step26 : (18183822085437424877/500000000000000000000 : ℝ) ≤ logStep 26 := by
  have h := logStep_series 26 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step27 : (35091319811270103243/1000000000000000000000 : ℝ) ≤ logStep 27 := by
  have h := logStep_series 27 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step28 : (33901551675681348229/1000000000000000000000 : ℝ) ≤ logStep 28 := by
  have h := logStep_series 28 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step29 : (6557964564598174103/200000000000000000000 : ℝ) ≤ logStep 29 := by
  have h := logStep_series 29 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step30 : (7937174578645075289/250000000000000000000 : ℝ) ≤ logStep 30 := by
  have h := logStep_series 30 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step31 : (30771658666753688371/1000000000000000000000 : ℝ) ≤ logStep 31 := by
  have h := logStep_series 31 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step32 : (29852963149681154209/1000000000000000000000 : ℝ) ≤ logStep 32 := by
  have h := logStep_series 32 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step33 : (28987536873252290039/1000000000000000000000 : ℝ) ≤ logStep 33 := by
  have h := logStep_series 33 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step34 : (14085438483348160959/500000000000000000000 : ℝ) ≤ logStep 34 := by
  have h := logStep_series 34 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step35 : (27398974188114442743/1000000000000000000000 : ℝ) ≤ logStep 35 := by
  have h := logStep_series 35 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step36 : (13334123541080662529/500000000000000000000 : ℝ) ≤ logStep 36 := by
  have h := logStep_series 36 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step37 : (12987743201630329011/500000000000000000000 : ℝ) ≤ logStep 37 := by
  have h := logStep_series 37 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step38 : (25317807984289875403/1000000000000000000000 : ℝ) ≤ logStep 38 := by
  have h := logStep_series 38 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step39 : (12346306295185750507/500000000000000000000 : ℝ) ≤ logStep 39 := by
  have h := logStep_series 39 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem step40 : (24097551579060502051/1000000000000000000000 : ℝ) ≤ logStep 40 := by
  have h := logStep_series 40 13
  norm_num [Finset.sum_range_succ,z] at h
  linarith only [h]

private theorem lowerPrefix0 : (0:ℝ) ≤ prefixSum 0 := by simp [prefixSum]

private theorem lowerPrefix1 : (2195679660160962253/7812500000000000000 : ℝ) ≤ prefixSum 1 := by
  rw [show prefixSum 1 = prefixSum 0 + weight 0 from partial_succ 0]
  exact (show (2195679660160962253/7812500000000000000 : ℝ) ≤ (0) + (693147180559934474033/1000000000000000000000)*(405465108108164381967/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix0 (mul_le_mul step0 step1 (by norm_num) (logStep_nonneg 0)))

private theorem lowerPrefix2 : (39769203910804530049/100000000000000000000 : ℝ) ≤ prefixSum 2 := by
  rw [show prefixSum 2 = prefixSum 1 + weight 1 from partial_succ 1]
  exact (show (39769203910804530049/100000000000000000000 : ℝ) ≤ (2195679660160962253/7812500000000000000) + (405465108108164381967/1000000000000000000000)*(287682072451780927439/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix1 (mul_le_mul step1 step2 (by norm_num) (logStep_nonneg 1)))

private theorem lowerPrefix3 : (115471609601091871659/250000000000000000000 : ℝ) ≤ prefixSum 3 := by
  rw [show prefixSum 3 = prefixSum 2 + weight 2 from partial_succ 2]
  exact (show (115471609601091871659/250000000000000000000 : ℝ) ≤ (39769203910804530049/100000000000000000000) + (287682072451780927439/1000000000000000000000)*(111571775657104877883/500000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix2 (mul_le_mul step2 step3 (by norm_num) (logStep_nonneg 2)))

private theorem lowerPrefix4 : (125642579517126477273/250000000000000000000 : ℝ) ≤ prefixSum 4 := by
  rw [show prefixSum 4 = prefixSum 3 + weight 3 from partial_succ 3]
  exact (show (125642579517126477273/250000000000000000000 : ℝ) ≤ (115471609601091871659/250000000000000000000) + (111571775657104877883/500000000000000000000)*(182321556793954626211/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix3 (mul_le_mul step3 step4 (by norm_num) (logStep_nonneg 3)))

private theorem lowerPrefix5 : (265337654997729049863/500000000000000000000 : ℝ) ≤ prefixSum 5 := by
  rw [show prefixSum 5 = prefixSum 4 + weight 4 from partial_succ 4]
  exact (show (265337654997729049863/500000000000000000000 : ℝ) ≤ (125642579517126477273/250000000000000000000) + (182321556793954626211/1000000000000000000000)*(38537669956814576073/250000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix4 (mul_le_mul step4 step5 (by norm_num) (logStep_nonneg 4)))

private theorem lowerPrefix6 : (551259264946808807567/1000000000000000000000 : ℝ) ≤ prefixSum 6 := by
  rw [show prefixSum 6 = prefixSum 5 + weight 5 from partial_succ 5]
  exact (show (551259264946808807567/1000000000000000000000 : ℝ) ≤ (265337654997729049863/500000000000000000000) + (38537669956814576073/250000000000000000000)*(66765696312261311573/500000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix5 (mul_le_mul step5 step6 (by norm_num) (logStep_nonneg 5)))

private theorem lowerPrefix7 : (566986997725549494327/1000000000000000000000 : ℝ) ≤ prefixSum 7 := by
  rw [show prefixSum 7 = prefixSum 6 + weight 6 from partial_succ 6]
  exact (show (566986997725549494327/1000000000000000000000 : ℝ) ≤ (551259264946808807567/1000000000000000000000) + (66765696312261311573/500000000000000000000)*(58891517828191727269/500000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix6 (mul_le_mul step6 step7 (by norm_num) (logStep_nonneg 6)))

private theorem lowerPrefix8 : (579396679098050196827/1000000000000000000000 : ℝ) ≤ prefixSum 8 := by
  rw [show prefixSum 8 = prefixSum 7 + weight 7 from partial_succ 7]
  exact (show (579396679098050196827/1000000000000000000000 : ℝ) ≤ (566986997725549494327/1000000000000000000000) + (58891517828191727269/500000000000000000000)*(105360515657826301227/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix7 (mul_le_mul step7 step8 (by norm_num) (logStep_nonneg 7)))

private theorem lowerPrefix9 : (294719304394837003179/500000000000000000000 : ℝ) ≤ prefixSum 9 := by
  rw [show prefixSum 9 = prefixSum 8 + weight 8 from partial_succ 8]
  exact (show (294719304394837003179/500000000000000000000 : ℝ) ≤ (579396679098050196827/1000000000000000000000) + (105360515657826301227/1000000000000000000000)*(95310179804324860043/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix8 (mul_le_mul step8 step9 (by norm_num) (logStep_nonneg 8)))

private theorem lowerPrefix10 : (298865839387788757067/500000000000000000000 : ℝ) ≤ prefixSum 10 := by
  rw [show prefixSum 10 = prefixSum 9 + weight 9 from partial_succ 9]
  exact (show (298865839387788757067/500000000000000000000 : ℝ) ≤ (294719304394837003179/500000000000000000000) + (95310179804324860043/1000000000000000000000)*(87011376989629766167/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix9 (mul_le_mul step9 step10 (by norm_num) (logStep_nonneg 9)))

private theorem lowerPrefix11 : (604696304988230323409/1000000000000000000000 : ℝ) ≤ prefixSum 11 := by
  rw [show prefixSum 11 = prefixSum 10 + weight 10 from partial_succ 10]
  exact (show (604696304988230323409/1000000000000000000000 : ℝ) ≤ (298865839387788757067/500000000000000000000) + (87011376989629766167/1000000000000000000000)*(80042707673536425823/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix10 (mul_le_mul step10 step11 (by norm_num) (logStep_nonneg 10)))

private theorem lowerPrefix12 : (9541064183431394709/15625000000000000000 : ℝ) ≤ prefixSum 12 := by
  rw [show prefixSum 12 = prefixSum 11 + weight 11 from partial_succ 11]
  exact (show (9541064183431394709/15625000000000000000 : ℝ) ≤ (604696304988230323409/1000000000000000000000) + (80042707673536425823/1000000000000000000000)*(74107972153721878469/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix11 (mul_le_mul step11 step12 (by norm_num) (logStep_nonneg 11)))

private theorem lowerPrefix13 : (615741029538569571713/1000000000000000000000 : ℝ) ≤ prefixSum 13 := by
  rw [show prefixSum 13 = prefixSum 12 + weight 12 from partial_succ 12]
  exact (show (615741029538569571713/1000000000000000000000 : ℝ) ≤ (9541064183431394709/15625000000000000000) + (74107972153721878469/1000000000000000000000)*(68992871486951451473/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix12 (mul_le_mul step12 step13 (by norm_num) (logStep_nonneg 12)))

private theorem lowerPrefix14 : (620193727433371919357/1000000000000000000000 : ℝ) ≤ prefixSum 14 := by
  rw [show prefixSum 14 = prefixSum 13 + weight 13 from partial_succ 13]
  exact (show (620193727433371919357/1000000000000000000000 : ℝ) ≤ (615741029538569571713/1000000000000000000000) + (68992871486951451473/1000000000000000000000)*(8067315142196396459/125000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix13 (mul_le_mul step13 step14 (by norm_num) (logStep_nonneg 13)))

private theorem lowerPrefix15 : (124821270173985831569/200000000000000000000 : ℝ) ≤ prefixSum 15 := by
  rw [show prefixSum 15 = prefixSum 14 + weight 14 from partial_succ 14]
  exact (show (124821270173985831569/200000000000000000000 : ℝ) ≤ (620193727433371919357/1000000000000000000000) + (8067315142196396459/125000000000000000000)*(3031231090821742129/50000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix14 (mul_le_mul step14 step15 (by norm_num) (logStep_nonneg 14)))

private theorem lowerPrefix16 : (627571558092603317709/1000000000000000000000 : ℝ) ≤ prefixSum 16 := by
  rw [show prefixSum 16 = prefixSum 15 + weight 15 from partial_succ 15]
  exact (show (627571558092603317709/1000000000000000000000 : ℝ) ≤ (124821270173985831569/200000000000000000000) + (3031231090821742129/50000000000000000000)*(28579206919974305979/500000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix15 (mul_le_mul step15 step16 (by norm_num) (logStep_nonneg 15)))

private theorem lowerPrefix17 : (630661954701145812127/1000000000000000000000 : ℝ) ≤ prefixSum 17 := by
  rw [show prefixSum 17 = prefixSum 16 + weight 16 from partial_succ 16]
  exact (show (630661954701145812127/1000000000000000000000 : ℝ) ≤ (627571558092603317709/1000000000000000000000) + (28579206919974305979/500000000000000000000)*(54067221270275767801/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix16 (mul_le_mul step16 step17 (by norm_num) (logStep_nonneg 16)))

private theorem lowerPrefix18 : (63343524059847890099/100000000000000000000 : ℝ) ≤ prefixSum 18 := by
  rw [show prefixSum 18 = prefixSum 17 + weight 17 from partial_succ 17]
  exact (show (63343524059847890099/100000000000000000000 : ℝ) ≤ (630661954701145812127/1000000000000000000000) + (54067221270275767801/1000000000000000000000)*(25646647193775266713/500000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix17 (mul_le_mul step17 step18 (by norm_num) (logStep_nonneg 17)))

private theorem lowerPrefix19 : (317968924426219248343/500000000000000000000 : ℝ) ≤ prefixSum 19 := by
  rw [show prefixSum 19 = prefixSum 18 + weight 18 from partial_succ 18]
  exact (show (317968924426219248343/500000000000000000000 : ℝ) ≤ (63343524059847890099/100000000000000000000) + (25646647193775266713/500000000000000000000)*(9758032833886400613/200000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix18 (mul_le_mul step18 step19 (by norm_num) (logStep_nonneg 18)))

private theorem lowerPrefix20 : (159551892013107365683/250000000000000000000 : ℝ) ≤ prefixSum 20 := by
  rw [show prefixSum 20 = prefixSum 19 + weight 19 from partial_succ 19]
  exact (show (159551892013107365683/250000000000000000000 : ℝ) ≤ (317968924426219248343/500000000000000000000) + (9758032833886400613/200000000000000000000)*(23260007817446428489/500000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix19 (mul_le_mul step19 step20 (by norm_num) (logStep_nonneg 19)))

private theorem lowerPrefix21 : (640275464742223197943/1000000000000000000000 : ℝ) ≤ prefixSum 21 := by
  rw [show prefixSum 21 = prefixSum 20 + weight 20 from partial_succ 20]
  exact (show (640275464742223197943/1000000000000000000000 : ℝ) ≤ (159551892013107365683/250000000000000000000) + (23260007817446428489/500000000000000000000)*(44451762570833837327/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix20 (mul_le_mul step20 step21 (by norm_num) (logStep_nonneg 20)))

private theorem lowerPrefix22 : (5016932145449013679/7812500000000000000 : ℝ) ≤ prefixSum 22 := by
  rw [show prefixSum 22 = prefixSum 21 + weight 21 from partial_succ 21]
  exact (show (5016932145449013679/7812500000000000000 : ℝ) ≤ (640275464742223197943/1000000000000000000000) + (44451762570833837327/1000000000000000000000)*(1063990360469898221/25000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix21 (mul_le_mul step21 step22 (by norm_num) (logStep_nonneg 21)))

private theorem lowerPrefix23 : (643904682964062009519/1000000000000000000000 : ℝ) ≤ prefixSum 23 := by
  rw [show prefixSum 23 = prefixSum 22 + weight 22 from partial_succ 22]
  exact (show (643904682964062009519/1000000000000000000000 : ℝ) ≤ (5016932145449013679/7812500000000000000) + (1063990360469898221/25000000000000000000)*(20410997260127564777/500000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix22 (mul_le_mul step22 step23 (by norm_num) (logStep_nonneg 22)))

private theorem lowerPrefix24 : (322752875350742878439/500000000000000000000 : ℝ) ≤ prefixSum 24 := by
  rw [show prefixSum 24 = prefixSum 23 + weight 23 from partial_succ 23]
  exact (show (322752875350742878439/500000000000000000000 : ℝ) ≤ (643904682964062009519/1000000000000000000000) + (20410997260127564777/500000000000000000000)*(39220713153281296269/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix23 (mul_le_mul step23 step24 (by norm_num) (logStep_nonneg 23)))

private theorem lowerPrefix25 : (161746488319902938877/250000000000000000000 : ℝ) ≤ prefixSum 25 := by
  rw [show prefixSum 25 = prefixSum 24 + weight 24 from partial_succ 24]
  exact (show (161746488319902938877/250000000000000000000 : ℝ) ≤ (322752875350742878439/500000000000000000000) + (39220713153281296269/1000000000000000000000)*(7548065596569405743/200000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix24 (mul_le_mul step24 step25 (by norm_num) (logStep_nonneg 24)))

private theorem lowerPrefix26 : (162089620024646011807/250000000000000000000 : ℝ) ≤ prefixSum 26 := by
  rw [show prefixSum 26 = prefixSum 25 + weight 25 from partial_succ 25]
  exact (show (162089620024646011807/250000000000000000000 : ℝ) ≤ (161746488319902938877/250000000000000000000) + (7548065596569405743/200000000000000000000)*(18183822085437424877/500000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix25 (mul_le_mul step25 step26 (by norm_num) (logStep_nonneg 25)))

private theorem lowerPrefix27 : (649634668730966689531/1000000000000000000000 : ℝ) ≤ prefixSum 27 := by
  rw [show prefixSum 27 = prefixSum 26 + weight 26 from partial_succ 26]
  exact (show (649634668730966689531/1000000000000000000000 : ℝ) ≤ (162089620024646011807/250000000000000000000) + (18183822085437424877/500000000000000000000)*(35091319811270103243/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix26 (mul_le_mul step26 step27 (by norm_num) (logStep_nonneg 26)))

private theorem lowerPrefix28 : (81353039865364540449/125000000000000000000 : ℝ) ≤ prefixSum 28 := by
  rw [show prefixSum 28 = prefixSum 27 + weight 27 from partial_succ 27]
  exact (show (81353039865364540449/125000000000000000000 : ℝ) ≤ (649634668730966689531/1000000000000000000000) + (35091319811270103243/1000000000000000000000)*(33901551675681348229/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix27 (mul_le_mul step27 step28 (by norm_num) (logStep_nonneg 27)))

private theorem lowerPrefix29 : (325967972397893192127/500000000000000000000 : ℝ) ≤ prefixSum 29 := by
  rw [show prefixSum 29 = prefixSum 28 + weight 28 from partial_succ 28]
  exact (show (325967972397893192127/500000000000000000000 : ℝ) ≤ (81353039865364540449/125000000000000000000) + (33901551675681348229/1000000000000000000000)*(6557964564598174103/200000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix28 (mul_le_mul step28 step29 (by norm_num) (logStep_nonneg 28)))

private theorem lowerPrefix30 : (652976978988382061197/1000000000000000000000 : ℝ) ≤ prefixSum 30 := by
  rw [show prefixSum 30 = prefixSum 29 + weight 29 from partial_succ 29]
  exact (show (652976978988382061197/1000000000000000000000 : ℝ) ≤ (325967972397893192127/500000000000000000000) + (6557964564598174103/200000000000000000000)*(7937174578645075289/250000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix29 (mul_le_mul step29 step30 (by norm_num) (logStep_nonneg 29)))

private theorem lowerPrefix31 : (653953939096032064339/1000000000000000000000 : ℝ) ≤ prefixSum 31 := by
  rw [show prefixSum 31 = prefixSum 30 + weight 30 from partial_succ 30]
  exact (show (653953939096032064339/1000000000000000000000 : ℝ) ≤ (652976978988382061197/1000000000000000000000) + (7937174578645075289/250000000000000000000)*(30771658666753688371/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix30 (mul_le_mul step30 step31 (by norm_num) (logStep_nonneg 30)))

private theorem lowerPrefix32 : (327436282144132614457/500000000000000000000 : ℝ) ≤ prefixSum 32 := by
  rw [show prefixSum 32 = prefixSum 31 + weight 31 from partial_succ 31]
  exact (show (327436282144132614457/500000000000000000000 : ℝ) ≤ (653953939096032064339/1000000000000000000000) + (30771658666753688371/1000000000000000000000)*(29852963149681154209/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix31 (mul_le_mul step31 step32 (by norm_num) (logStep_nonneg 31)))

private theorem lowerPrefix33 : (131147585631668490639/200000000000000000000 : ℝ) ≤ prefixSum 33 := by
  rw [show prefixSum 33 = prefixSum 32 + weight 32 from partial_succ 32]
  exact (show (131147585631668490639/200000000000000000000 : ℝ) ≤ (327436282144132614457/500000000000000000000) + (29852963149681154209/1000000000000000000000)*(28987536873252290039/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix32 (mul_le_mul step32 step33 (by norm_num) (logStep_nonneg 32)))

private theorem lowerPrefix34 : (656554532493166416451/1000000000000000000000 : ℝ) ≤ prefixSum 34 := by
  rw [show prefixSum 34 = prefixSum 33 + weight 33 from partial_succ 33]
  exact (show (656554532493166416451/1000000000000000000000 : ℝ) ≤ (131147585631668490639/200000000000000000000) + (28987536873252290039/1000000000000000000000)*(14085438483348160959/500000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix33 (mul_le_mul step33 step34 (by norm_num) (logStep_nonneg 33)))

private theorem lowerPrefix35 : (657326385624033476663/1000000000000000000000 : ℝ) ≤ prefixSum 35 := by
  rw [show prefixSum 35 = prefixSum 34 + weight 34 from partial_succ 34]
  exact (show (657326385624033476663/1000000000000000000000 : ℝ) ≤ (656554532493166416451/1000000000000000000000) + (14085438483348160959/500000000000000000000)*(27398974188114442743/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix34 (mul_le_mul step34 step35 (by norm_num) (logStep_nonneg 34)))

private theorem lowerPrefix36 : (65805706823747987311/100000000000000000000 : ℝ) ≤ prefixSum 36 := by
  rw [show prefixSum 36 = prefixSum 35 + weight 35 from partial_succ 35]
  exact (show (65805706823747987311/100000000000000000000 : ℝ) ≤ (657326385624033476663/1000000000000000000000) + (27398974188114442743/1000000000000000000000)*(13334123541080662529/500000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix35 (mul_le_mul step35 step36 (by norm_num) (logStep_nonneg 35)))

private theorem lowerPrefix37 : (26349991557078454013/40000000000000000000 : ℝ) ≤ prefixSum 37 := by
  rw [show prefixSum 37 = prefixSum 36 + weight 36 from partial_succ 36]
  exact (show (26349991557078454013/40000000000000000000 : ℝ) ≤ (65805706823747987311/100000000000000000000) + (13334123541080662529/500000000000000000000)*(12987743201630329011/500000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix36 (mul_le_mul step36 step37 (by norm_num) (logStep_nonneg 36)))

private theorem lowerPrefix38 : (65940743130401763611/100000000000000000000 : ℝ) ≤ prefixSum 38 := by
  rw [show prefixSum 38 = prefixSum 37 + weight 37 from partial_succ 37]
  exact (show (65940743130401763611/100000000000000000000 : ℝ) ≤ (26349991557078454013/40000000000000000000) + (12987743201630329011/500000000000000000000)*(25317807984289875403/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix37 (mul_le_mul step37 step38 (by norm_num) (logStep_nonneg 37)))

private theorem lowerPrefix39 : (1650081485320527801/2500000000000000000 : ℝ) ≤ prefixSum 39 := by
  rw [show prefixSum 39 = prefixSum 38 + weight 38 from partial_succ 38]
  exact (show (1650081485320527801/2500000000000000000 : ℝ) ≤ (65940743130401763611/100000000000000000000) + (25317807984289875403/1000000000000000000000)*(12346306295185750507/500000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix38 (mul_le_mul step38 step39 (by norm_num) (logStep_nonneg 38)))

private theorem lowerPrefix40 : (330313812816864678199/500000000000000000000 : ℝ) ≤ prefixSum 40 := by
  rw [show prefixSum 40 = prefixSum 39 + weight 39 from partial_succ 39]
  exact (show (330313812816864678199/500000000000000000000 : ℝ) ≤ (1650081485320527801/2500000000000000000) + (12346306295185750507/500000000000000000000)*(24097551579060502051/1000000000000000000000) by norm_num).trans
    (add_le_add lowerPrefix39 (mul_le_mul step39 step40 (by norm_num) (logStep_nonneg 39)))

private theorem logConstantUpper : Real.log (5370904001/2000000000 : ℝ) ≤ (197569811324660757861/200000000000000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (3370904001/7370904001 : ℝ)) (by norm_num) (by norm_num) 32
  rw [show (1+(3370904001/7370904001:ℝ))/(1-(3370904001/7370904001:ℝ)) = (5370904001/2000000000:ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

private theorem logTwoUpper : Real.log (2 : ℝ) ≤ (346573590279972654709/500000000000000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1/3 : ℝ)) (by norm_num) (by norm_num) 24
  rw [show (1+(1/3:ℝ))/(1-(1/3:ℝ)) = (2:ℝ) by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]

theorem target_bound : target_pred (5370904001/2000000000) := by
  obtain ⟨S,hS⟩ := partial_converges
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨Real.exp (S/Real.log 2), ?_, ?_⟩
  · have hlim := ((hS.sub boundaryVanishes).div_const (Real.log 2)).rexp
    simpa only [sub_zero,← khinchinProduct] using hlim
  · rw [← Real.exp_log (show (0:ℝ) < 5370904001/2000000000 by norm_num)]
    apply Real.exp_le_exp.mpr
    apply (le_div_iff₀ hl).mpr
    calc
      _ ≤ (197569811324660757861/200000000000000000000 : ℝ) * (346573590279972654709/500000000000000000000) :=
        mul_le_mul logConstantUpper logTwoUpper hl.le (by norm_num)
      _ ≤ (330313812816864678199/500000000000000000000 : ℝ) + potential 40 := by norm_num [potential,z]
      _ ≤ _ := (add_le_add lowerPrefix40 (le_rfl : potential 40 ≤ _)).trans
        (lowerByPartial hS 40)

end SharpBounds

#print axioms SharpBounds.target_bound

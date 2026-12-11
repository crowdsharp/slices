import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21NivenConstWidthBound (W : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21NivenConstWidthBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ni/b21-niven-const-width/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: Niven's constant `1 + ∑_{k ≥ 2} (1 - (ζ(k))⁻¹)` lies in
    a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W`. -/
def B21NivenConstWidthBound (W : ℝ) : Prop :=
  let cNiv : ℝ := 1 + ∑' k : ℕ, (1 - (∑' n : ℕ, ((n + 1 : ℝ) ^ (k + 2))⁻¹)⁻¹)
  ∃ (lo hi : ℚ), (lo : ℝ) ≤ cNiv ∧ cNiv ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

private noncomputable def zterm (k n : ℕ) : ℝ := (((n:ℝ)+1)^(k+2))⁻¹
private noncomputable def zeta (k : ℕ) : ℝ := ∑' n, zterm k n
private noncomputable def nivenTerm (k : ℕ) : ℝ := 1-(zeta k)⁻¹
private noncomputable def ztail (k : ℕ) : ℝ := ∑' n, zterm k (n+1)

private theorem zterm_sum (k : ℕ) : Summable (zterm k) := by
  have h := Real.summable_nat_pow_inv.mpr (show 1<k+2 by omega)
  have ht := (summable_nat_add_iff 1).mpr h
  change Summable (fun n : ℕ => (((n:ℝ)+1)^(k+2))⁻¹)
  simpa only [Nat.cast_add,Nat.cast_one] using ht

private theorem zeta_split (k : ℕ) : zeta k=1+ztail k := by
  have h := (zterm_sum k).tsum_eq_zero_add
  simpa only [zeta,ztail,zterm,Nat.cast_zero,zero_add,one_pow,inv_one] using h

private theorem tail_ge (k : ℕ) : 0 ≤ ztail k := by
  apply tsum_nonneg
  intro i
  unfold zterm
  positivity

private theorem zeta_ge (k : ℕ) : 1 ≤ zeta k := by
  rw [zeta_split]
  exact le_add_of_nonneg_right (tail_ge k)

private theorem integral_tail (k N : ℕ) (hN : 0<N) :
    let P := ∑ n ∈ Finset.range N,zterm k n
    P + (((N:ℝ)+1)^(k+1))⁻¹/((k:ℝ)+1) ≤ zeta k ∧
    zeta k ≤ P + ((N:ℝ)^(k+1))⁻¹/((k:ℝ)+1) := by
  let f (x : ℝ) := x^(-((k+2:ℕ):ℝ))
  have hp (M : ℕ) (hM : 0<M) : 0 < (M:ℝ) := by exact_mod_cast hM
  have he : -((k+2:ℕ):ℝ) < -1 := by push_cast; linarith only [show (0:ℝ) ≤ k from Nat.cast_nonneg _]
  have hpos (M : ℕ) (x : ℝ) (hx : x ∈ Set.Ioi (M:ℝ)) : 0 ≤ f x := by
    have hx' : (M:ℝ) < x := hx
    have h0 : 0 ≤ (M:ℝ) := Nat.cast_nonneg M
    exact Real.rpow_nonneg (h0.trans hx'.le) _
  have ha (M : ℕ) (hM : 0<M) : AntitoneOn f (Set.Ici (M:ℝ)) := by
    intro a ha b _ hab
    exact Real.rpow_le_rpow_of_nonpos ((hp M hM).trans_le ha) hab (neg_nonpos.mpr (Nat.cast_nonneg (k+2)))
  have hI (M : ℕ) (hM : 0<M) :
      (∫ t in Set.Ioi (M:ℝ), f t) = ((M:ℝ)^(k+1))⁻¹/((k:ℝ)+1) := by
    dsimp [f]
    rw [integral_Ioi_rpow_of_lt he (hp M hM)]
    rw [show -((k+2:ℕ):ℝ)+1 = -((k+1:ℕ):ℝ) by push_cast; ring,
      Real.rpow_neg (by positivity),Real.rpow_natCast,Nat.cast_add,Nat.cast_one,neg_div_neg_eq]
  have hs : Summable (fun n : ℕ => f n) := by
    simpa only [f,Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_natCast] using
      (Real.summable_nat_pow_inv.mpr (show 1<k+2 by omega))
  have hlo := (ha (N+1) (by omega)).integral_le_tsum_comp_add (N+1) hs (hpos (N+1))
  have hhi := (ha N hN).tsum_comp_add_le_integral N
    (integrableOn_Ioi_rpow_of_lt he (hp N hN)) (hpos N)
  rw [hI (N+1) (by omega)] at hlo
  rw [hI N hN] at hhi
  have hf (n : ℕ) : f n = ((n:ℝ)^(k+2))⁻¹ := by
    change (n:ℝ)^(-((k+2:ℕ):ℝ)) = _
    rw [Real.rpow_neg (Nat.cast_nonneg n),Real.rpow_natCast]
  simp only [hf,Nat.cast_add,Nat.cast_one,add_assoc] at hlo hhi
  have hfun (i : ℕ) : f ((i:ℝ)+((N:ℝ)+1)) =
      ((((i:ℝ)+((N:ℝ)+1))^(k+2))⁻¹) := by
    simpa only [Nat.cast_add,Nat.cast_one,add_assoc] using hf (i+N+1)
  simp only [hfun] at hlo hhi
  have hspl := (zterm_sum k).sum_add_tsum_nat_add N
  change (∑ n ∈ Finset.range N,zterm k n)+(∑' n, zterm k (n+N)) = zeta k at hspl
  rw [← hspl]
  simp only [zterm,Nat.cast_add,Nat.cast_one,add_assoc]
  exact ⟨add_le_add_right hlo _,add_le_add_right hhi _⟩

private theorem inner_bound (k : ℕ) (lo hi : ℝ)
    (hlo : lo ≤ (∑ n ∈ Finset.range 32,zterm k n)+(33:ℝ)^(-(↑(k+1):ℝ))/((k:ℝ)+1))
    (hhi : (∑ n ∈ Finset.range 32,zterm k n)+(32:ℝ)^(-(↑(k+1):ℝ))/((k:ℝ)+1) ≤ hi) :
    lo ≤ zeta k ∧ zeta k ≤ hi := by
  have h := integral_tail k 32 (by decide)
  norm_num only [Nat.cast_ofNat,show (32:ℝ)+1=33 by norm_num] at h
  simp only [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 32),Real.rpow_neg (by norm_num : (0:ℝ) ≤ 33),
    Real.rpow_natCast] at hlo hhi
  exact ⟨hlo.trans h.1,h.2.trans hhi⟩

private theorem niven_bracket (k : ℕ) (l u lo hi : ℝ)
    (h : l ≤ zeta k ∧ zeta k ≤ u) (hl : 0 < l)
    (ha : lo ≤ 1-l⁻¹) (hb : 1-u⁻¹ ≤ hi) : lo ≤ nivenTerm k ∧ nivenTerm k ≤ hi := by
  have hZ := (zero_lt_one.trans_le (zeta_ge k))
  have hleft := inv_anti₀ hl h.1
  have hright := inv_anti₀ hZ h.2
  unfold nivenTerm
  constructor <;> linarith only [ha,hb,hleft,hright]

private theorem ztail_zero_le : ztail 0 ≤ 1 := by
  have hi := integral_tail 0 1 (by decide)
  have h := hi.2
  rw [zeta_split] at h
  norm_num [Finset.sum_range_succ,zterm] at h
  linarith

private theorem niven_nonneg (k : ℕ) : 0 ≤ nivenTerm k := by
  have h := inv_anti₀ zero_lt_one (zeta_ge k)
  rw [inv_one] at h
  unfold nivenTerm
  linarith

private theorem niven_majorant (k : ℕ) : nivenTerm k ≤ (1/2:ℝ)^k := by
  have hratio : nivenTerm k ≤ ztail k := by
    unfold nivenTerm
    rw [zeta_split]
    have ht := tail_ge k
    have hpos : 0 < 1+ztail k := by linarith
    rw [inv_eq_one_div]
    have hh : 1-ztail k ≤ 1/(1+ztail k) := (le_div_iff₀ hpos).2
      (by nlinarith only [sq_nonneg (ztail k)])
    linarith only [hh]
  refine hratio.trans ?_
  have hmul : ztail k ≤ (1/2:ℝ)^k * ztail 0 := by
    unfold ztail
    rw [← tsum_mul_left]
    apply Summable.tsum_le_tsum
    · intro i
      have hbase : (2:ℝ) ≤ ((i+1:ℕ):ℝ)+1 := by push_cast; linarith only [show (0:ℝ) ≤ i from Nat.cast_nonneg _]
      have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hbase k
      have hi := inv_anti₀ (by positivity : (0:ℝ) < (2:ℝ)^k) hpow
      unfold zterm
      rw [show k+2=k+2 from rfl,pow_add,mul_inv,Nat.zero_add,div_pow,one_pow,one_div]
      exact mul_le_mul_of_nonneg_right hi (by positivity)
    · exact (summable_nat_add_iff 1).mpr (zterm_sum k)
    · exact ((summable_nat_add_iff 1).mpr (zterm_sum 0)).mul_left _
  exact hmul.trans (by
    calc
      _ ≤ (1/2:ℝ)^k*1 := mul_le_mul_of_nonneg_left ztail_zero_le (by positivity)
      _ = _ := mul_one _)

private theorem niven_summable : Summable nivenTerm :=
  Summable.of_nonneg_of_le niven_nonneg niven_majorant
    (summable_geometric_of_lt_one (by norm_num) (by norm_num))

private theorem niven_tail (K : ℕ) :
    0 ≤ ∑' j, nivenTerm (j+K) ∧ (∑' j, nivenTerm (j+K)) ≤ 2*(1/2:ℝ)^K := by
  constructor
  · exact tsum_nonneg (fun _ => niven_nonneg _)
  · calc
      _ ≤ ∑' j : ℕ, (1/2:ℝ)^(j+K) := Summable.tsum_le_tsum
        (fun j => niven_majorant (j+K)) ((summable_nat_add_iff K).mpr niven_summable)
        ((summable_nat_add_iff K).mpr (summable_geometric_of_lt_one (by norm_num) (by norm_num)))
      _ = _ := by
        simp only [pow_add,tsum_mul_right,tsum_geometric_of_lt_one (r:=(1/2:ℝ)) (by norm_num) (by norm_num)]
        norm_num

set_option maxRecDepth 4096 in
private theorem num_0 : (489876813/1250000000:ℝ) ≤ nivenTerm 0 ∧ nivenTerm 0 ≤ (3922514231/10000000000:ℝ) := by
  apply niven_bracket 0 (16444702931/10000000000:ℝ) (16454172629/10000000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 4096 in
private theorem num_1 : (420207131/2500000000:ℝ) ≤ nivenTerm 1 ∧ nivenTerm 1 ≤ (840515113/5000000000:ℝ) := by
  apply niven_bracket 1 (12020427791/10000000000:ℝ) (12020719237/10000000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 4096 in
private theorem num_2 : (380306149/5000000000:ℝ) ≤ nivenTerm 2 ∧ nivenTerm 2 ≤ (380309979/5000000000:ℝ) := by
  apply niven_bracket 2 (2164645607/2000000000:ℝ) (10823237007/10000000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 4096 in
private theorem num_3 : (356126473/10000000000:ℝ) ≤ nivenTerm 3 ∧ nivenTerm 3 ≤ (89031683/2500000000:ℝ) := by
  apply niven_bracket 3 (518463871/500000000:ℝ) (10369277697/10000000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 4096 in
private theorem num_4 : (21309259/1250000000:ℝ) ≤ nivenTerm 4 ∧ nivenTerm 4 ≤ (170474083/10000000000:ℝ) := by
  apply niven_bracket 4 (2034686123/2000000000:ℝ) (16277489/16000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 4096 in
private theorem num_5 : (517509/62500000:ℝ) ≤ nivenTerm 5 ∧ nivenTerm 5 ≤ (41400721/5000000000:ℝ) := by
  apply niven_bracket 5 (10083492773/10000000000:ℝ) (5041746387/5000000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 4096 in
private theorem num_6 : (40607987/10000000000:ℝ) ≤ nivenTerm 6 ∧ nivenTerm 6 ≤ (40607989/10000000000:ℝ) := by
  apply niven_bracket 6 (10040773561/10000000000:ℝ) (5020386781/5000000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 4096 in
private theorem num_7 : (2505459/1250000000:ℝ) ≤ nivenTerm 7 ∧ nivenTerm 7 ≤ (10021837/5000000000:ℝ) := by
  apply niven_bracket 7 (1252510491/1250000000:ℝ) (10020083929/10000000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 4096 in
private theorem num_8 : (9935869/10000000000:ℝ) ≤ nivenTerm 8 ∧ nivenTerm 8 ≤ (9935871/10000000000:ℝ) := by
  apply niven_bracket 8 (10009945751/10000000000:ℝ) (1251243219/1250000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 4096 in
private theorem num_9 : (1234861/2500000000:ℝ) ≤ nivenTerm 9 ∧ nivenTerm 9 ≤ (2469723/5000000000:ℝ) := by
  apply niven_bracket 9 (5002470943/5000000000:ℝ) (10004941887/10000000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 4096 in
private theorem num_10 : (2460259/10000000000:ℝ) ≤ nivenTerm 10 ∧ nivenTerm 10 ≤ (2460261/10000000000:ℝ) := by
  apply niven_bracket 10 (2000492173/2000000000:ℝ) (5001230433/5000000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 4096 in
private theorem num_11 : (613491/5000000000:ℝ) ≤ nivenTerm 11 ∧ nivenTerm 11 ≤ (153373/1250000000:ℝ) := by
  apply niven_bracket 11 (10001227133/10000000000:ℝ) (5000613567/5000000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

set_option maxRecDepth 4096 in
private theorem num_12 : (612443/10000000000:ℝ) ≤ nivenTerm 12 ∧ nivenTerm 12 ≤ (122489/2000000000:ℝ) := by
  apply niven_bracket 12 (10000612481/10000000000:ℝ) (5000306241/5000000000:ℝ)
  · apply inner_bound
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
    · norm_num [zterm,Finset.sum_range_succ,Real.rpow_neg,Real.rpow_natCast]
  · norm_num
  · norm_num
  · norm_num

private theorem niven_cert : (1704968/1000000:ℝ) ≤ 1+(∑' k,nivenTerm k) ∧
    1+(∑' k,nivenTerm k) ≤ (1705584/1000000:ℝ) := by
  rw [← niven_summable.sum_add_tsum_nat_add 13]
  have ht := niven_tail 13
  norm_num at ht
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  constructor
  · linarith only [ht.1,num_0.1,num_1.1,num_2.1,num_3.1,num_4.1,num_5.1,num_6.1,num_7.1,num_8.1,num_9.1,num_10.1,num_11.1,num_12.1]
  · linarith only [ht.2,num_0.2,num_1.2,num_2.2,num_3.2,num_4.2,num_5.2,num_6.2,num_7.2,num_8.2,num_9.2,num_10.2,num_11.2,num_12.2]

theorem target_bound : B21NivenConstWidthBound (616/1000000) := by
  refine ⟨1704968/1000000,1705584/1000000,?_,?_,?_⟩
  · convert niven_cert.1 using 1 <;> norm_num [nivenTerm,zeta,zterm]
  · convert niven_cert.2 using 1 <;> norm_num [nivenTerm,zeta,zterm]
  · norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

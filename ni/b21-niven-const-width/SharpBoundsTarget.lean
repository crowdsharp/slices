/- CrowdSharp Record #31052 | b21-niven-const-width = 6.16e-04 (616/1000000) (exact: 77/125000)
   Contributor: albenweeks (solver)
   Offsite credit: N/A | Source: N/A
   Reference: https://github.com/crowdsharp/slices/tree/main/ni/b21-niven-const-width
   SHA-256: 73cbe216fdb767d2aea7ca923e5067bdba5db7a8ac984e447e0700198ebd45b8
-/

import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.Real.Pi.Bounds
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

set_option maxHeartbeats 800000
set_option maxRecDepth 4096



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

private def roundedPowers (D e : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => roundedPowers D e n + D / (n + 1) ^ e

private theorem roundedPowers_eq_sum (D e N : ℕ) :
    roundedPowers D e N = ∑ n ∈ Finset.range N, D / (n + 1) ^ e := by
  induction N with
  | zero => simp [roundedPowers]
  | succ n ih => rw [roundedPowers, ih, Finset.sum_range_succ]

private theorem rounded_zterm (D k n : ℕ) (hD : 0 < D) :
    ((D / (n + 1) ^ (k + 2) : ℕ) : ℝ) / D ≤ zterm k n ∧
    zterm k n ≤ (((D / (n + 1) ^ (k + 2) : ℕ) : ℝ) + 1) / D := by
  let d : ℕ := (n + 1) ^ (k + 2)
  have hd : 0 < d := by dsimp [d]; positivity
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have hval : zterm k n = (1 : ℝ) / d := by
    simp [zterm, d, Nat.cast_pow, Nat.cast_add, one_div]
  rw [hval]
  change ((D / d : ℕ) : ℝ) / D ≤ 1 / d ∧ 1 / d ≤ (((D / d : ℕ) : ℝ) + 1) / D
  constructor
  · apply (div_le_div_iff₀ hDr hdr).mpr
    simpa only [one_mul] using
      (show ((D / d : ℕ) : ℝ) * d ≤ D by exact_mod_cast Nat.div_mul_le_self D d)
  · apply (div_le_div_iff₀ hdr hDr).mpr
    simpa only [one_mul, Nat.cast_add, Nat.cast_one] using
      (show (D : ℝ) ≤ ((D / d + 1 : ℕ) : ℝ) * d by
        exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (D / d)) |>.le)

private theorem zeta_rounded (D k N : ℕ) (hD : 0 < D) (hN : 0 < N) :
    (roundedPowers D (k + 2) N : ℝ) / D +
        (((N : ℝ) + 1) ^ (k + 1))⁻¹ / ((k : ℝ) + 1) ≤ zeta k ∧
    zeta k ≤ ((roundedPowers D (k + 2) N : ℝ) + N) / D +
        ((N : ℝ) ^ (k + 1))⁻¹ / ((k : ℝ) + 1) := by
  have h := integral_tail k N hN
  dsimp only at h
  have h₁ := Finset.sum_le_sum (s := Finset.range N) fun n _ => (rounded_zterm D k n hD).1
  have h₂ := Finset.sum_le_sum (s := Finset.range N) fun n _ => (rounded_zterm D k n hD).2
  rw [← Finset.sum_div] at h₁ h₂
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    mul_one, ← Nat.cast_sum, ← roundedPowers_eq_sum] at h₁ h₂
  exact ⟨(add_le_add h₁ le_rfl).trans h.1, h.2.trans (add_le_add h₂ le_rfl)⟩

private theorem zeta_zero : zeta 0 = Real.pi ^ 2 / 6 := by
  have h := hasSum_zeta_two.tsum_eq
  rw [hasSum_zeta_two.summable.tsum_eq_zero_add] at h
  simpa [zeta, zterm, one_div, Nat.cast_add] using h

private theorem zeta_two : zeta 2 = Real.pi ^ 4 / 90 := by
  have h := hasSum_zeta_four.tsum_eq
  rw [hasSum_zeta_four.summable.tsum_eq_zero_add] at h
  simpa [zeta, zterm, one_div, Nat.cast_add] using h


private theorem nivenNumerical0 :
    (392072898145973371 / 1000000000000000000 : ℝ) ≤ nivenTerm 0 ∧ nivenTerm 0 ≤ (392072898145973372 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 0 (1644934066848226436 / 1000000000000000000 : ℝ) (1644934066848226437 / 1000000000000000000 : ℝ)
  ·
    rw [zeta_zero]
    have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14159265358979323846) Real.pi_gt_d20.le 2
    have h₂ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 2
    constructor <;> linarith only [h₁, h₂]
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical1 :
    (168092624853680591 / 1000000000000000000 : ℝ) ≤ nivenTerm 1 ∧ nivenTerm 1 ≤ (168092629994936171 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 1 (1202056899452436932 / 1000000000000000000 : ℝ) (1202056906881246874 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 1 512 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (1 + 2) 512 = 1202054999532613549 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical2 :
    (76061597078409832 / 1000000000000000000 : ℝ) ≤ nivenTerm 2 ∧ nivenTerm 2 ≤ (76061597078409834 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 2 (1082323233711138191 / 1000000000000000000 : ℝ) (1082323233711138192 / 1000000000000000000 : ℝ)
  ·
    rw [zeta_two]
    have h₁ := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 3.14159265358979323846) Real.pi_gt_d20.le 4
    have h₂ := pow_le_pow_left₀ Real.pi_pos.le Real.pi_lt_d20.le 4
    constructor <;> linarith only [h₁, h₂]
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical3 :
    (35612659164819989 / 1000000000000000000 : ℝ) ≤ nivenTerm 3 ∧ nivenTerm 3 ≤ (35612659998184404 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 3 (1036927754706919594 / 1000000000000000000 : ℝ) (1036927755602968987 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 3 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (3 + 2) 64 = 1036927740701807729 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical4 :
    (17047407728915502 / 1000000000000000000 : ℝ) ≤ nivenTerm 4 ∧ nivenTerm 4 ≤ (17047407742339800 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 4 (1017343061977717504 / 1000000000000000000 : ℝ) (1017343061991611476 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 4 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (4 + 2) 64 = 1017343061805346897 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical5 :
    (8280144161453549 / 1000000000000000000 : ℝ) ≤ nivenTerm 5 ∧ nivenTerm 5 ≤ (8280144161665501 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 5 (1008349277381818974 / 1000000000000000000 : ℝ) (1008349277382034479 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 5 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (5 + 2) 64 = 1008349277379609095 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical6 :
    (4060798874483236 / 1000000000000000000 : ℝ) ≤ nivenTerm 6 ∧ nivenTerm 6 ≤ (4060798874486615 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 6 (1004077356197942710 / 1000000000000000000 : ℝ) (1004077356197946115 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 6 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (6 + 2) 64 = 1004077356197913569 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical7 :
    (2004367269237788 / 1000000000000000000 : ℝ) ≤ nivenTerm 7 ∧ nivenTerm 7 ≤ (2004367269237906 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 7 (1002008392826082160 / 1000000000000000000 : ℝ) (1002008392826082277 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 7 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (7 + 2) 64 = 1002008392826081768 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical8 :
    (993586930969186 / 1000000000000000000 : ℝ) ≤ nivenTerm 8 ∧ nivenTerm 8 ≤ (993586930969253 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 8 (1000994575127818054 / 1000000000000000000 : ℝ) (1000994575127818120 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 8 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (8 + 2) 64 = 1000994575127818049 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical9 :
    (493944502375297 / 1000000000000000000 : ℝ) ≤ nivenTerm 9 ∧ nivenTerm 9 ≤ (493944502375363 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 9 (1000494188604119439 / 1000000000000000000 : ℝ) (1000494188604119504 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 9 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (9 + 2) 64 = 1000494188604119439 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical10 :
    (246026009615298 / 1000000000000000000 : ℝ) ≤ nivenTerm 10 ∧ nivenTerm 10 ≤ (246026009615364 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 10 (1000246086553308029 / 1000000000000000000 : ℝ) (1000246086553308094 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 10 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (10 + 2) 64 = 1000246086553308029 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical11 :
    (122698290860462 / 1000000000000000000 : ℝ) ≤ nivenTerm 11 ∧ nivenTerm 11 ≤ (122698290860528 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 11 (1000122713347578476 / 1000000000000000000 : ℝ) (1000122713347578541 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 11 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (11 + 2) 64 = 1000122713347578476 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical12 :
    (61244383954393 / 1000000000000000000 : ℝ) ≤ nivenTerm 12 ∧ nivenTerm 12 ≤ (61244383954459 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 12 (1000061248135058694 / 1000000000000000000 : ℝ) (1000061248135058759 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 12 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (12 + 2) 64 = 1000061248135058694 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical13 :
    (30587300695431 / 1000000000000000000 : ℝ) ≤ nivenTerm 13 ∧ nivenTerm 13 ≤ (30587300695497 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 13 (1000030588236307013 / 1000000000000000000 : ℝ) (1000030588236307078 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 13 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (13 + 2) 64 = 1000030588236307013 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical14 :
    (15282025864762 / 1000000000000000000 : ℝ) ≤ nivenTerm 14 ∧ nivenTerm 14 ≤ (15282025864828 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 14 (1000015282259408646 / 1000000000000000000 : ℝ) (1000015282259408711 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 14 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (14 + 2) 64 = 1000015282259408646 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical15 :
    (7637139311552 / 1000000000000000000 : ℝ) ≤ nivenTerm 15 ∧ nivenTerm 15 ≤ (7637139311618 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 15 (1000007637197637895 / 1000000000000000000 : ℝ) (1000007637197637960 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 15 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (15 + 2) 64 = 1000007637197637895 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical16 :
    (3817278693324 / 1000000000000000000 : ℝ) ≤ nivenTerm 16 ∧ nivenTerm 16 ≤ (3817278693390 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 16 (1000003817293264997 / 1000000000000000000 : ℝ) (1000003817293265062 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 16 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (16 + 2) 64 = 1000003817293264997 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical17 :
    (1908209075280 / 1000000000000000000 : ℝ) ≤ nivenTerm 17 ∧ nivenTerm 17 ≤ (1908209075346 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 17 (1000001908212716549 / 1000000000000000000 : ℝ) (1000001908212716614 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 17 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (17 + 2) 64 = 1000001908212716549 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical18 :
    (953961123826 / 1000000000000000000 : ℝ) ≤ nivenTerm 18 ∧ nivenTerm 18 ≤ (953961123892 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 18 (1000000953962033869 / 1000000000000000000 : ℝ) (1000000953962033934 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 18 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (18 + 2) 64 = 1000000953962033869 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical19 :
    (476932759320 / 1000000000000000000 : ℝ) ≤ nivenTerm 19 ∧ nivenTerm 19 ≤ (476932759386 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 19 (1000000476932986785 / 1000000000000000000 : ℝ) (1000000476932986850 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 19 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (19 + 2) 64 = 1000000476932986785 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical20 :
    (238450445866 / 1000000000000000000 : ℝ) ≤ nivenTerm 20 ∧ nivenTerm 20 ≤ (238450445932 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 20 (1000000238450502725 / 1000000000000000000 : ℝ) (1000000238450502790 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 20 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (20 + 2) 64 = 1000000238450502725 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical21 :
    (119219911748 / 1000000000000000000 : ℝ) ≤ nivenTerm 21 ∧ nivenTerm 21 ≤ (119219911814 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 21 (1000000119219925962 / 1000000000000000000 : ℝ) (1000000119219926027 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 21 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (21 + 2) 64 = 1000000119219925962 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical22 :
    (59608185495 / 1000000000000000000 : ℝ) ≤ nivenTerm 22 ∧ nivenTerm 22 ≤ (59608185561 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 22 (1000000059608189049 / 1000000000000000000 : ℝ) (1000000059608189114 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 22 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (22 + 2) 64 = 1000000059608189049 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical23 :
    (29803502624 / 1000000000000000000 : ℝ) ≤ nivenTerm 23 ∧ nivenTerm 23 ≤ (29803502690 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 23 (1000000029803503513 / 1000000000000000000 : ℝ) (1000000029803503578 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 23 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (23 + 2) 64 = 1000000029803503513 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical24 :
    (14901554603 / 1000000000000000000 : ℝ) ≤ nivenTerm 24 ∧ nivenTerm 24 ≤ (14901554669 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 24 (1000000014901554826 / 1000000000000000000 : ℝ) (1000000014901554891 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 24 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (24 + 2) 64 = 1000000014901554826 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical25 :
    (7450711732 / 1000000000000000000 : ℝ) ≤ nivenTerm 25 ∧ nivenTerm 25 ≤ (7450711798 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 25 (1000000007450711788 / 1000000000000000000 : ℝ) (1000000007450711853 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 25 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (25 + 2) 64 = 1000000007450711788 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical26 :
    (3725334009 / 1000000000000000000 : ℝ) ≤ nivenTerm 26 ∧ nivenTerm 26 ≤ (3725334075 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 26 (1000000003725334023 / 1000000000000000000 : ℝ) (1000000003725334088 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 26 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (26 + 2) 64 = 1000000003725334023 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical27 :
    (1862659718 / 1000000000000000000 : ℝ) ≤ nivenTerm 27 ∧ nivenTerm 27 ≤ (1862659784 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 27 (1000000001862659722 / 1000000000000000000 : ℝ) (1000000001862659787 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 27 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (27 + 2) 64 = 1000000001862659722 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical28 :
    (931327429 / 1000000000000000000 : ℝ) ≤ nivenTerm 28 ∧ nivenTerm 28 ≤ (931327495 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 28 (1000000000931327430 / 1000000000000000000 : ℝ) (1000000000931327495 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 28 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (28 + 2) 64 = 1000000000931327430 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical29 :
    (465662904 / 1000000000000000000 : ℝ) ≤ nivenTerm 29 ∧ nivenTerm 29 ≤ (465662970 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 29 (1000000000465662905 / 1000000000000000000 : ℝ) (1000000000465662970 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 29 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (29 + 2) 64 = 1000000000465662905 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical30 :
    (232831181 / 1000000000000000000 : ℝ) ≤ nivenTerm 30 ∧ nivenTerm 30 ≤ (232831247 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 30 (1000000000232831182 / 1000000000000000000 : ℝ) (1000000000232831247 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 30 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (30 + 2) 64 = 1000000000232831182 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem nivenNumerical31 :
    (116415499 / 1000000000000000000 : ℝ) ≤ nivenTerm 31 ∧ nivenTerm 31 ≤ (116415565 / 1000000000000000000 : ℝ) := by
  apply niven_bracket 31 (1000000000116415500 / 1000000000000000000 : ℝ) (1000000000116415565 / 1000000000000000000 : ℝ)
  ·
    have h := zeta_rounded 1000000000000000000 31 64 (by decide) (by decide)
    have hQ : roundedPowers 1000000000000000000 (31 + 2) 64 = 1000000000116415500 := by decide +kernel
    rw [hQ] at h
    refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩ <;> norm_num
  · norm_num
  · norm_num
  · norm_num

private theorem niven_cert :
    (1705211137010814797 / 1000000000000000000 : ℝ) ≤ 1 + (∑' k, nivenTerm k) ∧
    1 + (∑' k, nivenTerm k) ≤ (1705211143464737415 / 1000000000000000000 : ℝ) := by
  rw [← niven_summable.sum_add_tsum_nat_add 32]
  have ht := niven_tail 32
  norm_num at ht
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  constructor
  · linarith only [ht.1, nivenNumerical0.1, nivenNumerical1.1, nivenNumerical2.1, nivenNumerical3.1, nivenNumerical4.1, nivenNumerical5.1, nivenNumerical6.1, nivenNumerical7.1, nivenNumerical8.1, nivenNumerical9.1, nivenNumerical10.1, nivenNumerical11.1, nivenNumerical12.1, nivenNumerical13.1, nivenNumerical14.1, nivenNumerical15.1, nivenNumerical16.1, nivenNumerical17.1, nivenNumerical18.1, nivenNumerical19.1, nivenNumerical20.1, nivenNumerical21.1, nivenNumerical22.1, nivenNumerical23.1, nivenNumerical24.1, nivenNumerical25.1, nivenNumerical26.1, nivenNumerical27.1, nivenNumerical28.1, nivenNumerical29.1, nivenNumerical30.1, nivenNumerical31.1]
  · linarith only [ht.2, nivenNumerical0.2, nivenNumerical1.2, nivenNumerical2.2, nivenNumerical3.2, nivenNumerical4.2, nivenNumerical5.2, nivenNumerical6.2, nivenNumerical7.2, nivenNumerical8.2, nivenNumerical9.2, nivenNumerical10.2, nivenNumerical11.2, nivenNumerical12.2, nivenNumerical13.2, nivenNumerical14.2, nivenNumerical15.2, nivenNumerical16.2, nivenNumerical17.2, nivenNumerical18.2, nivenNumerical19.2, nivenNumerical20.2, nivenNumerical21.2, nivenNumerical22.2, nivenNumerical23.2, nivenNumerical24.2, nivenNumerical25.2, nivenNumerical26.2, nivenNumerical27.2, nivenNumerical28.2, nivenNumerical29.2, nivenNumerical30.2, nivenNumerical31.2]

theorem target_bound : B21NivenConstWidthBound (6453922618 / 1000000000000000000) := by
  refine ⟨1705211137010814797 / 1000000000000000000, 1705211143464737415 / 1000000000000000000, ?_, ?_, ?_⟩
  · convert niven_cert.1 using 1 <;> norm_num [nivenTerm, zeta, zterm]
  · convert niven_cert.2 using 1 <;> norm_num [nivenTerm, zeta, zterm]
  · norm_num

end SharpBounds

#print axioms SharpBounds.target_bound

import TwinJacobsthal.Pass209VTail
import Subcubic.PrimeVariationAbel
import Pass110.LogBounds

namespace TwinJacobsthal.Pass210
open scoped BigOperators
open Oppermann

noncomputable section

private theorem mertens_split {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    mertensProduct b =
      mertensProduct a * ∏ p ∈ primeWindow a b, (1-1/(p:ℝ)) := by
  have hdis : Disjoint (primeWindow 0 a) (primeWindow a b) := by
    apply Finset.disjoint_left.mpr
    intro p hp hq
    exact (not_le_of_gt (mem_primeWindow.mp hp).2.2) (mem_primeWindow.mp hq).2.1
  simp only [Pass199.mertens_eq_donor_density,Oppermann.sieveDensity]
  rw [← Subcubic.VariationAbel.primeWindow_zero_union ha hab,Finset.prod_union hdis]

private theorem factor_nonneg {a b : ℝ} {p : ℕ} (hp : p∈primeWindow a b) :
    0≤1-1/(p:ℝ) := by
  have hp1 : (1:ℝ)≤p := by exact_mod_cast (mem_primeWindow.mp hp).1.one_le
  exact sub_nonneg.mpr ((div_le_one (by linarith only [hp1])).mpr hp1)

private theorem mertens_nonincreasing {a b : ℝ} (ha : 0≤a) (hab : a≤b) :
    mertensProduct b≤mertensProduct a := by
  rw [mertens_split ha hab]
  apply mul_le_of_le_one_right (mertensPartialProduct_pos _).le
  exact Finset.prod_le_one (fun _ hp => factor_nonneg hp) (fun _ _ => sub_le_self _ (by positivity))

private theorem mertens_count_bound {a b c : ℕ} (ha : 0<a) (hab : a≤b)
    (hCount : c≤(primeWindow (a:ℝ) (b:ℝ)).card) :
    mertensProduct (b:ℝ)≤mertensProduct (a:ℝ)*Real.exp (-(c:ℝ)/b) := by
  let P := primeWindow (a:ℝ) (b:ℝ)
  have hb : (0:ℝ)<b := by exact_mod_cast ha.trans_le hab
  have hpoint (p : ℕ) (hp : p∈P) : 1-1/(p:ℝ)≤Real.exp (-(1/(b:ℝ))) := by
    obtain ⟨hp',_,hpb⟩ := mem_primeWindow.mp hp
    have hdiv := one_div_le_one_div_of_le (by exact_mod_cast hp'.pos : (0:ℝ)<p) hpb.le
    linarith only [hdiv,Real.add_one_le_exp (-(1/(b:ℝ)))]
  have hprod : (∏ p ∈ P, (1-1/(p:ℝ)))≤Real.exp (-(c:ℝ)/b) := calc
    _ ≤ ∏ _p ∈ P, Real.exp (-(1/(b:ℝ))) :=
      Finset.prod_le_prod (fun _ hp => factor_nonneg hp) hpoint
    _ = Real.exp (-(P.card:ℝ)/b) := by
      rw [Finset.prod_const,← Real.exp_nat_mul]
      congr 1
      ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have hc : (c:ℝ)≤P.card := by exact_mod_cast hCount
      exact div_le_div_of_nonneg_right (neg_le_neg hc) hb.le
  rw [mertens_split (a:=(a:ℝ)) (b:=(b:ℝ)) (by positivity) (by exact_mod_cast hab)]
  exact mul_le_mul_of_nonneg_left hprod (mertensPartialProduct_pos _).le

/-- The right endpoint of a prime-count cell has a rational Mertens
upper bound, obtained from two nonconstant terms of the exponential. -/
theorem advance_mertens_bound {a b c : ℕ} {d next : ℚ}
    (ha : 0<a) (hab : a≤b) (hCount : c≤(primeWindow (a:ℝ) (b:ℝ)).card)
    (hDensity : mertensProduct (a:ℝ)≤(d:ℝ))
    (hCheck : d≤next*(1+(c:ℚ)/b+((c:ℚ)/b)^2/2)) :
    mertensProduct (b:ℝ)≤(next:ℝ) := by
  let q : ℝ := (c:ℝ)/b
  have hq : 0≤q := by unfold q; positivity
  have hden : 0<1+q+q^2/2 := by positivity
  have h := Real.sum_le_exp_of_nonneg hq 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hT : Real.exp (-q)≤1/(1+q+q^2/2) := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le hden (by nlinarith only [h])
  have hd : (0:ℝ)≤(d:ℝ) := (mertensPartialProduct_pos _).le.trans hDensity
  have hR : (d:ℝ)≤(next:ℝ)*(1+q+q^2/2) := by
    have h := (Rat.cast_le (K:=ℝ)).mpr hCheck
    push_cast at h
    exact h
  have hS := (div_le_iff₀ hden).mpr hR
  calc
    _ ≤ mertensProduct (a:ℝ) * Real.exp (-q) := by
      simpa only [q,neg_div] using mertens_count_bound ha hab hCount
    _ ≤ (d:ℝ) * (1/(1+q+q^2/2)) :=
      mul_le_mul hDensity hT (Real.exp_pos _).le hd
    _ = (d:ℝ)/(1+q+q^2/2) := by ring
    _ ≤ _ := hS

/-- For large cutoffs, bound the log after reducing its argument by a power of two. -/
theorem dyadic_log_upper {b m k : ℕ} {U : ℚ}
    (hb : 0<b) (hm : 0<m) (hScale : b≤2^k*m)
    (hU : (k:ℚ)*(69314718057/10^11)+Subcubic.Pass110.upperLog m≤U) :
    Real.log (b:ℝ)≤(U:ℝ) := by
  have hbR : (0:ℝ)<b := by exact_mod_cast hb
  have hmR : (0:ℝ)<m := by exact_mod_cast hm
  have hS : (b:ℝ)≤(2:ℝ)^k*m := by exact_mod_cast hScale
  have he := Real.log_le_log hbR hS
  rw [Real.log_mul (by positivity) hmR.ne',Real.log_pow] at he
  have h₂ := mul_le_mul_of_nonneg_left Oppermann.Window2.log_two_bounds.2.le (Nat.cast_nonneg (α:=ℝ) k)
  have hmLog := (Subcubic.Pass110.log_bounds m hm).2
  have hHi := (Rat.cast_le (K:=ℝ)).mpr hU
  push_cast at hHi
  linarith only [he,h₂,hmLog,hHi]

/-- Monotonicity gives an upper bound on every real cutoff inside a cell.
Only the log at its right endpoint is needed. -/
theorem upper_on_mertens_cell {a b : ℕ} {z : ℝ} {d U : ℚ}
    (ha : 40000≤a) (hz : (a:ℝ)≤z) (hz' : z≤b)
    (hd : mertensProduct (a:ℝ)≤(d:ℝ)) (hU : Real.log (b:ℝ)≤(U:ℝ))
    (hCell : d*U≤5638745/10000000) :
    sieveV z*(Real.log z)^2≤2518824/1000000 ∧
      sieveVInclusive z*(Real.log z)^2≤2518824/1000000 := by
  have haR : (40000:ℝ)≤a := by exact_mod_cast ha
  have hz3 : 3<z := by linarith only [haR,hz]
  have hLog : Real.log z≤(U:ℝ) :=
    (Real.log_le_log (by linarith only [hz3]) hz').trans hU
  have hd₀ : (0:ℝ)≤d := (mertensPartialProduct_pos _).le.trans hd
  have hM : mertensProduct z*Real.log z≤5638745/10000000 := by
    have hprod := mul_le_mul ((mertens_nonincreasing (by positivity) hz).trans hd) hLog
      (Real.log_nonneg (by linarith only [hz3])) hd₀
    have hc := (Rat.cast_le (K:=ℝ)).mpr hCell
    push_cast at hc
    exact hprod.trans hc
  have hr := (Pass99.normalized_twin_large (N:=⌈z⌉₊)
    (by exact_mod_cast (haR.trans hz).trans (Nat.le_ceil z))).2
  have hv := (sieveV_log_sq_enclosure hz3 (le_refl (0:ℝ))
    (mul_nonneg (mertensPartialProduct_pos _).le (Real.log_nonneg (by linarith only [hz3])))
    hM _ (le_refl ⌈z⌉₊)).2
  have hV : sieveV z*(Real.log z)^2≤2518824/1000000 := by linarith only [hr,hv]
  exact ⟨hV,(mul_le_mul_of_nonneg_right (sieveVInclusive_bounds z).2 (sq_nonneg _)).trans hV⟩

theorem initial_mertens_bound :
    mertensProduct 20000000≤(33397381610285149:ℝ)/10^18 := by
  have h := Subcubic.Pass122.ledger20000000.coarse.dhi
  norm_num [Subcubic.Pass110.val,Subcubic.Pass110.precision] at h
  rw [Pass199.mertens_eq_donor_density]
  norm_num only [Nat.cast_ofNat,show (10:ℝ)^18=1000000000000000000 by norm_num]
  exact h

end
end TwinJacobsthal.Pass210

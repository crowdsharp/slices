import TwinJacobsthal.Overnight60Asymptotic
import TwinJacobsthal.CoveringMaxima85

open Filter Topology Asymptotics
namespace TwinJacobsthal.Overnight60
noncomputable section

/-- The maximum is attained, so the uniform support-family estimate also
controls the actual maximum over all supports of a fixed cardinality. -/
theorem fivePrimeCoverMaximum_isBigO_rlogr :
    (fun r : ℕ => (fivePrimeCoverMaximum r : ℝ)) =O[atTop]
      (fun r : ℕ => ((r : ℝ) * Real.log r)^exponent) := by
  classical
  choose ps hp hl h5 he using fun r => (fivePrimeCoverMaximum_exact r).2
  have hcard (r : ℕ) : (ps r).toFinset.card = r := by
    rw [List.toFinset_card_of_nodup (hp r).1, hl r]
  have h := maxCover_family_isBigO_rlogr ps hp h5 hcard
  simpa only [he] using h

/-- The attained maximum for moduli with n distinct prime factors, for n≥2. -/
def pairedMaximum (n : ℕ) : ℕ :=
  max (fivePrimeCoverMaximum n + 1)
    (max (3 * (fivePrimeCoverMaximum (n - 1) + 1))
      (6 * (fivePrimeCoverMaximum (n - 2) + 1)))

theorem pairedMaximum_exact {n : ℕ} (hn : 2 ≤ n) :
    GeneralPairedExact n (pairedMaximum n) := by
  have h := paired_maximum_formula (n - 2)
  simpa only [pairedMaximum, show n - 2 + 2 = n by omega,
    show n - 2 + 1 = n - 1 by omega] using h

theorem pairedJacobsthal_le_pairedMaximum {m n : ℕ} (hm : m ≠ 0)
    (hn : 2 ≤ n) (hc : m.primeFactors.card = n) :
    pairedJacobsthal m ≤ pairedMaximum n :=
  (pairedMaximum_exact hn).bound_all_positive hm hc

def oddCoverMaximum (r : ℕ) : ℕ :=
  max (fivePrimeCoverMaximum r) (3 * fivePrimeCoverMaximum (r-1) + 2)

theorem oddCoverMaximum_exact {r : ℕ} (hr : 1 ≤ r) :
    CoverExactOdd r (oddCoverMaximum r) := by
  simpa only [oddCoverMaximum, show r-1+1 = r by omega] using
    odd_cover_maximum_formula (r-1)

private theorem nlogn_power_mono {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    ((m : ℝ) * Real.log m)^exponent ≤ ((n : ℝ) * Real.log n)^exponent := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hlog : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg (by exact_mod_cast hm)
  apply Real.rpow_le_rpow (mul_nonneg (Nat.cast_nonneg _) hlog) _ exponent_pos.le
  exact mul_le_mul (by exact_mod_cast hmn)
    (Real.log_le_log hm0 (by exact_mod_cast hmn)) hlog (Nat.cast_nonneg _)

private theorem fivePrimeCoverMaximum_shift_isBigO (k : ℕ) :
    (fun n : ℕ => (fivePrimeCoverMaximum (n-k) : ℝ)) =O[atTop]
      (fun n : ℕ => ((n : ℝ) * Real.log n)^exponent) := by
  have hshift := fivePrimeCoverMaximum_isBigO_rlogr.comp_tendsto (tendsto_sub_atTop_nat k)
  apply hshift.trans
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop (k+1)] with n hn
  have hm : 1 ≤ n-k := by omega
  have hn1 : 1 ≤ n := by omega
  have hm0 : 0 ≤ ((n-k : ℕ) : ℝ) * Real.log (n-k : ℕ) :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hm))
  have hn0 : 0 ≤ (n : ℝ) * Real.log n :=
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (by exact_mod_cast hn1))
  simp only [Function.comp_apply, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hm0 _), abs_of_nonneg (Real.rpow_nonneg hn0 _)]
  exact nlogn_power_mono hm (Nat.sub_le _ _)

private theorem one_isBigO_nlogn_power :
    (fun _ : ℕ => (1 : ℝ)) =O[atTop]
      (fun n : ℕ => ((n : ℝ) * Real.log n)^exponent) := by
  have ht : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  apply IsBigO.of_bound 1
  filter_upwards [ht.eventually_ge_atTop 1, eventually_ge_atTop 1] with n hl hn
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hb : 1 ≤ (n : ℝ) * Real.log n := by nlinarith
  have hp : 1 ≤ ((n : ℝ) * Real.log n)^exponent := Real.one_le_rpow hb exponent_pos.le
  simpa only [Real.norm_eq_abs, abs_one, one_mul,
    abs_of_nonneg (by linarith : 0 ≤ ((n : ℝ) * Real.log n)^exponent)] using hp

theorem oddCoverMaximum_isBigO_rlogr :
    (fun r : ℕ => (oddCoverMaximum r : ℝ)) =O[atTop]
      (fun r : ℕ => ((r : ℝ) * Real.log r)^exponent) := by
  have hb := ((fivePrimeCoverMaximum_shift_isBigO 1).const_mul_left (3 : ℝ)).add
    (one_isBigO_nlogn_power.const_mul_left (2 : ℝ))
  have hs := fivePrimeCoverMaximum_isBigO_rlogr.add hb
  apply IsBigO.trans _ hs
  apply IsBigO.of_bound 1
  apply Filter.Eventually.of_forall
  intro r
  have hnonneg : 0 ≤ (fivePrimeCoverMaximum r : ℝ) +
      (3 * (fivePrimeCoverMaximum (r-1) : ℝ) + 2*1) := by positivity
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg hnonneg]
  simp only [oddCoverMaximum, Nat.cast_max, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, max_le_iff]
  have ha : (0 : ℝ) ≤ fivePrimeCoverMaximum r := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ fivePrimeCoverMaximum (r-1) := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- This is a bound for the attained global paired maximum, with no
support family supplied as a hypothesis. -/
theorem pairedMaximum_isBigO_nlogn :
    (fun n : ℕ => (pairedMaximum n : ℝ)) =O[atTop]
      (fun n : ℕ => ((n : ℝ) * Real.log n)^exponent) := by
  have ha := fivePrimeCoverMaximum_isBigO_rlogr.add one_isBigO_nlogn_power
  have hb := ((fivePrimeCoverMaximum_shift_isBigO 1).add one_isBigO_nlogn_power).const_mul_left (3 : ℝ)
  have hc := ((fivePrimeCoverMaximum_shift_isBigO 2).add one_isBigO_nlogn_power).const_mul_left (6 : ℝ)
  have hs := ha.add (hb.add hc)
  apply IsBigO.trans _ hs
  apply IsBigO.of_bound 1
  apply Filter.Eventually.of_forall
  intro n
  have hnonneg : 0 ≤ (fivePrimeCoverMaximum n : ℝ) + 1 +
      (3 * ((fivePrimeCoverMaximum (n-1) : ℝ)+1) +
        6 * ((fivePrimeCoverMaximum (n-2) : ℝ)+1)) := by positivity
  rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    Real.norm_eq_abs, abs_of_nonneg hnonneg]
  simp only [pairedMaximum, Nat.cast_max, Nat.cast_add, Nat.cast_mul,
    Nat.cast_ofNat, Nat.cast_one, max_le_iff]
  have ha : (0 : ℝ) ≤ fivePrimeCoverMaximum n := Nat.cast_nonneg _
  have hb : (0 : ℝ) ≤ fivePrimeCoverMaximum (n-1) := Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ fivePrimeCoverMaximum (n-2) := Nat.cast_nonneg _
  constructor
  · nlinarith
  · constructor <;> nlinarith

end
end TwinJacobsthal.Overnight60

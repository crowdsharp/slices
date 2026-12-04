import TwinJacobsthal.Overnight60PurePower
import TwinJacobsthal.Overnight60Maxima
import TwinJacobsthal.ShiftHierarchy

open Filter Topology Asymptotics
namespace TwinJacobsthal.Overnight60
noncomputable section

/-- The attained covering maximum has the log-free manuscript exponent. -/
theorem fivePrimeCoverMaximum_isBigO_rpow :
    (fun r : ℕ => (fivePrimeCoverMaximum r : ℝ)) =O[atTop]
      (fun r : ℕ => (r : ℝ)^exponent) := by
  classical
  choose ps hp hl h5 he using fun r => (fivePrimeCoverMaximum_exact r).2
  have hcard (r : ℕ) : (ps r).toFinset.card = r := by
    rw [List.toFinset_card_of_nodup (hp r).1, hl r]
  have h := maxCover_family_isBigO_rpow ps hp h5 hcard
  simpa only [he] using h

private theorem fivePrimeCoverMaximum_shift_isBigO_rpow (k : ℕ) :
    (fun n : ℕ => (fivePrimeCoverMaximum (n-k) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^exponent) := by
  have hshift := fivePrimeCoverMaximum_isBigO_rpow.comp_tendsto (tendsto_sub_atTop_nat k)
  apply hshift.trans
  apply IsBigO.of_bound 1
  apply Filter.Eventually.of_forall
  intro n
  simp only [Function.comp_apply, one_mul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (n-k)) _),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.sub_le n k)
    exponent_pos.le

private theorem one_isBigO_nat_rpow :
    (fun _ : ℕ => (1 : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^exponent) := by
  apply IsBigO.of_bound 1
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : 1 ≤ (n : ℝ)^exponent :=
    Real.one_le_rpow (by exact_mod_cast hn) exponent_pos.le
  simpa only [Real.norm_eq_abs, abs_one, one_mul,
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)] using hp

theorem oddCoverMaximum_isBigO_rpow :
    (fun r : ℕ => (oddCoverMaximum r : ℝ)) =O[atTop]
      (fun r : ℕ => (r : ℝ)^exponent) := by
  have hb := ((fivePrimeCoverMaximum_shift_isBigO_rpow 1).const_mul_left (3 : ℝ)).add
    (one_isBigO_nat_rpow.const_mul_left (2 : ℝ))
  have hs := fivePrimeCoverMaximum_isBigO_rpow.add hb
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

/-- The paired maximum is the actual attained maximum for n≥2, and its
asymptotic bound contains no logarithmic factor. -/
theorem pairedMaximum_isBigO_rpow :
    (fun n : ℕ => (pairedMaximum n : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^exponent) := by
  have ha := fivePrimeCoverMaximum_isBigO_rpow.add one_isBigO_nat_rpow
  have hb := ((fivePrimeCoverMaximum_shift_isBigO_rpow 1).add one_isBigO_nat_rpow).const_mul_left (3 : ℝ)
  have hc := ((fivePrimeCoverMaximum_shift_isBigO_rpow 2).add one_isBigO_nat_rpow).const_mul_left (6 : ℝ)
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

/-- The genuine paired and twin functions on the n-th primorial satisfy
the same log-free bound as the attained paired maximum. -/
theorem primorial_isBigO_rpow :
    (fun n : ℕ => (pairedJacobsthal (indexedPrimorial n) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^exponent) ∧
    (fun n : ℕ => (twinJacobsthal (indexedPrimorial n) : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ)^exponent) := by
  have hp : (fun n : ℕ => (pairedJacobsthal (indexedPrimorial n) : ℝ)) =O[atTop]
      (fun n : ℕ => (pairedMaximum n : ℝ)) := by
    apply IsBigO.of_bound 1
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast pairedJacobsthal_le_pairedMaximum
      (indexedPrimorial_squarefree n).ne_zero hn (indexedPrimorial_omega n)
  have ht : (fun n : ℕ => (twinJacobsthal (indexedPrimorial n) : ℝ)) =O[atTop]
      (fun n : ℕ => (pairedJacobsthal (indexedPrimorial n) : ℝ)) := by
    apply IsBigO.of_bound 1
    apply Filter.Eventually.of_forall
    intro n
    rw [one_mul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
      Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
    exact_mod_cast twinJacobsthal_le_pairedJacobsthal (indexedPrimorial_squarefree n)
  exact ⟨hp.trans pairedMaximum_isBigO_rpow, ht.trans (hp.trans pairedMaximum_isBigO_rpow)⟩

end
end TwinJacobsthal.Overnight60

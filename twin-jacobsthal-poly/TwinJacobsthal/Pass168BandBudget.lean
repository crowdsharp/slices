import TwinJacobsthal.Pass168DiscrepancyCaps
import TwinJacobsthal.Pass168Step

namespace TwinJacobsthal.Pass168
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 5000000

private theorem weighted_cap {M : ℝ} (hM : 0 ≤ M)
    (mass err : ℕ → ℝ) (cost : ℕ → ℕ) (budget : ℕ)
    (hm : ∀ u, 0 ≤ mass u)
    (hMass : ∀ u, 0 < u → u < 16384 → mass u ≤ M/((u:ℝ)*(u+1)))
    (hErr : ∀ u, 0 < u → u < 16384 →
      err u ≤ (cost u:ℝ)*(u:ℝ)*(u+1)/10^12)
    (hBudget : (∑ b ∈ Finset.range 256, blockSum cost b) ≤ budget) :
    (∑ b ∈ Finset.range 256, ∑ j ∈ Finset.range 64,
      let u := 64*b+1+j
      if u < 16384 then err u*mass u else 0) ≤ (budget:ℝ)*M/10^12 := by
  have hterm (u : ℕ) (hu : 0 < u) :
      (if u < 16384 then err u*mass u else 0) ≤ (cost u:ℝ)*(M/10^12) := by
    split_ifs with h
    · have hp : 0 < (u:ℝ)*(u+1) := mul_pos (by exact_mod_cast hu) (by positivity)
      have hn : 0 ≤ (cost u:ℝ)*(u:ℝ)*(u+1)/10^12 := by positivity
      calc
        _ ≤ ((cost u:ℝ)*(u:ℝ)*(u+1)/10^12)*mass u :=
          mul_le_mul_of_nonneg_right (hErr u hu h) (hm u)
        _ ≤ ((cost u:ℝ)*(u:ℝ)*(u+1)/10^12)*(M/((u:ℝ)*(u+1))) :=
          mul_le_mul_of_nonneg_left (hMass u hu h) hn
        _ = _ := by field_simp [hp.ne']; ring
    · positivity
  have hs := Finset.sum_le_sum (s:=Finset.range 256) (fun b _ =>
    Finset.sum_le_sum (s:=Finset.range 64) (fun j _ => hterm (64*b+1+j) (by omega)))
  simp only [← Finset.sum_mul,← Nat.cast_sum] at hs
  change _ ≤ ((∑ b ∈ Finset.range 256, blockSum cost b : ℕ):ℝ)*(M/10^12) at hs
  have hbudget : ((∑ b ∈ Finset.range 256, blockSum cost b : ℕ):ℝ) ≤ (budget:ℝ) := by
    exact_mod_cast hBudget
  exact hs.trans ((mul_le_mul_of_nonneg_right hbudget (by positivity)).trans_eq (by ring))

/-- Apply the finite Möbius certificate to real prime-band masses. The
required analytic input is a prime-mass bound on the bands; the two large
numerical coefficients come from the checked arithmetic sums. -/
theorem signed_band_discrepancy_bounds {M : ℝ} (hM : 0 ≤ M) (mass : ℕ → ℝ)
    (hm : ∀ u, 0 ≤ mass u)
    (hMass : ∀ u, 0 < u → u < 16384 → mass u ≤ M/((u:ℝ)*(u+1))) :
    let discrepancy := (∑ b ∈ Finset.range 256, ∑ j ∈ Finset.range 64,
      let u := 64*b+1+j
      if u < 16384 then ((mobiusStep u:ℝ)-1)*mass u else 0);
    -(6124421801:ℝ)*M/10^12 ≤ discrepancy ∧ discrepancy ≤ 6211291867*M/10^12 := by
  have hp := weighted_cap hM mass (fun u => (mobiusStep u:ℝ)-1) posTermScaled 6211291867 hm hMass
    (fun u hu hv => by
      change (mobiusStep u:ℝ)-1 ≤ _
      have h := (Rat.cast_le (K:=ℝ)).mpr (positive_step_discrepancy_le hu hv)
      push_cast at h
      exact h)
    (by simpa only [Nat.zero_add] using checked_total_discrepancy.posBound)
  have hn := weighted_cap hM mass (fun u => 1-(mobiusStep u:ℝ)) negTermScaled 6124421801 hm hMass
    (fun u hu hv => by
      change 1-(mobiusStep u:ℝ) ≤ _
      have h := (Rat.cast_le (K:=ℝ)).mpr (negative_step_discrepancy_le hu hv)
      push_cast at h
      exact h)
    (by simpa only [Nat.zero_add] using checked_total_discrepancy.negBound)
  dsimp only
  refine ⟨?_, hp⟩
  have he (u : ℕ) : (if u<16384 then (1-(mobiusStep u:ℝ))*mass u else 0) =
      -(if u<16384 then ((mobiusStep u:ℝ)-1)*mass u else 0) := by
    split_ifs <;> ring
  simp_rw [he, Finset.sum_neg_distrib] at hn
  linarith only [hn]

end
end TwinJacobsthal.Pass168

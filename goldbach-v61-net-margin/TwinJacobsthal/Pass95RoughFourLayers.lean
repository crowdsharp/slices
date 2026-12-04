import TwinJacobsthal.Pass95FourLayers

open scoped BigOperators
open Goldbach Goldbach.ArithmeticSupports
namespace TwinJacobsthal.Pass95
noncomputable section

/-- A uniform numerical overlap error for the actual support of all eligible
primes below q. The signed cofactor sum includes depths zero through four. -/
theorem rough_four_layer_error {q : ℕ} {W : ℝ} (hq : 180000 ≤ q)
    (hW : (q:ℝ) ≤ W) (hcut : W ≤ (q:ℝ)^5) :
    let B := roughPrimes (⌊W⌋₊+1) \ roughPrimes q
    |LogDP.normalizedJ (roughPrimes q) W - LogDP.sieveDensity (roughPrimes q) *
      ∑ D ∈ B.powerset.filter (fun D => D.card < 5),
        (-1 : ℝ)^D.card * (∏ p ∈ D, LogDP.jWeight p) * J0Inclusive (W/(primeProduct D : ℝ))|
      ≤ 1/44998 := by
  let T := roughPrimes (⌊W⌋₊+1)
  have hnon : 0 ≤ W := (Nat.cast_nonneg _).trans hW
  have hsub : roughPrimes q ⊆ T := by
    intro p hp
    have hm := mem_roughPrimes.mp hp
    apply mem_roughPrimes.mpr
    have hf : q ≤ ⌊W⌋₊ := (Nat.le_floor_iff hnon).mpr hW
    exact ⟨by omega, hm.2⟩
  have hB : ∀ p ∈ T \ roughPrimes q, q ≤ p := by
    intro p hp
    obtain ⟨ht,hn⟩ := Finset.mem_sdiff.mp hp
    have hv := (mem_roughPrimes.mp ht).2
    by_contra! h
    exact hn (mem_roughPrimes.mpr ⟨h,hv⟩)
  have he := normalizedJ_four_layer_error (T:=T) (B:=T \ roughPrimes q)
    (fun p hp => ⟨(mem_roughPrimes.mp hp).2.2,(mem_roughPrimes.mp hp).2.1⟩)
    Finset.sdiff_subset (by omega : 8 ≤ q) hB hnon hcut
    (fun p hp h5 hpW => mem_roughPrimes.mpr ⟨Nat.lt_succ_of_le ((Nat.le_floor_iff hnon).mpr hpW),h5,hp⟩)
  have hdiff : T \ (T \ roughPrimes q) = roughPrimes q := by
    ext p
    simp only [Finset.mem_sdiff]
    constructor
    · tauto
    · intro hp
      exact ⟨hsub hp, fun h => h.2 hp⟩
  rw [hdiff] at he
  apply he.trans
  have hq' : (180000:ℝ) ≤ q := by exact_mod_cast hq
  apply (div_le_iff₀ (by linarith : 0 < (q:ℝ)-7)).mpr
  linarith

end
end TwinJacobsthal.Pass95

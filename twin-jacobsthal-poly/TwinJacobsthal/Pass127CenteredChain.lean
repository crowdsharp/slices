import TwinJacobsthal.Pass124Candidates
import TwinJacobsthal.Pass127DensityRows

/-! Exact finite Buchstab deviations about the arithmetic sieve density.
The identities expose the opposite-sign errors that occur in densityLoss. -/
namespace TwinJacobsthal.Pass127
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 2500000

private theorem sum_map_sub {α : Type*} (ts : List α) (f g : α → ℚ) :
    (ts.map (fun t => f t - g t)).sum = (ts.map f).sum - (ts.map g).sum := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring

private theorem sum_map_div {α : Type*} (ts : List α) (f : α → ℚ) (d : ℚ) :
    (ts.map (fun t => f t / d)).sum = (ts.map f).sum / d := by
  induction ts with
  | nil => simp
  | cons t ts ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem strict_density_cast (z : ℝ) :
    ((sieveDensity (strictSievePrimes z) (fun p => 2 / (p : ℚ))) : ℝ) = sieveV z := by
  rw [sieveV_eq_prime_product]
  simp [sieveDensity]

theorem density_buchstab_chain (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (g : ℕ → ℚ) :
    sieveDensity (buchstabChainSupport Q ps) g = sieveDensity Q g -
      ((buchstabStages Q ps).map (fun t => g t.1 * sieveDensity t.2 g)).sum := by
  induction ps generalizing Q with
  | nil => simp [buchstabChainSupport, buchstabStages]
  | cons p ps ih =>
    rw [buchstabChainSupport, ih _ hf.2]
    simp only [buchstabStages, List.map_cons, List.sum_cons, sieveDensity,
      Finset.prod_insert hf.1]
    ring

theorem lower_chain_deviation (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (b : ℕ → Finset ℕ → ℚ) (g : ℕ → ℚ) :
    sieveDensity (buchstabChainSupport Q ps) g -
      sieveMain (buchstabChainSupport Q ps) (buchstabChain ps a b) g =
      (sieveDensity Q g - sieveMain Q a g) +
        ((buchstabStages Q ps).map (fun t => g t.1 *
          (sieveMain t.2 (b t.1) g - sieveDensity t.2 g))).sum := by
  rw [density_buchstab_chain Q ps hf, sieveMain_buchstabChain Q ps hf]
  simp_rw [mul_sub]
  rw [sum_map_sub]
  ring

theorem upper_chain_deviation (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (b : ℕ → Finset ℕ → ℚ) (g : ℕ → ℚ) :
    sieveMain (buchstabChainSupport Q ps) (buchstabChain ps a b) g -
      sieveDensity (buchstabChainSupport Q ps) g =
      (sieveMain Q a g - sieveDensity Q g) +
        ((buchstabStages Q ps).map (fun t => g t.1 *
          (sieveDensity t.2 g - sieveMain t.2 (b t.1) g))).sum := by
  rw [density_buchstab_chain Q ps hf, sieveMain_buchstabChain Q ps hf]
  simp_rw [mul_sub]
  rw [sum_map_sub]
  ring

/-- Positive local densities turn the exact finite identity into the normalized
opposite-sign formula, including the anchor's density ratio. -/
theorem lower_chain_normalized (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (b : ℕ → Finset ℕ → ℚ) (g : ℕ → ℚ)
    (hQ : 0 < sieveDensity Q g)
    (hstage : ∀ t ∈ buchstabStages Q ps, 0 < sieveDensity t.2 g)
    (hZ : 0 < sieveDensity (buchstabChainSupport Q ps) g) :
    1 - sieveMain (buchstabChainSupport Q ps) (buchstabChain ps a b) g /
      sieveDensity (buchstabChainSupport Q ps) g =
    (sieveDensity Q g / sieveDensity (buchstabChainSupport Q ps) g) *
      (1 - sieveMain Q a g / sieveDensity Q g) +
    ((buchstabStages Q ps).map (fun t => (g t.1 * sieveDensity t.2 g /
      sieveDensity (buchstabChainSupport Q ps) g) *
        (sieveMain t.2 (b t.1) g / sieveDensity t.2 g - 1))).sum := by
  have he : ((buchstabStages Q ps).map (fun t => (g t.1 * sieveDensity t.2 g /
      sieveDensity (buchstabChainSupport Q ps) g) *
        (sieveMain t.2 (b t.1) g / sieveDensity t.2 g - 1))).sum =
      ((buchstabStages Q ps).map (fun t => g t.1 *
        (sieveMain t.2 (b t.1) g - sieveDensity t.2 g))).sum /
          sieveDensity (buchstabChainSupport Q ps) g := by
    rw [← sum_map_div]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    field_simp [(hstage t ht).ne', hZ.ne']
    <;> ring
  rw [he]
  calc
    _ = (sieveDensity (buchstabChainSupport Q ps) g -
        sieveMain (buchstabChainSupport Q ps) (buchstabChain ps a b) g) /
        sieveDensity (buchstabChainSupport Q ps) g := by field_simp [hZ.ne']
    _ = _ := by
      rw [lower_chain_deviation Q ps hf a b g]
      field_simp [hQ.ne', hZ.ne']
      <;> ring

theorem upper_chain_normalized (Q : Finset ℕ) (ps : List ℕ)
    (hf : BuchstabFresh Q ps) (a : Finset ℕ → ℚ) (b : ℕ → Finset ℕ → ℚ) (g : ℕ → ℚ)
    (hQ : 0 < sieveDensity Q g)
    (hstage : ∀ t ∈ buchstabStages Q ps, 0 < sieveDensity t.2 g)
    (hZ : 0 < sieveDensity (buchstabChainSupport Q ps) g) :
    sieveMain (buchstabChainSupport Q ps) (buchstabChain ps a b) g /
      sieveDensity (buchstabChainSupport Q ps) g - 1 =
    (sieveDensity Q g / sieveDensity (buchstabChainSupport Q ps) g) *
      (sieveMain Q a g / sieveDensity Q g - 1) +
    ((buchstabStages Q ps).map (fun t => (g t.1 * sieveDensity t.2 g /
      sieveDensity (buchstabChainSupport Q ps) g) *
        (1 - sieveMain t.2 (b t.1) g / sieveDensity t.2 g))).sum := by
  have he : ((buchstabStages Q ps).map (fun t => (g t.1 * sieveDensity t.2 g /
      sieveDensity (buchstabChainSupport Q ps) g) *
        (1 - sieveMain t.2 (b t.1) g / sieveDensity t.2 g))).sum =
      ((buchstabStages Q ps).map (fun t => g t.1 *
        (sieveDensity t.2 g - sieveMain t.2 (b t.1) g))).sum /
          sieveDensity (buchstabChainSupport Q ps) g := by
    rw [← sum_map_div]
    apply congrArg List.sum
    apply List.map_congr_left
    intro t ht
    field_simp [(hstage t ht).ne', hZ.ne']
    <;> ring
  rw [he]
  calc
    _ = (sieveMain (buchstabChainSupport Q ps) (buchstabChain ps a b) g -
        sieveDensity (buchstabChainSupport Q ps) g) /
        sieveDensity (buchstabChainSupport Q ps) g := by field_simp [hZ.ne']
    _ = _ := by
      rw [upper_chain_deviation Q ps hf a b g]
      field_simp [hQ.ne', hZ.ne']
      <;> ring

end
end TwinJacobsthal.Pass127

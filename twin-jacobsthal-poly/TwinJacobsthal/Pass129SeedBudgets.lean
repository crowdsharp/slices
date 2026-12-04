import TwinJacobsthal.Pass129SeedActual
import TwinJacobsthal.Pass111Ratio

/-! Full-norm bounds for the actual initializer. No monotonicity of the Q6/G2
ratio is assumed: interval enclosures use opposite endpoints for numerator and denominator. -/
namespace TwinJacobsthal.Pass129
open scoped BigOperators
open Pass124
noncomputable section
set_option maxHeartbeats 2500000

theorem seed_interval_enclosure (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {a level b : ℝ} (ha : 1 < a)
    (hal : a ≤ level) (hlb : level ≤ b) :
    (seed ps hn h5 level).upper.main ≤ 1 / selbergG2 ps.toFinset (Real.sqrt a) ∧
    (seed ps hn h5 level).upper.budget ≤
      (selbergQ6 ps.toFinset (Real.sqrt b) / selbergG2 ps.toFinset (Real.sqrt a))^2 := by
  have hQ : ∀ p ∈ ps.toFinset, 5 ≤ p := by simpa using h5
  have hxa : 1 < Real.sqrt a := (Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)).mpr (by nlinarith)
  have hxl := hxa.trans_le (Real.sqrt_le_sqrt hal)
  have hxb := hxl.trans_le (Real.sqrt_le_sqrt hlb)
  simp only [seed_upper_formula,seed_upper_full_budget,if_pos hxl]
  refine ⟨reciprocal_G2_antitone hQ hxa (Real.sqrt_le_sqrt hal),?_⟩
  have hq := Pass125.selbergQ6_nonneg hQ (Real.sqrt level)
  have hqb := Pass125.selbergQ6_nonneg hQ (Real.sqrt b)
  have hg := selbergG2_pos hQ hxl
  have hga := selbergG2_pos hQ hxa
  have hratio := div_le_div₀ hqb (Q6_mono hQ (Real.sqrt_le_sqrt hlb)) hga
    (G2_mono hQ (Real.sqrt_le_sqrt hal))
  exact (sq_le_sq₀ (div_nonneg hq hg.le) (div_nonneg hqb hga.le)).mpr hratio

theorem seed_budget_density (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (level : ℝ) :
    ((seed ps hn h5 level).upper.budget : ℝ) * Goldbach.LogDP.sieveDensity ps.toFinset ≤ max 1 level := by
  have hQ : ∀ p ∈ ps.toFinset, 5 ≤ p := by simpa using h5
  rw [seed_upper_full_budget]
  by_cases hx : 1 < Real.sqrt level
  · rw [if_pos hx]
    push_cast
    have h := Pass111.selberg_ratio_squared_density hQ hx
    have hlevel : 0 ≤ level := (Real.sqrt_pos.mp (by linarith : 0 < Real.sqrt level)).le
    rw [Real.sq_sqrt hlevel] at h
    exact h.trans (le_max_right _ _)
  · rw [if_neg hx,Rat.cast_one,one_mul]
    apply le_trans _ (le_max_left _ _)
    unfold Goldbach.LogDP.sieveDensity
    exact Finset.prod_le_one (fun p hp =>
      (Goldbach.LogDP.density_factor_pos (by have := hQ p hp; omega)).le)
      (fun p hp => sub_le_self _ (by positivity))

theorem strictSeed_full_budget_density (z level : ℝ) :
    ((strictSeed z level).upper.budget : ℝ) * sieveV z ≤ max 1 level := by
  have h := seed_budget_density ((strictSievePrimes z).sort (· ≤ ·)) (Finset.sort_nodup _ _)
    (fun p hp => (mem_strictSievePrimes z p |>.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).2.1) level
  have hv : Goldbach.LogDP.sieveDensity (strictSievePrimes z) = sieveV z := by
    rw [sieveV_eq_prime_product]
    rfl
  simpa only [strictSeed,reindex,Finset.sort_toFinset,hv] using h

theorem strictSeed_full_budget_le (z level : ℝ) :
    ((strictSeed z level).upper.budget : ℝ) ≤ max 1 level / sieveV z := by
  exact (le_div_iff₀ (sieveV_pos z)).mpr (strictSeed_full_budget_density z level)

end
end TwinJacobsthal.Pass129

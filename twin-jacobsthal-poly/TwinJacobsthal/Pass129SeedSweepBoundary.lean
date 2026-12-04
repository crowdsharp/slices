import TwinJacobsthal.Pass129SeedTail

/-! The proved arithmetic seed ceiling is inherited by every selected sweep.
This does not claim monotonicity of later sweeps as the level changes. -/
namespace TwinJacobsthal.Pass129
open Pass124 Pass128
noncomputable section
set_option maxHeartbeats 2500000

theorem seed_main_same_support (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {z : ℝ} (hs : ps.toFinset = strictSievePrimes z) (level : ℝ) :
    (seed ps hn h5 level).upper.main = (strictSeed z level).upper.main := by
  rw [seed_upper_formula]
  unfold strictSeed
  simp only [reindex,seed_upper_formula,Finset.sort_toFinset,hs]

theorem iterate_top_main (cap : BudgetCap) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {z : ℝ} (hs : ps.toFinset = strictSievePrimes z)
    (hq : Real.exp 6000 ≤ z) {level : ℝ} (hlevel : z^(63/2 : ℝ) ≤ level) :
    ((iterate cap n ps hn h5 level).upper.main : ℝ) / sieveV z ≤ 1 + 11/(10^10) := by
  have hm := iterate_upper_main_antitone cap ps hn h5 level (Nat.zero_le n)
  change (iterate cap n ps hn h5 level).upper.main ≤ (seed ps hn h5 level).upper.main at hm
  rw [seed_main_same_support ps hn h5 hs level] at hm
  have hr : ((iterate cap n ps hn h5 level).upper.main : ℝ) ≤ (strictSeed z level).upper.main := by
    exact_mod_cast hm
  exact (div_le_div_of_nonneg_right hr (sieveV_pos z).le).trans (strictSeed_real_top_main hq hlevel)

theorem iterate_top_weights (cap : BudgetCap) (n : ℕ) (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {z : ℝ} (hs : ps.toFinset = strictSievePrimes z)
    (hq : Real.exp 6000 ≤ z) {level : ℝ} (hlevel : z^(63/2 : ℝ) ≤ level) :
    (sieveMain (strictSievePrimes z) (iterate cap n ps hn h5 level).upper.weights
      (fun p => 2 / (p : ℚ)) : ℝ) / sieveV z ≤ 1 + 11/(10^10) := by
  have hm := (iterate cap n ps hn h5 level).upper.main_bound
  simp only [if_pos rfl, hs] at hm
  have hr : (sieveMain (strictSievePrimes z) (iterate cap n ps hn h5 level).upper.weights
      (fun p => 2 / (p : ℚ)) : ℝ) ≤ (iterate cap n ps hn h5 level).upper.main := by exact_mod_cast hm
  exact (div_le_div_of_nonneg_right hr (sieveV_pos z).le).trans
    (iterate_top_main cap n ps hn h5 hs hq hlevel)

end
end TwinJacobsthal.Pass129

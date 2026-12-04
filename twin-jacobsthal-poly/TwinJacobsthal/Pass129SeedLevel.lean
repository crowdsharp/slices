import TwinJacobsthal.Pass129SelbergLevel
import TwinJacobsthal.Pass128BranchCells

/-! Level monotonicity of the actual total Selberg initializer, including its
trivial fallback. This is not a monotonicity assertion for later selected sweeps. -/
namespace TwinJacobsthal.Pass129
open Pass124 Pass128
noncomputable section
set_option maxHeartbeats 2500000

theorem seed_upper_formula (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (level : ℝ) :
    (seed ps hn h5 level).upper.main =
      if 1 < Real.sqrt level then 1 / selbergG2 ps.toFinset (Real.sqrt level) else 1 := by
  cases ps with
  | nil =>
    by_cases hx : 1 < Real.sqrt level
    · simp only [seed.eq_1,emptyCandidate,List.toFinset_nil,if_pos hx,(sums_empty_support hx).1,div_one]
    · simp [seed.eq_1,emptyCandidate,hx]
  | cons p ps =>
    by_cases hx : 1 < Real.sqrt level
    · simp [seed.eq_2,if_pos hx,dif_pos hx,selbergCandidate]
    · simpa only [seed.eq_2,if_neg hx,dif_neg hx] using (trivialUpper_fields (p::ps) hn).1

theorem seed_upper_main_pos (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (level : ℝ) : 0 < (seed ps hn h5 level).upper.main := by
  rw [seed_upper_formula]
  split_ifs with hx
  · exact one_div_pos.mpr (selbergG2_pos (by simpa using h5) hx)
  · norm_num

theorem seed_upper_main_le_one (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (level : ℝ) : (seed ps hn h5 level).upper.main ≤ 1 := by
  rw [seed_upper_formula]
  split_ifs with hx
  · exact (div_le_one (selbergG2_pos (by simpa using h5) hx)).mpr
      (selbergG2_one_le (by simpa using h5) hx)
  · exact le_rfl

theorem seed_upper_level_antitone (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) : Antitone (fun level => (seed ps hn h5 level).upper.main) := by
  intro x y hxy
  dsimp only
  rw [seed_upper_formula,seed_upper_formula]
  have hs := Real.sqrt_le_sqrt hxy
  by_cases hx : 1 < Real.sqrt x
  · have hy := hx.trans_le hs
    simp only [if_pos hx,if_pos hy]
    exact reciprocal_G2_antitone (by simpa using h5) hx hs
  · rw [if_neg hx]
    by_cases hy : 1 < Real.sqrt y
    · rw [if_pos hy]
      exact (div_le_one (selbergG2_pos (by simpa using h5) hy)).mpr
        (selbergG2_one_le (by simpa using h5) hy)
    · simp [hy]

theorem seed_lower_level_constant (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (x y : ℝ) :
    (seed ps hn h5 x).lower.main = (seed ps hn h5 y).lower.main := by
  cases ps <;> rfl

theorem seed_lower_level_monotone (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) : Monotone (fun level => (seed ps hn h5 level).lower.main) := by
  intro x y hxy
  exact (seed_lower_level_constant ps hn h5 x y).le

theorem seed_upper_small_fields (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) {level : ℝ} (hlevel : level ≤ 25) :
    (seed ps hn h5 level).upper.main = 1 ∧ (seed ps hn h5 level).upper.budget = 1 := by
  cases ps with
  | nil => exact ⟨rfl,rfl⟩
  | cons p ps =>
    by_cases hx : 1 < Real.sqrt level
    · have hx5 : Real.sqrt level ≤ 5 := by
        calc
          _ ≤ Real.sqrt 25 := Real.sqrt_le_sqrt hlevel
          _ = 5 := by rw [show (25:ℝ) = (5:ℝ)^2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hs := sums_before_first (by norm_num : 1 ≤ (5:ℕ))
        (show ∀ q ∈ (p::ps).toFinset, 5 ≤ q by simpa using h5) hx hx5
      simp only [seed.eq_2,if_pos hx,dif_pos hx,selbergCandidate,hs.1,hs.2,div_one,one_pow,and_self]
    · simpa only [seed.eq_2,if_neg hx,dif_neg hx] using trivialUpper_fields (p::ps) hn

theorem seed_upper_full_budget (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (level : ℝ) :
    (seed ps hn h5 level).upper.budget =
      if 1 < Real.sqrt level then
        (selbergQ6 ps.toFinset (Real.sqrt level) / selbergG2 ps.toFinset (Real.sqrt level))^2 else 1 := by
  cases ps with
  | nil =>
    by_cases hx : 1 < Real.sqrt level
    · simp only [seed.eq_1,emptyCandidate,List.toFinset_nil,if_pos hx,
        (sums_empty_support hx).1,(sums_empty_support hx).2,div_one,one_pow]
    · simp [seed.eq_1,emptyCandidate,hx]
  | cons p ps =>
    by_cases hx : 1 < Real.sqrt level
    · simp [seed.eq_2,if_pos hx,dif_pos hx,selbergCandidate]
    · simpa only [seed.eq_2,if_neg hx,dif_neg hx] using (trivialUpper_fields (p::ps) hn).2

end
end TwinJacobsthal.Pass129

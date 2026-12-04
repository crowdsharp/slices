import TwinJacobsthal.Pass127MeshDensity

namespace TwinJacobsthal.Pass127
open Pass126
noncomputable section
set_option maxHeartbeats 2500000

def branchExponent (z : ℝ) (i p : ℕ) : ℝ :=
  ((i : ℝ) / 1024) * (Real.log z / Real.log (p : ℝ)) - 1

/-- The branch uses the actual divided level D/p, not the parent level D. -/
theorem divided_level_eq_branch {z : ℝ} (hz : 0 < z) (i : ℕ) {p : ℕ}
    (hp : 1 < p) :
    z ^ ((i : ℝ) / 1024) / (p : ℝ) = (p : ℝ) ^ branchExponent z i p := by
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hl := Real.log_pos hp1
  have he : Real.log (p : ℝ) * branchExponent z i p =
      Real.log z * ((i : ℝ) / 1024) - Real.log (p : ℝ) := by
    unfold branchExponent
    field_simp [hl.ne']
    <;> ring
  rw [Real.rpow_def_of_pos hz, Real.rpow_def_of_pos hp0, he, Real.exp_sub, Real.exp_log hp0]

/-- Exact half-open bins yield a strict left and weak right child exponent. -/
theorem branch_exponent_in_bin {z : ℝ} (hz : 1 < z) {i k p : ℕ}
    (hi : 0 < i) (hk : 0 < k)
    (hp : p ∈ primeBin (meshCut z i (k + 1)) (meshCut z i k)) :
    (k : ℝ) / 1024 - 1 < branchExponent z i p ∧
      branchExponent z i p ≤ (k + 1 : ℕ) / 1024 - 1 := by
  have hm := mem_primeBin.mp hp
  have hp1 : (1 : ℝ) < p := by exact_mod_cast hm.1.one_lt
  have hp0 : (0 : ℝ) < p := by linarith
  have lp := Real.log_pos hp1
  have hlow := (log_scale_above_mesh hz hi (show 0 < k + 1 by omega) hm.2.1).2
  have hu := Real.log_lt_log hp0 hm.2.2
  rw [meshCut, Real.log_rpow (by linarith : (0 : ℝ) < z), div_mul_eq_mul_div] at hu
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hu' := (lt_div_iff₀ hk0).mp hu
  have he : branchExponent z i p + 1 =
      ((i : ℝ) * Real.log z / Real.log (p : ℝ)) / 1024 := by
    unfold branchExponent
    ring
  have hlo : (k : ℝ) < (i : ℝ) * Real.log z / Real.log (p : ℝ) := by
    apply (lt_div_iff₀ lp).mpr
    nlinarith only [hu']
  have hhi : (i : ℝ) * Real.log z / Real.log (p : ℝ) ≤ (k + 1 : ℕ) :=
    (div_le_iff₀ lp).mpr hlow
  constructor <;> linarith only [he, hlo, hhi]

/-- A child prime in the full stored mesh retains at least 1/16 of log(z). -/
theorem child_log_lower {z : ℝ} (hz : 1 < z) {i k p : ℕ}
    (hi : 2048 ≤ i) (hk : 0 < k) (hku : k + 1 ≤ 32768)
    (hp : p ∈ primeBin (meshCut z i (k + 1)) (meshCut z i k)) :
    Real.log z / 16 ≤ Real.log (p : ℝ) := by
  have hm := mem_primeBin.mp hp
  have hl := log_scale_above_mesh hz (show 0 < i by omega) (show 0 < k + 1 by omega) hm.2.1
  have hir : (2048 : ℝ) ≤ i := by exact_mod_cast hi
  have hkr : (k + 1 : ℕ) ≤ (32768 : ℝ) := by exact_mod_cast hku
  have hx := mul_le_mul_of_nonneg_right hir (Real.log_pos hz).le
  have hy := mul_le_mul_of_nonneg_right hkr hl.1.le
  linarith only [hl.2, hx, hy]

theorem child_height_from_parent {z L : ℝ} (hz : 1 < z) (hlog : 16 * L ≤ Real.log z)
    {i k p : ℕ} (hi : 2048 ≤ i) (hk : 0 < k) (hku : k + 1 ≤ 32768)
    (hp : p ∈ primeBin (meshCut z i (k + 1)) (meshCut z i k)) :
    L ≤ Real.log (p : ℝ) := by
  have h := child_log_lower hz hi hk hku hp
  linarith only [h, hlog]

/-- Finite recursive height bookkeeping; each edge must satisfy its own loss bound. -/
theorem recursive_log_budget (height : ℕ → ℝ) (n : ℕ)
    (h : ∀ k < n, height k ≤ 16 * height (k + 1)) :
    height 0 ≤ (16 : ℝ)^n * height n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn := h n (by omega)
    have prev := ih (fun k hk => h k (by omega))
    have hn' := mul_le_mul_of_nonneg_left hn (by positivity : (0 : ℝ) ≤ 16^n)
    rw [pow_succ]
    nlinarith only [prev, hn']

end
end TwinJacobsthal.Pass127

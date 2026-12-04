import TwinJacobsthal.Pass132StoredTop

namespace TwinJacobsthal.Pass132
open Pass124 Pass126 Pass128 Pass129 Pass102.DPMesh
noncomputable section
set_option maxHeartbeats 3000000

theorem mesh_anchor_level {z : ℝ} (hz : 0 ≤ z) (i : ℕ) {j : ℕ} (hj : j ≠ 0) :
    (meshCut z i j)^((j:ℝ)/1024) = z^((i:ℝ)/1024) := by
  unfold meshCut
  rw [← Real.rpow_mul hz]
  congr 1
  have h : (j:ℝ) ≠ 0 := by exact_mod_cast hj
  field_simp

theorem manuscript_lower_anchor_rows :
    lowerCut 4374 = 32256 ∧ lowerCut 4384 = 32256 ∧ lowerCut 4418 = 32256 ∧
      lower 32256 = 999999845291 := by decide +kernel

theorem high_upper_anchor_example :
    upperCut 5490 = 23855 ∧ upper 23855 = D + 20536 := by decide +kernel

private theorem seed_lower_zero_on_nonempty (ps : List ℕ) (hn : ps.Nodup)
    (h5 : ∀ p ∈ ps, 5 ≤ p) (level : ℝ) (hp : ps ≠ []) :
    (seed ps hn h5 level).lower.main = 0 := by
  cases ps with
  | nil => exact (hp rfl).elim
  | cons _ _ => rfl

theorem strict_seed_lower_scaled_zero {z : ℝ} (hz : 5 < z) (H level : ℝ) :
    scaledMain H z (strictSeed z level).lower.weights = 0 := by
  have h5 : 5 ∈ strictSievePrimes z := (mem_strictSievePrimes z 5).mpr ⟨by decide, by decide, hz⟩
  have hne : (strictSievePrimes z).sort (· ≤ ·) ≠ [] := by
    intro h
    have hm := (Finset.mem_sort (· ≤ ·)).mpr h5
    rw [h] at hm
    exact List.not_mem_nil hm
  have exact_zero (ps : List ℕ) (hn : ps.Nodup) (h5' : ∀ p ∈ ps, 5 ≤ p) (hp : ps ≠ []) :
      sieveMain ps.toFinset (seed ps hn h5' level).lower.weights (fun p => 2/(p:ℚ)) = 0 :=
    (seed_lower_main_exact ps hn h5' level).trans (seed_lower_zero_on_nonempty ps hn h5' level hp)
  have h := exact_zero ((strictSievePrimes z).sort (· ≤ ·)) (Finset.sort_nodup _ _)
    (fun p hp => (mem_strictSievePrimes z p |>.mp ((Finset.mem_sort (· ≤ ·)).mp hp)).2.1) hne
  simp only [Finset.sort_toFinset] at h
  unfold scaledMain strictSeed
  simp only [reindex,Finset.sort_toFinset]
  simp [h]

/-- The positive terminal lower entry requires a lower construction beyond the initializer. -/
theorem lower_terminal_requires_new_candidate {z : ℝ} (hz : 5 < z) (level : ℝ) :
    scaledMain D z (strictSeed z level).lower.weights < lower 32256 := by
  rw [strict_seed_lower_scaled_zero hz, manuscript_lower_anchor_rows.2.2.2]
  norm_num

end
end TwinJacobsthal.Pass132

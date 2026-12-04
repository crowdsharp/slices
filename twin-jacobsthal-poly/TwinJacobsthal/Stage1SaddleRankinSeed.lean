import TwinJacobsthal.Stage1SaddleRankinHighMesh
import TwinJacobsthal.Stage1SweepInitialGrid

namespace TwinJacobsthal.Stage1

noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 20000000

private def highRankinIndex (k : ℕ) : ℕ := 128+3*k

private def highSaddleSchedule : List (ℚ × ℚ) :=
  [(1,2137/1000),(5/4,2934/1000),(3/2,3880/1000),(7/4,5009/1000),
   (2,6358/1000),(9/4,7975/1000),(5/2,9919/1000),(11/4,12261/1000)]

private theorem high_saddle_schedule_checked {e : ℚ × ℚ} (he : e ∈ highSaddleSchedule) :
    0 ≤ e.1 ∧ e.1 ≤ 256 ∧ saddleMeshCap 128 127 100 e.1 highRankinIndex ≤ e.2 := by
  simp only [highSaddleSchedule,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals decide +kernel

private def highSaddleCandidate (u : ℚ) (e : ℚ × ℚ) : ℚ :=
  let gap := e.1*u-2*saddleMeshWeight 128 e.1 (highRankinIndex 128)-e.2
  if 0 ≤ gap then 1-volterraTail gap else 0

/-- A rational Rankin curve from eight independently checked tilts.
The prefix bound and the prime moment are checked on the same path. -/
def highSaddleMass100 (u : ℚ) : ℚ := highSaddleSchedule.foldr
  (fun e rest => max (highSaddleCandidate u e) rest) 0

theorem high_saddle_mass_100_sound {z : ℝ} {u : ℚ} (hz : 1 < z) (hL : 100 ≤ Real.log z) :
    (highSaddleMass100 u:ℝ) ≤ stratumSmoothMass z (z^(u:ℝ)) := by
  have hCandidate (e : ℚ × ℚ) (he : e ∈ highSaddleSchedule) :
      (highSaddleCandidate u e:ℝ) ≤ stratumSmoothMass z (z^(u:ℝ)) := by
    obtain ⟨h₁,h₂,h₃⟩ := high_saddle_schedule_checked he
    dsimp only [highSaddleCandidate]
    split_ifs with h
    · exact saddle_rankin_high_mesh_sound (i:=128) (n:=127) (height:=100)
        (xi:=e.1) (u:=u) (cap:=e.2) highRankinIndex hz (by simpa)
        (by decide) h₁ h₂ (by decide) rfl
        (fun a b hab => by dsimp [highRankinIndex]; omega)
        (by decide +kernel) h₃ h (by rw [sub_sub_cancel])
    · simpa using (smooth_mass_raw_bounds z (z^(u:ℝ))).1
  have hFold (l : List (ℚ × ℚ)) (hl : ∀ e ∈ l, e ∈ highSaddleSchedule) :
      (↑(l.foldr (fun e rest => max (highSaddleCandidate u e) rest) 0):ℝ) ≤
        stratumSmoothMass z (z^(u:ℝ)) := by
    induction l with
    | nil => simpa using (smooth_mass_raw_bounds z (z^(u:ℝ))).1
    | cons e tail ih =>
      rw [List.foldr_cons,Rat.cast_max]
      exact max_le (hCandidate e (hl _ (List.mem_cons_self ..)))
        (ih (fun f hf => hl _ (List.mem_cons_of_mem _ hf)))
  exact hFold _ (fun _ h => h)

/-- An exact saddle-point Rankin mass floor on the whole high ray.
The upper log endpoint is unrestricted. -/
theorem stage1_rankin_mass_100 {z : ℝ} (hz : 1 < z) (hL : 100 ≤ Real.log z) :
    (17/20:ℝ) ≤ stratumSmoothMass z (z^(9/2:ℝ)) := by
  have hFloor : (17/20:ℚ) ≤ highSaddleMass100 (9/2) := by decide +kernel
  have h := (Rat.cast_le (K:=ℝ).mpr hFloor).trans
    (high_saddle_mass_100_sound hz hL (u:=9/2))
  simpa only [Rat.cast_div,Rat.cast_ofNat] using h

/-- Use the checked Rankin curve with the staged upper enclosure
in the Selberg weight construction. -/
def saddleSeedBox : VolterraBounds := fun h b u =>
  (if 100 ≤ h then highSaddleMass100 u else 0, (volterraStartingBox h b u).2)

theorem saddle_seed_box_sound : VolterraSound saddleSeedBox := by
  intro z h u b hz hH hu hL hU
  refine ⟨?_, (volterra_starting_sound hz hH hu hL hU).2⟩
  unfold saddleSeedBox
  split_ifs with hs
  · have hh : (100:ℝ) ≤ h := by exact_mod_cast hs
    exact high_saddle_mass_100_sound (by linarith) (hh.trans hL)
  · simpa only [Rat.cast_zero] using (smooth_mass_raw_bounds z (z^(u:ℝ))).1

/-- An upper seed with main excess at most 3/17 and tiny norm
at every level from z^(19/2) upwards on the high ray. -/
theorem stage1_rankin_upper_100 {z s : ℝ} (hz : 1009 ≤ z) (hL : 100 ≤ Real.log z)
    (hs : 19/2 ≤ s) : SweepWeight true z (z^s) ⟨3/17,1/10^18⟩ := by
  have h := volterra_weight_seed saddle_seed_box_sound
    (height:=100) (u:=9/2) (s:=19/2) (ceiling:=none) hz (by decide)
    (by decide +kernel) (by decide +kernel) (by simpa) (by simp) (by decide +kernel)
  let w := (Pass129.strictSeed z ((z^((9/2:ℚ):ℝ))^2)).upper.weights
  have hM : 1/(saddleSeedBox 100 none (9/2)).1-1 ≤ (3/17:ℚ) := by decide +kernel
  have hR :
      (volterraScaledMajorant 100 (9/2)/(saddleSeedBox 100 none (9/2)).1)^2 *
        volterraTail (100*(19/2-2*(9/2))) ≤ (1/10^18:ℚ) := by decide +kernel
  have hD : 0 ≤ z^(19/2:ℝ) := Real.rpow_nonneg (by linarith) _
  have hw : SweepWeight true z (z^(19/2:ℝ)) ⟨3/17,1/10^18⟩ := by
    refine ⟨w,h.1,h.2.1.trans (Rat.cast_le.mpr hM),?_⟩
    simpa only [w,Rat.cast_ofNat,Rat.cast_div] using h.2.2.trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (Rat.cast_le.mpr hR) (by positivity)) (sq_nonneg _))
  exact sweep_weight_weaken hw hD (Real.rpow_le_rpow_of_exponent_le (by linarith) hs)
    (by decide +kernel) le_rfl le_rfl

end
end TwinJacobsthal.Stage1

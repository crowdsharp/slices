import Goldbach.J0ContourBridge
import Mathlib.Topology.Order.OrderClosed

/-! Exact strict/inclusive endpoint transfer. On a sufficiently short interval
to the right of W, the strict contour sum is exactly the inclusive sum at W.
This transfers both sides of any continuous envelope, including at integers. -/
open scoped Topology
open Filter Set
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem contourBelow_eq_inclusive {W x : ℝ} (hW : 0 ≤ W) (hWx : W < x)
    (hx : x ≤ (⌊W⌋₊ : ℝ) + 1) :
    TwinJacobsthal.contourBelow x = Finset.Icc 1 ⌊W⌋₊ := by
  ext n
  rw [TwinJacobsthal.mem_contourBelow, Finset.mem_Icc]
  constructor
  · rintro ⟨hn, hnx⟩
    have hnf : (n : ℝ) < (⌊W⌋₊ : ℝ) + 1 := hnx.trans_le hx
    have hnf' : n < ⌊W⌋₊ + 1 := by exact_mod_cast hnf
    exact ⟨hn, Nat.lt_succ_iff.mp hnf'⟩
  · rintro ⟨hn, hnf⟩
    exact ⟨hn, ((Nat.le_floor_iff hW).mp hnf).trans_lt hWx⟩

theorem G2_eq_J0Inclusive_of_right {W x : ℝ} (hW : 0 ≤ W) (hWx : W < x)
    (hx : x ≤ (⌊W⌋₊ : ℝ) + 1) :
    TwinJacobsthal.G2 x = J0Inclusive W := by
  unfold TwinJacobsthal.G2 TwinJacobsthal.contourSum J0Inclusive
  rw [contourBelow_eq_inclusive hW hWx hx]

/-- An exact shifted identity, useful for finite checks but not used to weaken
the analytic envelope by replacing W with its successor. -/
theorem J0Inclusive_eq_G2_floor_succ {W : ℝ} (hW : 0 ≤ W) :
    J0Inclusive W = TwinJacobsthal.G2 ((⌊W⌋₊ : ℝ) + 1) :=
  (G2_eq_J0Inclusive_of_right hW (Nat.lt_floor_add_one W) le_rfl).symm

theorem G2_eventually_eq_J0Inclusive {W : ℝ} (hW : 0 ≤ W) :
    ∀ᶠ x in 𝓝[>] W, TwinJacobsthal.G2 x = J0Inclusive W := by
  have hu : ∀ᶠ x in 𝓝[>] W, x < (⌊W⌋₊ : ℝ) + 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (Nat.lt_floor_add_one W))
  filter_upwards [self_mem_nhdsWithin, hu] with x hx hxu
  exact G2_eq_J0Inclusive_of_right hW hx hxu.le

theorem G2_tendsto_right_J0Inclusive {W : ℝ} (hW : 0 ≤ W) :
    Tendsto TwinJacobsthal.G2 (𝓝[>] W) (𝓝 (J0Inclusive W)) := by
  have heq : TwinJacobsthal.G2 =ᶠ[𝓝[>] W] (fun _ => J0Inclusive W) :=
    G2_eventually_eq_J0Inclusive hW
  exact tendsto_const_nhds.congr' heq.symm

theorem J0Inclusive_upper_of_strict {W : ℝ} (hW : 0 ≤ W) {F : ℝ → ℝ}
    (hF : ContinuousWithinAt F (Ioi W) W)
    (hbound : ∀ᶠ x in 𝓝[>] W, TwinJacobsthal.G2 x ≤ F x) :
    J0Inclusive W ≤ F W := by
  apply ge_of_tendsto hF
  filter_upwards [G2_eventually_eq_J0Inclusive hW, hbound] with x hx hb
  rwa [hx] at hb

theorem J0Inclusive_lower_of_strict {W : ℝ} (hW : 0 ≤ W) {F : ℝ → ℝ}
    (hF : ContinuousWithinAt F (Ioi W) W)
    (hbound : ∀ᶠ x in 𝓝[>] W, F x ≤ TwinJacobsthal.G2 x) :
    F W ≤ J0Inclusive W := by
  apply le_of_tendsto hF
  filter_upwards [G2_eventually_eq_J0Inclusive hW, hbound] with x hx hb
  rwa [hx] at hb

/-- Reusable endpoint-safe transfer of a two-sided continuous error envelope. -/
theorem J0Inclusive_error_of_strict {W : ℝ} (hW : 0 ≤ W) {P E : ℝ → ℝ}
    (hP : ContinuousWithinAt P (Ioi W) W)
    (hE : ContinuousWithinAt E (Ioi W) W)
    (hbound : ∀ᶠ x in 𝓝[>] W, |TwinJacobsthal.G2 x - P x| ≤ E x) :
    |J0Inclusive W - P W| ≤ E W := by
  apply le_of_tendsto_of_tendsto (continuousWithinAt_const.sub hP).abs hE
  filter_upwards [G2_eventually_eq_J0Inclusive hW, hbound] with x hx hb
  rwa [hx] at hb

end ArithmeticSupports
end Goldbach

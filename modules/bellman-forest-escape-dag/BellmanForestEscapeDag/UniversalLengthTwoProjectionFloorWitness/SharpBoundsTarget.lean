import BellmanForestEscapeDag.Specs
import Mathlib.Analysis.Complex.Norm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace BellmanForestEscapeDag.UniversalLengthTwoProjectionFloorWitness

theorem projected_dist_twice {f : ℕ → ℝ} {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    2*dist (f i) (f j) ≤
      (∑ k ∈ Finset.range m, dist (f k) (f (k+1)))+dist (f m) (f 0) := by
  have oneSide {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
      2*dist (f a) (f b) ≤
        (∑ k ∈ Finset.range m, dist (f k) (f (k+1)))+dist (f m) (f 0) := by
    let L (k : ℕ) := dist (f k) (f (k+1))
    have ha := dist_le_Ico_sum_dist f (Nat.zero_le a)
    have hab' := dist_le_Ico_sum_dist f hab
    have hb := dist_le_Ico_sum_dist f hbm
    have ht : dist (f a) (f b) ≤ dist (f 0) (f a) + dist (f m) (f 0) + dist (f b) (f m) := by
      rw [dist_comm (f 0) (f a), dist_comm (f m) (f 0), dist_comm (f b) (f m)]
      linarith only [dist_triangle (f a) (f 0) (f b), dist_triangle (f 0) (f m) (f b)]
    have hp : (∑ k ∈ Finset.Ico 0 a, L k) + (∑ k ∈ Finset.Ico a b, L k) +
        (∑ k ∈ Finset.Ico b m, L k) = ∑ k ∈ Finset.range m, L k := by
      rw [Finset.sum_Ico_consecutive L (Nat.zero_le a) hab,
        Finset.sum_Ico_consecutive L (Nat.zero_le b) hbm, Nat.Ico_zero_eq_range]
    dsimp only [L] at hp
    linarith only [ha,hab',hb,ht,hp]
  rcases le_total i j with h | h
  · exact oneSide h hj
  · rw [dist_comm]
    exact oneSide h hi

noncomputable def rotation (θ : ℝ) : ℂ := ⟨Real.cos θ, Real.sin θ⟩

theorem rotation_norm (θ : ℝ) : ‖rotation θ‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1
  rw [Complex.sq_norm, Complex.normSq_apply]
  change Real.cos θ*Real.cos θ+Real.sin θ*Real.sin θ = _
  nlinarith only [Real.sin_sq_add_cos_sq θ]

theorem rotation_dist (θ : ℝ) (z v : ℂ) : dist (rotation θ*z) (rotation θ*v) = dist z v := by
  simp only [dist_eq_norm, ← mul_sub, norm_mul, rotation_norm, one_mul]

theorem chord_aligned (d : ℂ) : (rotation (-d.arg)*d).im = 0 := by
  change Real.cos (-d.arg)*d.im + Real.sin (-d.arg)*d.re = 0
  rw [Real.cos_neg,Real.sin_neg,←Complex.norm_mul_sin_arg,←Complex.norm_mul_cos_arg]
  ring


private def wormZ {m : ℕ} (w : Fin (m+1) → Fin 2 → ℝ) (k : ℕ) : ℂ :=
  if hk : k < m+1 then ⟨w ⟨k,hk⟩ 0,w ⟨k,hk⟩ 1⟩ else 0

private theorem wormZ_at {m : ℕ} (w : Fin (m+1) → Fin 2 → ℝ) (k : Fin (m+1)) :
    wormZ w k.val = ⟨w k 0, w k 1⟩ := dite_eq_left k.isLt

private theorem wormZ_length {m : ℕ} (w : Fin (m+1) → Fin 2 → ℝ) :
    (∑ j ∈ Finset.range m, dist (wormZ w j) (wormZ w (j+1))) =
      ∑ j : Fin m, Real.sqrt ((w j.succ 0-w j.castSucc 0)^2+(w j.succ 1-w j.castSucc 1)^2) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  change dist (wormZ w j.castSucc.val) (wormZ w j.succ.val) = _
  rw [wormZ_at, wormZ_at, dist_comm, dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im]
  rw [pow_two,pow_two]
theorem length_ge2_bellman_ok : BellmanForestEscapeDag.Specs.UniversalLengthTwoProjectionFloorWitnessSpec := by
  intro m w hWidth
  let z := wormZ w
  let θ := -(z m - z 0).arg
  let f (i : ℕ) := (rotation θ * z i).im
  have hclosed : f m = f 0 := by
    have h := chord_aligned (z m - z 0)
    change (rotation θ * (z m - z 0)).im = 0 at h
    rw [mul_sub, Complex.sub_im, sub_eq_zero] at h
    exact h
  obtain ⟨i, j, hwidth⟩ := hWidth (Real.pi / 2 - θ)
  rw [Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub] at hwidth
  have hdiff : 1 ≤ f i.val - f j.val := by
    simp only [f, z, rotation, wormZ_at, Complex.mul_im]
    nlinarith only [hwidth]
  have hdist : 1 ≤ dist (f i.val) (f j.val) := by
    rw [Real.dist_eq]
    exact hdiff.trans (le_abs_self _)
  have hvar := projected_dist_twice (f := f) (m := m)
    (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
  rw [hclosed, dist_self, add_zero] at hvar
  have hsum : (∑ k ∈ Finset.range m, dist (f k) (f (k + 1))) ≤
      ∑ k ∈ Finset.range m, dist (z k) (z (k + 1)) := by
    apply Finset.sum_le_sum
    intro k _
    rw [← rotation_dist θ (z k) (z (k + 1))]
    change dist (rotation θ * z k).im (rotation θ * z (k + 1)).im ≤ _
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  have hLen : (∑ k ∈ Finset.range m, dist (z k) (z (k + 1))) = Specs.PolygonalLength w :=
    wormZ_length w
  rw [hLen] at hsum
  linarith only [hdist,hvar,hsum]

end BellmanForestEscapeDag.UniversalLengthTwoProjectionFloorWitness

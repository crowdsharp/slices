/- The finite rectangle embedding uses the coordinate and translation
   machinery of CrowdSharp record 30831 by albenweeks. The height bound
   comes from the sum of the two coordinate variations. -/
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Convex.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace CrowdSharpWorm

private def absCoords (z : ℂ) : ℂ := ⟨|z.re|, |z.im|⟩

private theorem absCoords_norm (z : ℂ) : ‖absCoords z‖ = ‖z‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1
  simp only [Complex.sq_norm, Complex.normSq_apply, absCoords, ← pow_two, sq_abs]

theorem variation_sq (z : ℕ → ℂ) (m : ℕ) (extra : ℂ) :
    ((∑ k ∈ Finset.range m, |(z k).re-(z (k+1)).re|)+|extra.re|)^2 +
    ((∑ k ∈ Finset.range m, |(z k).im-(z (k+1)).im|)+|extra.im|)^2 ≤
      ((∑ k ∈ Finset.range m, dist (z k) (z (k+1)))+‖extra‖)^2 := by
  let v (k : ℕ) := absCoords (z k-z (k+1))
  let a := (∑ k ∈ Finset.range m, v k) + absCoords extra
  have h : ‖a‖ ≤ (∑ k ∈ Finset.range m, dist (z k) (z (k+1)))+‖extra‖ := by
    apply (norm_add_le _ _).trans
    gcongr
    · simpa [v, absCoords_norm, dist_eq_norm] using norm_sum_le (Finset.range m) v
    · exact (absCoords_norm _).le
  have hsq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans h)).2 h
  simpa only [a, v, Complex.sq_norm, Complex.normSq_apply, Complex.add_re,
    Complex.add_im, Complex.re_sum, Complex.im_sum, absCoords,
    Complex.re, Complex.im, Complex.sub_re, Complex.sub_im, ← pow_two] using hsq

theorem projected_dist {f : ℕ → ℝ} {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    dist (f i) (f j) ≤ ∑ k ∈ Finset.range m, dist (f k) (f (k+1)) := by
  have oneSide {a b : ℕ} (hab : a ≤ b) (hbm : b ≤ m) :
      dist (f a) (f b) ≤ ∑ k ∈ Finset.range m, dist (f k) (f (k+1)) :=
    (dist_le_Ico_sum_dist f hab).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun t ht => Finset.mem_range.mpr ((Finset.mem_Ico.mp ht).2.trans_le hbm))
      (fun _ _ _ => dist_nonneg))
  rcases le_total i j with h | h
  · exact oneSide h hj
  · rw [dist_comm]
    exact oneSide h hi

/-- The return segment converts total variation into twice the projected diameter. -/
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

theorem narrow_orientation (z : ℕ → ℂ) {m : ℕ}
    (hL : ∑ k ∈ Finset.range m, dist (z k) (z (k+1)) ≤ 1) :
    ∃ θ : ℝ, ∀ i j : ℕ, i ≤ m → j ≤ m →
      |(rotation θ*z i).im-(rotation θ*z j).im| ≤ 59/125 := by
  let d := z m-z 0
  by_cases hsmall : ‖d‖ ≤ 1/3
  · let X := (∑ k ∈ Finset.range m, |(z k).re-(z (k+1)).re|)+|d.re|
    let Y := (∑ k ∈ Finset.range m, |(z k).im-(z (k+1)).im|)+|d.im|
    have h := variation_sq z m d
    change X^2+Y^2 ≤ _ at h
    have hS : X^2+Y^2 ≤ (4/3 : ℝ)^2 := h.trans
      ((sq_le_sq₀ (by positivity) (by norm_num)).2 (by linarith only [hL,hsmall]))
    have hX (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
        2*|(z i).re-(z j).re| ≤ X := by
      simpa only [Real.dist_eq, X, d, Complex.sub_re] using
        (projected_dist_twice (f := fun k => (z k).re) hi hj)
    have hY (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) :
        2*|(z i).im-(z j).im| ≤ Y := by
      simpa only [Real.dist_eq, Y, d, Complex.sub_im] using
        (projected_dist_twice (f := fun k => (z k).im) hi hj)
    by_cases hy : Y ≤ 2*(59/125)
    · refine ⟨0, fun i j hi hj => ?_⟩
      have hh : rotation 0 = 1 := Complex.ext (by simp [rotation]) (by simp [rotation])
      rw [hh, one_mul, one_mul]
      linarith only [hY i j hi hj,hy]
    · have hx : X ≤ 2*(59/125) := by
        by_contra! hn
        have hx2 := (sq_le_sq₀ (by norm_num : 0 ≤ (2*(59/125) : ℝ))
          (by linarith only [hn])).2 hn.le
        have hy2 := (sq_le_sq₀ (by norm_num : 0 ≤ (2*(59/125) : ℝ))
          (by linarith only [hy])).2 (le_of_lt (lt_of_not_ge hy))
        linarith only [hS,hx2,hy2]
      refine ⟨Real.pi/2, fun i j hi hj => ?_⟩
      have hr (k : ℕ) : (rotation (Real.pi/2)*z k).im = (z k).re := by
        change Real.cos (Real.pi/2)*(z k).im+Real.sin (Real.pi/2)*(z k).re = _
        simp
      rw [hr i,hr j]
      linarith only [hX i j hi hj,hx]
  · let θ := -d.arg
    let v (k : ℕ) := rotation θ*z k
    have he : (v m).im-(v 0).im = 0 := by
      have hh := chord_aligned d
      change (rotation θ * (z m-z 0)).im = 0 at hh
      simpa only [mul_sub, Complex.sub_im, v] using hh
    have hdist : dist (v m) (v 0) = ‖d‖ := by
      simpa only [v, d, dist_eq_norm] using rotation_dist θ (z m) (z 0)
    have hR : |(v m).re-(v 0).re| = ‖d‖ := by
      apply (sq_eq_sq₀ (abs_nonneg _) (norm_nonneg _)).1
      rw [sq_abs, ← hdist, dist_eq_norm, Complex.sq_norm, Complex.normSq_apply,
        Complex.sub_re, Complex.sub_im, he]
      ring
    let X := ∑ k ∈ Finset.range m, |(v k).re-(v (k+1)).re|
    let Y := ∑ k ∈ Finset.range m, |(v k).im-(v (k+1)).im|
    have h : X^2+Y^2 ≤ (∑ k ∈ Finset.range m, dist (v k) (v (k+1)))^2 := by
      simpa only [X,Y, Complex.zero_re, Complex.zero_im, abs_zero, norm_zero, add_zero] using
        variation_sq v m 0
    simp only [v, rotation_dist] at h
    have hS : X^2+Y^2 ≤ 1 := h.trans
      (by simpa using (sq_le_sq₀ (Finset.sum_nonneg fun _ _ => dist_nonneg) zero_le_one).2 hL)
    have hX : 1/3 ≤ X := by
      have hk := projected_dist (f := fun k => (v k).re) (Nat.le_refl m) (Nat.zero_le m)
      simp only [Real.dist_eq, hR] at hk
      change ‖d‖ ≤ X at hk
      exact (le_of_lt (lt_of_not_ge hsmall)).trans hk
    have hY : Y ≤ 2*(59/125) := by
      by_contra! hn
      have hXsq := (sq_le_sq₀ (by norm_num : 0 ≤ (1/3 : ℝ)) (by positivity : 0 ≤ X)).2 hX
      have hYsq := (sq_le_sq₀ (by norm_num : 0 ≤ (2*(59/125) : ℝ)) (by positivity : 0 ≤ Y)).2 hn.le
      linarith only [hS,hXsq,hYsq]
    refine ⟨θ, fun i j hi hj => ?_⟩
    have hk := projected_dist_twice (f := fun k => (v k).im) hi hj
    simp only [Real.dist_eq, he, abs_zero, add_zero] at hk
    change 2*|(v i).im-(v j).im| ≤ Y at hk
    linarith only [hk,hY]


end CrowdSharpWorm

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Moser's Worm Problem: Certified Convex Universal Cover Area Upper Bound (Area(K) ≤ C) (`moser-worm-convex-cover-area-cap`):
    Certified upper bound C on the area of a convex planar set covering all unit-length polygonal chains. -/
def MoserWormConvexCoverAreaCapBound (C : ℝ) : Prop :=
  ∃ (a b : ℝ) (K : Set (Fin 2 → ℝ)),
    0 < a ∧ 0 < b ∧ a * b ≤ C ∧
    (∀ p ∈ K, 0 ≤ p 0 ∧ p 0 ≤ a ∧ 0 ≤ p 1 ∧ p 1 ≤ b) ∧
    Convex ℝ K ∧
    ∀ (m : ℕ) (w : Fin (m + 1) → Fin 2 → ℝ),
      (∑ j : Fin m,
        Real.sqrt (((w j.succ 0 - w j.castSucc 0) ^ 2) + ((w j.succ 1 - w j.castSucc 1) ^ 2))) ≤ 1 →
      ∃ θ tx ty : ℝ, ∀ k : Fin (m + 1),
        (fun i : Fin 2 =>
          if i = 0 then Real.cos θ * w k 0 - Real.sin θ * w k 1 + tx
          else Real.sin θ * w k 0 + Real.cos θ * w k 1 + ty) ∈ K

private def wormZ {m : ℕ} (w : Fin (m+1) → Fin 2 → ℝ) (k : ℕ) : ℂ :=
  if hk : k < m+1 then ⟨w ⟨k,hk⟩ 0,w ⟨k,hk⟩ 1⟩ else 0

private theorem wormZ_at {m : ℕ} (w : Fin (m+1) → Fin 2 → ℝ) (k : Fin (m+1)) :
    wormZ w k.val = ⟨w k 0, w k 1⟩ := dif_pos k.isLt

private theorem wormZ_length {m : ℕ} (w : Fin (m+1) → Fin 2 → ℝ) :
    (∑ j ∈ Finset.range m, dist (wormZ w j) (wormZ w (j+1))) =
      ∑ j : Fin m, Real.sqrt ((w j.succ 0-w j.castSucc 0)^2+(w j.succ 1-w j.castSucc 1)^2) := by
  rw [← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro j _
  change dist (wormZ w j.castSucc.val) (wormZ w j.succ.val) = _
  rw [wormZ_at, wormZ_at, dist_comm, dist_eq_norm, Complex.norm_def, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.re, Complex.im]
  rw [pow_two,pow_two]

theorem target_bound : MoserWormConvexCoverAreaCapBound (59/125) := by
  let lo : Fin 2 → ℝ := fun _ => 0
  let hi : Fin 2 → ℝ := fun a => if a = 0 then 1 else 59/125
  let K := Set.Icc lo hi
  refine ⟨1,59/125,K,by norm_num,by norm_num,by norm_num,?_,convex_Icc lo hi,?_⟩
  · intro p hp
    exact ⟨hp.1 0,by simpa [hi] using hp.2 0,hp.1 1,by simpa [hi] using hp.2 1⟩
  · intro m w hlen
    let z := wormZ w
    let L (i : ℕ) := dist (z i) (z (i+1))
    have hlen' : ∑ j ∈ Finset.range m, L j ≤ 1 := (wormZ_length w).trans_le hlen
    obtain ⟨θ,hHeight⟩ := CrowdSharpWorm.narrow_orientation z hlen'
    let R := CrowdSharpWorm.rotation θ
    let v (i : ℕ) := R*z i
    have hRe (i j : ℕ) : |(v i).re-(v j).re| ≤ dist (z i) (z j) := by
      rw [← CrowdSharpWorm.rotation_dist θ (z i) (z j), dist_eq_norm]
      exact Complex.abs_re_le_norm (v i-v j)
    have hdist (i j : ℕ) (hij : i ≤ j) (hjm : j ≤ m) : dist (z i) (z j) ≤ 1 :=
      (dist_le_Ico_sum_dist z hij).trans ((Finset.sum_le_sum_of_subset_of_nonneg
        (fun t ht => Finset.mem_range.mpr ((Finset.mem_Ico.mp ht).2.trans_le hjm))
        (fun _ _ _ => dist_nonneg)).trans hlen')
    have hWidth (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) : |(v i).re-(v j).re| ≤ 1 := by
      apply (hRe i j).trans
      rcases le_total i j with h | h
      · exact hdist i j h hj
      · rw [dist_comm]
        exact hdist j i h hi
    obtain ⟨ix,_,hx⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (m+1)))
      (fun i => (v i.val).re) Finset.univ_nonempty
    obtain ⟨iy,_,hy⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin (m+1)))
      (fun i => (v i.val).im) Finset.univ_nonempty
    refine ⟨θ,-(v ix.val).re,-(v iy.val).im,?_⟩
    intro k
    have hx₀ := hx k (Finset.mem_univ k)
    have hy₀ := hy k (Finset.mem_univ k)
    have hx₁ := (abs_le.mp (hWidth k.val ix.val (by omega) (by omega))).2
    have hy₁ := (abs_le.mp (hHeight k.val iy.val (by omega) (by omega))).2
    have hvx : (v k.val).re = Real.cos θ*w k 0-Real.sin θ*w k 1 := by
      dsimp only [v,R,CrowdSharpWorm.rotation,z]
      rw [wormZ_at]
      rfl
    have hvy : (v k.val).im = Real.sin θ*w k 0+Real.cos θ*w k 1 := by
      dsimp only [v,R,CrowdSharpWorm.rotation,z]
      rw [wormZ_at]
      change Real.cos θ*w k 1 + Real.sin θ*w k 0 = _
      ring
    constructor
    · intro i
      fin_cases i
      · change 0 ≤ Real.cos θ*w k 0-Real.sin θ*w k 1 + -(v ix.val).re
        rw [←hvx]
        linarith
      · change 0 ≤ Real.sin θ*w k 0+Real.cos θ*w k 1 + -(v iy.val).im
        rw [←hvy]
        linarith
    · intro i
      fin_cases i
      · change Real.cos θ*w k 0-Real.sin θ*w k 1 + -(v ix.val).re ≤ 1
        rw [←hvx]
        linarith
      · change Real.sin θ*w k 0+Real.cos θ*w k 1 + -(v iy.val).im ≤ 59/125
        rw [←hvy]
        linarith

end SharpBounds

#print axioms SharpBounds.target_bound

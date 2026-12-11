import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.MoserWormConvexCoverAreaCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : MoserWormConvexCoverAreaCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/mo/moser-worm-convex-cover-area-cap/ (exclude .lake/) -/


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

theorem target_bound : MoserWormConvexCoverAreaCapBound (1/2) := by
  let lo : Fin 2 → ℝ := fun _ => 0
  let hi : Fin 2 → ℝ := fun a => if a = 0 then 1 else 1/2
  let K := Set.Icc lo hi
  refine ⟨1,1/2,K,by norm_num,by norm_num,by norm_num,?_,convex_Icc lo hi,?_⟩
  · intro p hp
    exact ⟨hp.1 0,by simpa [hi] using hp.2 0,hp.1 1,by simpa [hi] using hp.2 1⟩
  · intro m w hlen
    let z := wormZ w
    let L (i : ℕ) := dist (z i) (z (i+1))
    have hlen' : ∑ j ∈ Finset.range m, L j ≤ 1 := (wormZ_length w).trans_le hlen
    let d := z m-z 0
    let θ := -d.arg
    let R : ℂ := ⟨Real.cos θ,Real.sin θ⟩
    let v (i : ℕ) := R*z i
    have hR : ‖R‖ = 1 := by
      have hsq : ‖R‖^2 = (1:ℝ)^2 := by
        rw [Complex.sq_norm,Complex.normSq_apply]
        change Real.cos θ*Real.cos θ + Real.sin θ*Real.sin θ = _
        nlinarith only [Real.sin_sq_add_cos_sq θ]
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq
    have hyend : (v m).im = (v 0).im := by
      have h : (R*d).im = 0 := by
        change Real.cos (-d.arg)*d.im + Real.sin (-d.arg)*d.re = 0
        rw [Real.cos_neg,Real.sin_neg,←Complex.norm_mul_sin_arg,←Complex.norm_mul_cos_arg]
        ring
      change (R*(z m-z 0)).im = 0 at h
      rwa [mul_sub,Complex.sub_im,sub_eq_zero] at h
    have hv (i j : ℕ) : dist (v i) (v j) = dist (z i) (z j) := by
      simp only [dist_eq_norm,v,← mul_sub,norm_mul,hR,one_mul]
    have hRe (i j : ℕ) : |(v i).re-(v j).re| ≤ dist (z i) (z j) := by
      rw [← hv,dist_eq_norm,←Complex.sub_re]
      exact Complex.abs_re_le_norm _
    have hIm (i j : ℕ) : dist (v i).im (v j).im ≤ dist (z i) (z j) := by
      rw [← hv,Real.dist_eq,dist_eq_norm,←Complex.sub_im]
      exact Complex.abs_im_le_norm _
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
    have hHeight_sorted (i j : ℕ) (hij : i ≤ j) (hjm : j ≤ m) :
        dist (v i).im (v j).im ≤ 1/2 := by
      have hseg (a b : ℕ) (hab : a ≤ b) : dist (v a).im (v b).im ≤ ∑ k ∈ Finset.Ico a b, L k :=
        dist_le_Ico_sum_of_dist_le (f := fun a => (v a).im) hab (fun {k} _ _ => hIm k (k+1))
      have h₀ := hseg 0 i (Nat.zero_le i)
      have h₁ := hseg i j hij
      have h₂ := hseg j m hjm
      have hT : dist (v i).im (v j).im ≤ dist (v 0).im (v i).im + dist (v j).im (v m).im := by
        calc
          _ ≤ dist (v i).im (v 0).im + dist (v 0).im (v j).im := dist_triangle _ _ _
          _ = _ := by
            rw [dist_comm (v i).im (v 0).im, dist_comm (v j).im (v m).im, hyend]
      have hparts : (∑ k ∈ Finset.Ico 0 i, L k) + (∑ k ∈ Finset.Ico i j, L k) +
          (∑ k ∈ Finset.Ico j m, L k) = ∑ k ∈ Finset.range m, L k := by
        rw [Finset.sum_Ico_consecutive L (Nat.zero_le i) hij,
          Finset.sum_Ico_consecutive L (Nat.zero_le j) hjm,Nat.Ico_zero_eq_range]
      linarith only [hlen', h₀,h₁,h₂,hT,hparts]
    have hHeight (i j : ℕ) (hi : i ≤ m) (hj : j ≤ m) : |(v i).im-(v j).im| ≤ 1/2 := by
      rw [←Real.dist_eq]
      rcases le_total i j with h | h
      · exact hHeight_sorted i j h hj
      · rw [dist_comm]
        exact hHeight_sorted j i h hi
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
      dsimp only [v,z]
      rw [wormZ_at]
      rfl
    have hvy : (v k.val).im = Real.sin θ*w k 0+Real.cos θ*w k 1 := by
      dsimp only [v,z]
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
      · change Real.sin θ*w k 0+Real.cos θ*w k 1 + -(v iy.val).im ≤ 1/2
        rw [←hvy]
        linarith

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

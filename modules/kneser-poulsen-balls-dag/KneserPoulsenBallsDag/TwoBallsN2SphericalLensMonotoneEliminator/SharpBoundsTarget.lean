import KneserPoulsenBallsDag.Specs
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Positivity

open scoped InnerProductSpace

namespace KneserPoulsenBallsDag.TwoBallsN2SphericalLensMonotoneEliminator

open MeasureTheory Metric Set Specs WithLp

private theorem dist_square {d : ℕ} (a b : Fin d → ℝ) :
    (dist (toLp 2 a) (toLp 2 b)) ^ 2 = ∑ j : Fin d, (a j - b j) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt]
  · simp [Real.dist_eq, sq_abs]
  · positivity

private theorem vol_union_eq {d n : ℕ} (c : Fin n → Fin d → ℝ) (r : Fin n → ℝ)
    (hr : ∀ i, 0 ≤ r i) :
    volume (⋃ i, ClosedBallSet (c i) (r i)) = volume (⋃ i, closedBall (toLp 2 (c i)) (r i)) := by
  have hp (i : Fin n) : toLp 2 ⁻¹' closedBall (toLp 2 (c i)) (r i) = ClosedBallSet (c i) (r i) := by
    ext x
    change dist (toLp 2 x) (toLp 2 (c i)) ≤ r i ↔ _
    rw [← sq_le_sq₀ dist_nonneg (hr i), dist_square]
    rfl
  have hm : MeasurableSet (⋃ i, closedBall (toLp 2 (c i)) (r i)) :=
    MeasurableSet.iUnion fun _ => measurableSet_closedBall
  rw [← (PiLp.volume_preserving_toLp (Fin d)).measure_preimage hm.nullMeasurableSet,
    Set.preimage_iUnion]
  simp_rw [hp]

private theorem volume_inter_union_mono {d : ℕ} {ι : Type*} [Countable ι]
    (a : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ) (b c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (h : ∀ i, dist (a i) c ≤ dist (a i) b) :
    volume ((⋃ i, closedBall (a i) (r i)) ∩ closedBall b s) ≤
      volume ((⋃ i, closedBall (a i) (r i)) ∩ closedBall c s) := by
  by_cases hbc : b = c
  · subst c
    rfl
  let E := EuclideanSpace ℝ (Fin d)
  let w : E := b - c
  let m : E := (1 / 2 : ℝ) • (b + c)
  let S : E ≃ₗᵢ[ℝ] E := (ℝ ∙ w)ᗮ.reflection
  let σ (x : E) : E := S (x - m) + m
  have hs (x : E) : σ (σ x) = x := by simp [σ, S, Submodule.reflection_reflection]
  have hd (x y : E) : dist (σ x) (σ y) = dist x y := by
    simp [σ, S.dist_map, dist_sub_right]
  have hb : σ b = c := by
    have hbmid : b - m = (1 / 2 : ℝ) • w := by dsimp [m, w]; module
    simp only [σ, hbmid, map_smul]
    have hn : S w = -w := Submodule.reflection_orthogonalComplement_singleton_eq_neg _
    rw [hn]
    dsimp [m, w]
    module
  have hc : σ c = b := hb ▸ hs b
  have hvol : MeasurePreserving σ := by
    simpa [σ, Function.comp_def, sub_eq_add_neg] using
      (measurePreserving_add_right volume m).comp
        (S.measurePreserving.comp (measurePreserving_add_right volume (-m)))
  have hdist (x y : E) : dist x y ^ 2 = ⟪x - y, x - y⟫_ℝ := by
    rw [dist_eq_norm, real_inner_self_eq_norm_sq]
  have hnear (x : E) : dist x c ^ 2 - dist x b ^ 2 = 2 * ⟪w, x - m⟫_ℝ := by
    rw [hdist x c, hdist x b]
    simp only [w, m, inner_sub_left, inner_sub_right, real_inner_smul_right, inner_add_right]
    rw [real_inner_comm x b, real_inner_comm x c, real_inner_comm c b]
    ring
  have hw (x : E) : x - σ x = (2 * (⟪w, x - m⟫_ℝ / ‖w‖ ^ 2)) • w := by
    simp only [σ, S, Submodule.reflection_orthogonal_apply, Submodule.reflection_singleton_apply]
    rw [two_smul ℕ, ← two_smul ℝ, smul_smul]
    abel
  have hsclose (x y : E) (hx : dist x b ≤ dist x c) (hy : dist y c ≤ dist y b) :
      dist (σ x) y ≤ dist x y := by
    have hsignY : ⟪w, y - m⟫_ℝ ≤ 0 := by
      have hpow := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hy
      linarith [hnear y]
    have hsignX : 0 ≤ ⟪w, x - m⟫_ℝ := by
      have hpow := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr hx
      linarith [hnear x]
    have hm : σ m = m := by simp [σ]
    have hdMid := hd x m
    rw [hm, dist_eq_norm, dist_eq_norm] at hdMid
    have hexp (z : E) : dist z y ^ 2 = ‖z - m‖ ^ 2 + ‖y - m‖ ^ 2 - 2 * ⟪z - m, y - m⟫_ℝ := by
      rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      simp only [inner_sub_left, inner_sub_right]
      rw [real_inner_comm y z, real_inner_comm m z, real_inner_comm m y]
      ring
    have hinner : 0 ≤ ⟪σ x - m, y - m⟫_ℝ - ⟪x - m, y - m⟫_ℝ := by
      rw [← inner_sub_left, show σ x - m - (x - m) = -(x - σ x) by abel, hw,
        inner_neg_left, real_inner_smul_left]
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (by norm_num) (div_nonneg hsignX (sq_nonneg _))) hsignY)
    apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
    rw [hexp, hexp, hdMid]
    linarith
  let U := ⋃ i, closedBall (a i) (r i)
  let P := U ∩ closedBall b s
  let Q := U ∩ closedBall c s
  let T := P \ Q
  have hmU : MeasurableSet U := MeasurableSet.iUnion fun _ => measurableSet_closedBall
  have hmP : MeasurableSet P := hmU.inter measurableSet_closedBall
  have hmQ : MeasurableSet Q := hmU.inter measurableSet_closedBall
  have hmT : MeasurableSet T := hmP.diff hmQ
  have hmap : σ ⁻¹' T ⊆ Q \ P := by
    intro x hx
    have hxs : σ x ∈ P ∧ σ x ∉ Q := hx
    have hbx : dist (σ x) b ≤ s := hxs.1.2
    have hcx : s < dist (σ x) c := by
      exact lt_of_not_ge fun hle => hxs.2 ⟨hxs.1.1, hle⟩
    have hxU : x ∈ U := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp hxs.1.1
      have hax : dist (σ x) (a i) ≤ r i := hi
      have hax' := (hsclose (σ x) (a i) (hbx.trans hcx.le) (h i)).trans hax
      rw [hs] at hax'
      exact mem_iUnion.mpr ⟨i, hax'⟩
    have hnew := hd x c
    have hold := hd x b
    rw [hc] at hnew
    rw [hb] at hold
    refine ⟨⟨hxU, ?_⟩, ?_⟩
    · change dist x c ≤ s
      rwa [← hnew]
    · intro hp
      apply not_le_of_gt hcx
      rw [hold]
      exact hp.2
  have hP : (P ∩ Q) ∪ T = P := inter_union_sdiff _ _
  have hdisj : Disjoint (P ∩ Q) T :=
    Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
  have hdisj' : Disjoint (P ∩ Q) (σ ⁻¹' T) :=
    Set.disjoint_left.mpr fun _ hx hy => (hmap hy).2 hx.1
  change volume P ≤ volume Q
  rw [← hP, measure_union hdisj hmT, ← hvol.measure_preimage hmT.nullMeasurableSet,
    ← measure_union hdisj' (hvol.measurable hmT)]
  exact measure_mono (union_subset inter_subset_right (hmap.trans diff_subset))

/-- Moving one ball closer to every fixed center decreases the union volume. -/
theorem volume_single_center_contraction {d : ℕ} {ι : Type*} [Countable ι]
    (a : ι → EuclideanSpace ℝ (Fin d)) (r : ι → ℝ) (b c : EuclideanSpace ℝ (Fin d)) (s : ℝ)
    (h : ∀ i, dist (a i) c ≤ dist (a i) b) :
    volume ((⋃ i, closedBall (a i) (r i)) ∪ closedBall c s) ≤
      volume ((⋃ i, closedBall (a i) (r i)) ∪ closedBall b s) := by
  have hp := measure_union_add_inter (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (⋃ i, closedBall (a i) (r i)) (measurableSet_closedBall (x := b) (ε := s))
  have hq := measure_union_add_inter (μ := (volume : Measure (EuclideanSpace ℝ (Fin d))))
    (⋃ i, closedBall (a i) (r i)) (measurableSet_closedBall (x := c) (ε := s))
  rw [Measure.addHaar_closedBall_center volume c s, ← Measure.addHaar_closedBall_center volume b s] at hq
  have hfin : volume ((⋃ i, closedBall (a i) (r i)) ∩ closedBall b s) ≠ ⊤ :=
    (lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top).ne
  apply (ENNReal.add_le_add_iff_right hfin).mp
  calc
    _ ≤ volume ((⋃ i, closedBall (a i) (r i)) ∪ closedBall c s) +
        volume ((⋃ i, closedBall (a i) (r i)) ∩ closedBall c s) :=
      add_le_add_right (volume_inter_union_mono a r b c s h) _
    _ = _ := hq.trans hp.symm

theorem n2_two_balls_lens_kp_ok : TwoBallsN2SphericalLensMonotoneEliminatorSpec := by
  intro d p q r _ hr hdist
  rw [vol_union_eq p r (fun i => (hr i).le), vol_union_eq q r (fun i => (hr i).le)]
  have union_two (x : Fin 2 → EuclideanSpace ℝ (Fin d)) : (⋃ i, closedBall (x i) (r i)) =
      closedBall (x 0) (r 0) ∪ closedBall (x 1) (r 1) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_union]
    constructor
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
  rw [union_two (fun i => toLp 2 (p i)), union_two (fun i => toLp 2 (q i))]
  let a := toLp 2 (p 0)
  let b := toLp 2 (p 1)
  let a' := toLp 2 (q 0)
  let b' := toLp 2 (q 1)
  let t := a' - a
  let c := b' - t
  have ha : a + t = a' := by dsimp [t]; abel
  have hb : c + t = b' := by simp [c]
  have hdist0 := hdist 0 1
  rw [← dist_square, ← dist_square] at hdist0
  have hclose : dist a c ≤ dist a b := by
    rw [← dist_add_right a c t, ha, hb]
    exact (sq_le_sq₀ dist_nonneg dist_nonneg).mp hdist0
  have hpre : (fun x => x + t) ⁻¹' (closedBall a' (r 0) ∪ closedBall b' (r 1)) =
      closedBall a (r 0) ∪ closedBall c (r 1) := by
    ext x
    simp only [mem_preimage, mem_union, mem_closedBall, ← ha, ← hb, dist_add_right]
  change volume (closedBall a' (r 0) ∪ closedBall b' (r 1)) ≤
    volume (closedBall a (r 0) ∪ closedBall b (r 1))
  rw [← measure_preimage_add_right volume t, hpre]
  simpa only [Set.iUnion_const] using volume_single_center_contraction
    (fun _ : Unit => a) (fun _ => r 0) b c (r 1)
    (fun _ => hclose)

#print axioms volume_single_center_contraction
#print axioms n2_two_balls_lens_kp_ok

end KneserPoulsenBallsDag.TwoBallsN2SphericalLensMonotoneEliminator

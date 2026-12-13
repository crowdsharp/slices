import FejesTothSausageDag.Specs
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Module
import Mathlib.Data.Fin.VecNotation

open scoped Classical

namespace FejesTothSausageDag.TwoBallsK0CapsuleSausageEliminator


open MeasureTheory Set WithLp
open scoped Pointwise InnerProductSpace

private abbrev E := EuclideanSpace ℝ (Fin 5)

private noncomputable def capsule (a b : E) : Set E :=
  segment ℝ a b + Metric.closedBall 0 1

private theorem capsule_measurable (a b : E) : MeasurableSet (capsule a b) := by
  have hs : IsCompact (segment ℝ a b) := by
    rw [segment_eq_image]
    exact isCompact_Icc.image (by fun_prop)
  exact (hs.add (isCompact_closedBall _ _)).measurableSet

private theorem mem_capsule {a b z : E} :
    z ∈ capsule a b ↔ ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧ ‖z - (a + t • (b - a))‖ ≤ 1 := by
  unfold capsule
  rw [segment_eq_image]
  constructor
  · rintro ⟨p, ⟨t, ⟨ht, ht'⟩, rfl⟩, v, hv, rfl⟩
    refine ⟨t, ht, ht', ?_⟩
    have h : (1 - t) • a + t • b = a + t • (b - a) := by module
    dsimp only
    rwa [h, add_sub_cancel_left, ← dist_zero_right]
  · rintro ⟨t, ht, ht', hz⟩
    have h : (1 - t) • a + t • b = a + t • (b - a) := by module
    refine ⟨_, ⟨t, ⟨ht, ht'⟩, rfl⟩, z - (a + t • (b - a)), ?_, ?_⟩
    · simpa only [Metric.mem_closedBall, dist_zero_right] using hz
    · dsimp only
      rw [h]
      abel

private theorem axis_align (u v : E) (h : ‖u‖ = ‖v‖) :
    ∃ e : E ≃ₗᵢ[ℝ] E, e u = v := by
  by_cases hsum : u + v = 0
  · refine ⟨LinearIsometryEquiv.neg ℝ, ?_⟩
    change -u = v
    calc
      -u = (u + v) - u := by rw [hsum, zero_sub]
      _ = v := by abel
  · refine ⟨Submodule.reflection (ℝ ∙ (u + v)), ?_⟩
    rw [Submodule.reflection_singleton_apply]
    have hsq : ‖u + v‖ ^ 2 = 2 * ⟪u + v, u⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [inner_add_left, inner_add_right, real_inner_self_eq_norm_sq, h,
        real_inner_comm u v]
      ring
    have hne : ‖u + v‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hsum)
    have hhalf : ⟪u + v, u⟫_ℝ / ‖u + v‖ ^ 2 = 1 / 2 := by
      field_simp
      linarith
    change (2 : ℕ) • (⟪u + v, u⟫_ℝ / ‖u + v‖ ^ 2) • (u + v) - u = v
    rw [hhalf, two_smul, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num, one_smul]
    abel

private theorem capsule_mono_length (a b d : E) (h : ‖d‖ ≤ ‖b - a‖) (hab : a ≠ b) :
    volume (capsule 0 d) ≤ volume (capsule a b) := by
  have hpos : 0 < ‖b - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hab.symm)
  let scale : ℝ := ‖d‖ / ‖b - a‖
  have hscale0 : 0 ≤ scale := by positivity
  have hscale1 : scale ≤ 1 := (div_le_one hpos).2 h
  have heq : ‖d‖ = ‖scale • (b - a)‖ := by
    rw [norm_smul, Real.norm_of_nonneg hscale0]
    exact (div_mul_cancel₀ _ hpos.ne').symm
  obtain ⟨e, he⟩ := axis_align d _ heq
  let F (z : E) := e z + a
  have hF : MeasurePreserving F volume volume :=
    (measurePreserving_add_right volume a).comp e.measurePreserving
  have hincl : capsule 0 d ⊆ F ⁻¹' capsule a b := by
    intro z hz
    obtain ⟨t, ht, ht', hz⟩ := mem_capsule.mp hz
    apply mem_capsule.mpr
    refine ⟨t * scale, mul_nonneg ht hscale0, (mul_le_mul ht' hscale1 hscale0 zero_le_one).trans (by norm_num), ?_⟩
    simp only [sub_zero, zero_add] at hz
    have hV : F z - (a + (t * scale) • (b - a)) = e (z - t • d) := by
      simp only [F, map_sub, map_smul, he, mul_smul]
      abel
    simpa only [hV, e.norm_map] using hz
  exact (measure_mono hincl).trans_eq (hF.measure_preimage (capsule_measurable a b).nullMeasurableSet)

private noncomputable def coordTube (pts : Fin 2 → Fin 5 → ℝ) : Set (Fin 5 → ℝ) :=
  {x | ∃ w : Fin 2 → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
    (∑ a : Fin 5, (x a - ∑ i, w i * pts i a) ^ 2) ≤ 1}

private theorem coord_tube_preimage (pts : Fin 2 → Fin 5 → ℝ) :
    coordTube pts = toLp 2 ⁻¹' capsule (toLp 2 (pts 0)) (toLp 2 (pts 1)) := by
  ext x
  change (_ : Prop) ↔ toLp 2 x ∈ capsule _ _
  rw [mem_capsule]
  have hnorm (t : ℝ) :
      ‖toLp 2 x - ((toLp 2 (pts 0) : E) + t • (toLp 2 (pts 1) - toLp 2 (pts 0)))‖ ≤ 1 ↔
        (∑ a : Fin 5, (x a - ((1 - t) * pts 0 a + t * pts 1 a)) ^ 2) ≤ 1 := by
    rw [← dist_eq_norm]
    have hd := EuclideanSpace.dist_sq_eq (toLp 2 x : E)
      ((toLp 2 (pts 0) : E) + t • (toLp 2 (pts 1) - toLp 2 (pts 0)))
    have hterms :
        (∑ a : Fin 5, ‖(toLp 2 x : E) a -
          ((toLp 2 (pts 0) : E) + t • (toLp 2 (pts 1) - toLp 2 (pts 0))) a‖ ^ 2) =
          ∑ a : Fin 5, (x a - ((1 - t) * pts 0 a + t * pts 1 a)) ^ 2 := by
      apply Finset.sum_congr rfl
      intro a _
      change ‖x a - (pts 0 a + t * (pts 1 a - pts 0 a))‖ ^ 2 = _
      rw [Real.norm_eq_abs, sq_abs]
      ring
    simp only [dist_eq_norm] at hd
    rw [hterms] at hd
    rw [← hd]
    simpa only [one_pow, dist_eq_norm] using (sq_le_sq₀ (norm_nonneg ((toLp 2 x : E) - (toLp 2 (pts 0) + t • (toLp 2 (pts 1) - toLp 2 (pts 0))))) zero_le_one).symm
  constructor
  · rintro ⟨w, hw, hsum, hbound⟩
    rw [Fin.sum_univ_two] at hsum
    have hw0 : w 0 = 1 - w 1 := by linarith
    refine ⟨w 1, hw 1, by linarith [hw 0], (hnorm _).2 ?_⟩
    simpa [Fin.sum_univ_two, hw0] using hbound
  · rintro ⟨t, ht, ht', hbound⟩
    refine ⟨![1 - t, t], ?_, ?_, ?_⟩
    · intro i
      fin_cases i <;> simp [ht, ht']
    · simp [Fin.sum_univ_two]
    · simpa [Fin.sum_univ_two] using (hnorm t).1 hbound

private theorem coord_tube_volume (pts : Fin 2 → Fin 5 → ℝ) :
    volume (coordTube pts) = volume (capsule (toLp 2 (pts 0)) (toLp 2 (pts 1))) := by
  rw [coord_tube_preimage]
  exact (PiLp.volume_preserving_toLp (Fin 5)).measure_preimage
    (capsule_measurable _ _).nullMeasurableSet

theorem k0_two_balls_5d_sausage_ok : FejesTothSausageDag.Specs.TwoBallsK0CapsuleSausageEliminatorSpec := by
  intro c hc
  dsimp only
  let s : Fin 2 → Fin 5 → ℝ := fun i a => if a = 0 then 2 * (i.val : ℝ) else 0
  change volume (coordTube s) ≤ volume (coordTube c)
  rw [coord_tube_volume, coord_tube_volume]
  have hs : toLp 2 (s 0) = (0 : E) := by ext a; simp [s]
  rw [hs]
  have hd : ‖(toLp 2 (s 1) : E)‖ = 2 := by
    rw [PiLp.norm_eq_of_L2]
    have h : (∑ a : Fin 5, ‖(s 1) a‖ ^ 2) = 4 := by
      rw [Finset.sum_eq_single 0]
      · norm_num [s]
      · intro a _ ha
        simp [s, ha]
      · simp
    rw [h, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdist : 2 ≤ dist (toLp 2 (c 1) : E) (toLp 2 (c 0)) := by
    have h := hc 1 0 (by decide)
    have hd2 := EuclideanSpace.dist_sq_eq (toLp 2 (c 1) : E) (toLp 2 (c 0))
    simp only [Real.dist_eq, sq_abs] at hd2
    apply (sq_le_sq₀ (by norm_num) dist_nonneg).mp
    norm_num
    exact hd2 ▸ h
  rw [dist_eq_norm] at hdist
  exact capsule_mono_length _ _ _ (by rwa [hd]) (by
    intro he
    rw [he, sub_self, norm_zero] at hdist
    norm_num at hdist)

end FejesTothSausageDag.TwoBallsK0CapsuleSausageEliminator

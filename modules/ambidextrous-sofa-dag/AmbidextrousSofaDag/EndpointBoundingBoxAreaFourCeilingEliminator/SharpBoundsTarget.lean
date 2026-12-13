import AmbidextrousSofaDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace AmbidextrousSofaDag.EndpointBoundingBoxAreaFourCeilingEliminator

open MeasureTheory

private noncomputable def xCoord (θ : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  Real.cos θ * p 0 - Real.sin θ * p 1

private noncomputable def yCoord (θ : ℝ) (p : Fin 2 → ℝ) : ℝ :=
  Real.sin θ * p 0 + Real.cos θ * p 1

private theorem twoStrips (S : Set (Fin 2 → ℝ)) (a b c d u v : ℝ)
    (hdet : (1 / 2 : ℝ) ≤ |a*d-b*c|)
    (hS : ∀ p ∈ S, (0 ≤ a*p 0+b*p 1+u ∧ a*p 0+b*p 1+u ≤ 1) ∧
                    (0 ≤ c*p 0+d*p 1+v ∧ c*p 0+d*p 1+v ≤ 1)) :
    volume S ≤ ENNReal.ofReal 2 := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  let L := Matrix.toLin' A
  let low : Fin 2 → ℝ := ![-u, -v]
  let high : Fin 2 → ℝ := ![1-u, 1-v]
  let B := Set.Icc low high
  have hD : A.det = a*d-b*c := Matrix.det_fin_two_of _ _ _ _
  have hDpos : 0 < |A.det| := by rw [hD]; linarith
  have hDne := abs_pos.mp hDpos
  have hL₀ (p : Fin 2 → ℝ) : L p 0 = a*p 0+b*p 1 := by
    simp [L, A, Matrix.toLin'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hL₁ (p : Fin 2 → ℝ) : L p 1 = c*p 0+d*p 1 := by
    simp [L, A, Matrix.toLin'_apply', Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hsub : S ⊆ L ⁻¹' B := by
    intro p hp
    obtain ⟨⟨h₁, h₂⟩, ⟨h₃, h₄⟩⟩ := hS p hp
    change L p ∈ Set.Icc low high
    simp only [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two, hL₀, hL₁]
    simp [low, high]
    exact ⟨⟨by linarith only [h₁], by linarith only [h₃]⟩,
      by linarith only [h₂], by linarith only [h₄]⟩
  have hB : volume B = 1 := by
    rw [Real.volume_Icc_pi, Fin.prod_univ_two]
    have hu : 1-u-(-u) = 1 := by ring
    have hv : 1-v-(-v) = 1 := by ring
    simp [low, high, hu, hv]
  have hmap := congrArg (fun μ : Measure (Fin 2 → ℝ) => μ B)
    (Real.map_matrix_volume_pi_eq_smul_volume_pi hDne)
  change (Measure.map L volume) B = (ENNReal.ofReal (|A.det⁻¹|) • volume) B at hmap
  have hm : Measurable L := (LinearMap.continuous_on_pi L).measurable
  rw [Measure.map_apply hm measurableSet_Icc, smul_apply, smul_eq_mul, hB, mul_one] at hmap
  calc
    volume S ≤ volume (L ⁻¹' B) := measure_mono hsub
    _ = ENNReal.ofReal (|A.det⁻¹|) := hmap
    _ ≤ ENNReal.ofReal 2 := by
      apply ENNReal.ofReal_le_ofReal
      rw [abs_inv, inv_eq_one_div]
      apply (div_le_iff₀ hDpos).mpr
      rw [hD]
      linarith

private theorem xStrip (S : Set (Fin 2 → ℝ)) (α β u v : ℝ)
    (h : (1/2 : ℝ) ≤ |Real.cos (β-α)|)
    (h₁ : ∀ p ∈ S, 0 ≤ yCoord α p + u ∧ yCoord α p + u ≤ 1)
    (h₂ : ∀ p ∈ S, 0 ≤ xCoord β p + v ∧ xCoord β p + v ≤ 1) :
    volume S ≤ ENNReal.ofReal 2 := by
  apply twoStrips S (Real.sin α) (Real.cos α) (Real.cos β) (-Real.sin β) u v
  · have hd : Real.sin α * (-Real.sin β) - Real.cos α * Real.cos β = -Real.cos (β-α) := by
      rw [Real.cos_sub]
      ring
    rwa [hd, abs_neg]
  · intro p hp
    exact ⟨h₁ p hp, by simpa [xCoord, sub_eq_add_neg, neg_mul] using h₂ p hp⟩

private theorem yStrip (S : Set (Fin 2 → ℝ)) (α β u v : ℝ)
    (h : (1/2 : ℝ) ≤ |Real.sin (β-α)|)
    (h₁ : ∀ p ∈ S, 0 ≤ yCoord α p + u ∧ yCoord α p + u ≤ 1)
    (h₂ : ∀ p ∈ S, 0 ≤ yCoord β p + v ∧ yCoord β p + v ≤ 1) :
    volume S ≤ ENNReal.ofReal 2 := by
  apply twoStrips S (Real.sin α) (Real.cos α) (Real.sin β) (Real.cos β) u v
  · have hd : Real.sin α * Real.cos β - Real.cos α * Real.sin β = -Real.sin (β-α) := by
      rw [Real.sin_sub]
      ring
    rwa [hd, abs_neg]
  · exact fun p hp => ⟨h₁ p hp, h₂ p hp⟩

private theorem cosineLarge (θ : ℝ) (h : |Real.sin θ| ≤ (1/2 : ℝ)) :
    (1/2 : ℝ) ≤ |Real.cos θ| := by
  by_contra! hb
  have hs : (Real.sin θ)^2 ≤ (1/2 : ℝ)^2 :=
    sq_le_sq.mpr (by simpa using h)
  have hc : (Real.cos θ)^2 < (1/2 : ℝ)^2 :=
    sq_lt_sq.mpr (by simpa using hb)
  nlinarith only [Real.sin_sq_add_cos_sq θ, hs, hc]
theorem sofa_endpoint_area4_ceiling_ok : AmbidextrousSofaDag.Specs.EndpointBoundingBoxAreaFourCeilingEliminatorSpec := by
  dsimp only [Specs.EndpointBoundingBoxAreaFourCeilingEliminatorSpec]
  intro S _ _
  rintro ⟨θ, tx, ty, hθ, _, _, hStart, hEnd, hMotion⟩
  let f (t : ℝ) := |Real.sin (θ t - θ 0)|
  have fcont : Continuous f := (Real.continuous_sin.comp (hθ.sub continuous_const)).abs
  have fzero : f 0 = 0 := by simp [f]
  have hstart (p : Fin 2 → ℝ) (hp : p ∈ S) :
      0 ≤ yCoord (θ 0) p + ty 0 ∧ yCoord (θ 0) p + ty 0 ≤ 1 := (hStart p hp).2
  have hBound : volume S ≤ ENNReal.ofReal 4 := by
    by_cases hend : (1/2 : ℝ) ≤ f 1
    · have hValues : (1/2 : ℝ) ∈ Set.Icc (f 0) (f 1) := ⟨by rw [fzero]; norm_num, hend⟩
      obtain ⟨t, ht, htval⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1)
        fcont.continuousOn hValues
      have hsin : (1/2 : ℝ) ≤ |Real.sin (θ t - θ 0)| := le_of_eq htval.symm
      have hcos : (1/2 : ℝ) ≤ |Real.cos (θ t - θ 0)| := cosineLarge (θ t - θ 0) (le_of_eq htval)
      let SX := {p ∈ S | 0 ≤ xCoord (θ t) p + tx t ∧ xCoord (θ t) p + tx t ≤ 1}
      let SY := {p ∈ S | 0 ≤ yCoord (θ t) p + ty t ∧ yCoord (θ t) p + ty t ≤ 1}
      have hsub : S ⊆ SX ∪ SY := by
        intro p hp
        have h := hMotion t ht p hp
        simp only [Set.mem_setOf_eq, ite_eq_left rfl, show (1 : Fin 2) ≠ 0 by decide,
          ite_false] at h
        rcases h with h | h
        · exact Or.inr ⟨hp, h.2.1, h.2.2⟩
        · exact Or.inl ⟨hp, h.1, h.2.1⟩
      have hX := xStrip SX (θ 0) (θ t) (ty 0) (tx t) hcos
        (fun p hp => hstart p hp.1) (fun p hp => hp.2)
      have hY := yStrip SY (θ 0) (θ t) (ty 0) (ty t) hsin
        (fun p hp => hstart p hp.1) (fun p hp => hp.2)
      calc
        volume S ≤ volume (SX ∪ SY) := measure_mono hsub
        _ ≤ volume SX + volume SY := measure_union_le _ _
        _ ≤ ENNReal.ofReal 2 + ENNReal.ofReal 2 := add_le_add hX hY
        _ = ENNReal.ofReal 4 := by rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    · have hcos : (1/2 : ℝ) ≤ |Real.cos (θ 1 - θ 0)| := cosineLarge _ (le_of_not_ge hend)
      have hX := xStrip S (θ 0) (θ 1) (ty 0) (tx 1) hcos hstart
        (fun p hp => ⟨(hEnd p hp).1, (hEnd p hp).2.1⟩)
      exact hX.trans (ENNReal.ofReal_le_ofReal (by norm_num))
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
    (hBound.trans (ENNReal.ofReal_le_ofReal (by norm_num)))

end AmbidextrousSofaDag.EndpointBoundingBoxAreaFourCeilingEliminator

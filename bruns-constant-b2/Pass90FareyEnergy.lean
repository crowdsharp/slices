import Pass90LocalFourier
import TwinBrunSieve.FareyKernelGeometry

namespace TwinBrunSieve.Certificate90Fourier
open MeasureTheory Set
open scoped BigOperators
local notation "𝕋" => AddCircle (1 : ℝ)
local notation "torusHaar" => AddCircle.haarAddCircle (T := 1)

private theorem shift_ball_integral (f : 𝕋 → ℝ) (a : 𝕋) (r : ℝ) :
    (∫ x in Metric.ball 0 r, f (a+x) ∂torusHaar) = ∫ x in Metric.ball a r, f x ∂torusHaar := by
  classical
  rw [← integral_indicator measurableSet_ball,← integral_indicator measurableSet_ball]
  rw [← integral_add_left_eq_self (μ := torusHaar) ((Metric.ball a r).indicator f) a]
  apply integral_congr_ae
  filter_upwards with x
  have h : a+x ∈ Metric.ball a r ↔ x ∈ Metric.ball 0 r := by
    simp only [Metric.mem_ball,dist_eq_norm,add_sub_cancel_left,sub_zero]
  by_cases hx : x ∈ Metric.ball 0 r
  · rw [Set.indicator_of_mem hx,Set.indicator_of_mem (h.mpr hx)]
  · rw [Set.indicator_of_not_mem hx,Set.indicator_of_not_mem (mt h.mp hx)]

/-- The disjoint primitive Farey arcs charge the origin with the exact five-rough weights. -/
theorem weighted_farey_energy {Q : ℝ} (hQ : 1 ≤ Q) (s : Finset ℤ)
    (hs : ∀ n∈s, modSixSifted Q n) :
    (∑ j : fiveRoughModuli Q, (fiveRoughSieve j.val : ℝ) *
      ∫ x in Metric.ball (0 : 𝕋) (fareyRadiusStar Q j.val),
        ‖sieveFourierPolynomial s (fun _ => 1) x‖^2 ∂torusHaar) ≤ s.card := by
  classical
  let M := fiveRoughModuli Q
  letI : ∀ j : M, NeZero j.val := fun j => ⟨(mem_fiveRoughModuli.mp j.property).2.2.1.ne_zero⟩
  let U (j : M) := Finset.univ.filter (fun a : ZMod j.val => IsUnit a)
  let B (j : M) (a : ZMod j.val) := Metric.ball (ZMod.toAddCircle a) (fareyRadiusStar Q j.val)
  let D (j : M) := ⋃ a ∈ U j, B j a
  let f (x : 𝕋) := ‖sieveFourierPolynomial s (fun _ => 1) x‖^2
  have hf : Continuous f := (sieveFourierPolynomial s _).continuous.norm.pow 2
  have hi : Integrable f torusHaar := hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
  have hcut (j : M) := fiveRoughModuli_le_cutoff (by linarith : 0≤Q) j.property
  have hm (j : M) : MeasurableSet (D j) := (U j).measurableSet_biUnion fun a _ => measurableSet_ball
  have hcross : Pairwise (fun j k : M => Disjoint (D j) (D k)) := by
    intro j k hjk
    simp only [D,disjoint_iUnion_left,disjoint_iUnion_right]
    intro b hb a ha
    exact cross_modulus_primitive_farey_disjoint (hcut j) (hcut k) (fun h => hjk (Subtype.ext h))
      a b (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
  have hone (j : M) : (fiveRoughSieve j.val : ℝ) *
      (∫ x in Metric.ball (0 : 𝕋) (fareyRadiusStar Q j.val), f x ∂torusHaar) ≤ ∫ x in D j, f x ∂torusHaar := by
    rw [integral_finset_biUnion (U j) (s:=B j) (fun _ _ => measurableSet_ball)
      (fun a _ b _ hab => same_modulus_farey_disjoint (hcut j) a b hab) (fun _ _ => hi.integrableOn)]
    let R := Metric.ball (0 : 𝕋) (fareyRadiusStar Q j.val)
    have ht (a : ZMod j.val) : IntegrableOn (fun x => f (ZMod.toAddCircle a + x)) R torusHaar :=
      ((hf.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    calc
      _ = ∫ x in R, (fiveRoughSieve j.val:ℝ)*f x ∂torusHaar := (integral_const_mul _ _).symm
      _ ≤ ∫ x in R, ∑ a ∈ U j, f (ZMod.toAddCircle a+x) ∂torusHaar := by
        apply integral_mono_of_nonneg
        · exact Filter.Eventually.of_forall fun x => mul_nonneg (fiveRoughSieve_positive_on_moduli j.property).le (sq_nonneg _)
        · exact integrable_finset_sum _ fun a _ => ht a
        · exact Filter.Eventually.of_forall fun x => five_rough_translated_energy hQ j.property s hs x
      _ = _ := by
        rw [integral_finset_sum _ fun a _ => ht a]
        exact Finset.sum_congr rfl fun a _ => shift_ball_integral f _ _
  calc
    _ ≤ ∑ j : M, ∫ x in D j, f x ∂torusHaar := Finset.sum_le_sum fun j _ => hone j
    _ = ∫ x in ⋃ j : M, D j, f x ∂torusHaar := (integral_fintype_iUnion hm hcross (fun _ => hi.integrableOn)).symm
    _ ≤ ∫ x, f x ∂torusHaar := setIntegral_le_integral hi (Filter.Eventually.of_forall fun x => sq_nonneg _)
    _ = _ := by
      simpa only [f,sieveFourierPolynomial_apply,norm_one,one_pow,Finset.sum_const, nsmul_eq_mul,mul_one]
        using sieveFourierPolynomial_parseval s (fun _ => (1:ℂ))

end TwinBrunSieve.Certificate90Fourier

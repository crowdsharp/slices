import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Explicit Gallagher–Sobolev L¹ inequality for δ-separated points in [a, b]. -/
def gallagher_sobolev_spec : Prop :=
  ∀ (f : ℝ → ℂ) (a b δ : ℝ) (pts : Finset ℝ),
    0 < δ → a + δ / 2 ≤ b - δ / 2 →
    ContDiffOn ℝ 1 f (Set.Icc a b) →
    (∀ t ∈ pts, a + δ / 2 ≤ t ∧ t ≤ b - δ / 2) →
    (∀ s ∈ pts, ∀ t ∈ pts, s ≠ t → δ ≤ |s - t|) →
    (∑ t ∈ pts, ‖f t‖) ≤
      (1 / δ) * (∫ t in Set.Icc a b, ‖f t‖) + (1 / 2) * (∫ t in Set.Icc a b, ‖deriv f t‖)

open Set MeasureTheory

set_option maxHeartbeats 800000 in
theorem target_lemma : gallagher_sobolev_spec := by
  classical
  intro f a b δ pts hδ hab hf loc sep
  have hab' : a<b := by linarith
  let g (t : ℝ) := ‖deriv f t‖
  let z (t : ℝ) := ‖f t‖
  have iz : IntegrableOn z (Icc a b) := hf.continuousOn.norm.integrableOn_compact isCompact_Icc
  have ig : IntegrableOn g (Icc a b) := by
    have hc := (hf.derivWithin (m:=0) (uniqueDiffOn_Icc hab') (by simp)).continuousOn.norm
    have hi := hc.integrableOn_compact (μ:=volume) isCompact_Icc
    apply hi.congr
    rw [Measure.restrict_congr_set (Ioo_ae_eq_Icc (μ:=volume) (a:=a) (b:=b)).symm]
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
    simp [g,derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  let arc (t : ℝ) := Ioc (t-δ/2) (t+δ/2)
  have subset (t) (ht : t∈pts) : arc t ⊆ Icc a b := by
    have hh := loc t ht
    intro y hy
    obtain ⟨hl,hu⟩ := hy
    exact ⟨by linarith [hh.1],by linarith [hh.2]⟩
  have per (t) (ht : t∈pts) : δ*z t ≤ (∫ u in arc t,z u)+(δ/2)*(∫ u in arc t,g u) := by
    obtain ⟨hl,hu⟩ := loc t ht
    have half (c d : ℝ) (hc : a≤c) (hd : d≤b) (hct : c≤t) (htd : t≤d) (hlen : d-c=δ/2) :
        (δ/2)*z t ≤ (∫ u in Ioc c d,z u) + (δ/2)*(∫ u in Ioc c d,g u) := by
      have hcd := hct.trans htd
      have inc : Ioc c d ⊆ Icc a b := fun _ hy => ⟨hc.trans hy.1.le,hy.2.trans hd⟩
      have diff (r s : ℝ) (hcr : c≤r) (hrs : r≤s) (hsd : s≤d) : ‖f s-f r‖ ≤ ∫ u in Ioc c d,g u := by
        have hsub := Icc_subset_Icc (hc.trans hcr) (hsd.trans hd)
        rw [← intervalIntegral.integral_deriv_of_contDiffOn_Icc (hf.mono hsub) hrs]
        have hm := intervalIntegral.norm_integral_le_integral_norm_uIoc (f:=deriv f) (a:=r) (b:=s) (μ:=volume)
        rw [uIoc_of_le hrs] at hm
        exact hm.trans (setIntegral_mono_set (ig.mono_set inc) (ae_of_all _ (fun _ => norm_nonneg _)) (ae_of_all _ (fun _ hx => Ioc_subset_Ioc hcr hsd hx)))
      have point (u : ℝ) (hy : u∈Ioc c d) : z t ≤ z u + ∫ y in Ioc c d,g y := by
        have hdif : ‖f t-f u‖ ≤ ∫ y in Ioc c d,g y := by
          rcases le_total u t with h|h
          · exact diff u t hy.1.le h htd
          · rw [norm_sub_rev]; exact diff t u hct h hy.2
        have hh := norm_sub_norm_le (f t) (f u)
        dsimp [z]; linarith
      let V := ∫ y in Ioc c d,g y
      have vol (r : ℝ) : (∫ _x in Ioc c d,r) = (δ/2)*r := by
        rw [setIntegral_const,Real.volume_real_Ioc_of_le hcd,hlen,smul_eq_mul]
      have estimate := setIntegral_mono_on (f:=fun _ => z t) (g:=fun u => z u+V)
        (integrableOn_const (hs:=measure_Ioc_lt_top.ne)) ((iz.mono_set inc).add (integrableOn_const (hs:=measure_Ioc_lt_top.ne))) measurableSet_Ioc point
      rw [vol,integral_add (iz.mono_set inc) (integrableOn_const (hs:=measure_Ioc_lt_top.ne) (C:=V)),vol] at estimate
      exact estimate
    have left := half (t-δ/2) t (by linarith) (by linarith) (by linarith) le_rfl (by ring)
    have right := half t (t+δ/2) (by linarith) (by linarith) le_rfl (by linarith) (by ring)
    have join (F : ℝ → ℝ) (hF : IntegrableOn F (Icc a b)) :
        (∫ x in arc t,F x) = (∫ x in Ioc (t-δ/2) t,F x)+(∫ x in Ioc t (t+δ/2),F x) := by
      have Hl : t-δ/2 ≤ t := by linarith
      have Hr : t ≤ t+δ/2 := by linarith
      have sub := subset t ht
      change (∫ x in Ioc (t-δ/2) (t+δ/2), F x) = _
      rw [← intervalIntegral.integral_of_le (Hl.trans Hr),← intervalIntegral.integral_of_le Hl,← intervalIntegral.integral_of_le Hr]
      apply Eq.symm
      apply intervalIntegral.integral_add_adjacent_intervals
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Hl).mpr (hF.mono_set ((Ioc_subset_Ioc le_rfl Hr).trans sub))
      · exact (intervalIntegrable_iff_integrableOn_Ioc_of_le Hr).mpr (hF.mono_set ((Ioc_subset_Ioc Hl le_rfl).trans sub))
    rw [join z iz,join g ig]; linarith
  have disj : (pts:Set ℝ).PairwiseDisjoint arc := by
    intro s hs t ht hne
    change Disjoint (arc s) (arc t)
    rw [Set.disjoint_left]
    rintro u ⟨h1,h2⟩ ⟨h3,h4⟩
    exact (not_lt_of_ge (sep s hs t ht hne)) (abs_lt.mpr ⟨by linarith,by linarith⟩)
  have total (F : ℝ → ℝ) (hF : IntegrableOn F (Icc a b)) (pos : ∀ y,0≤F y) :
      (∑ t∈pts,∫ y in arc t,F y) ≤ ∫ y in Icc a b,F y := by
    rw [← integral_biUnion_finset pts (fun _ _ => measurableSet_Ioc) disj (fun t ht => hF.mono_set (subset t ht))]
    exact setIntegral_mono_set hF (ae_of_all _ pos) (ae_of_all _ (fun _ hx => (iUnion₂_subset (fun t ht => subset t ht)) hx))
  have hh := Finset.sum_le_sum (s:=pts) (fun t ht => per t ht)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum] at hh
  have hsum := hh.trans (add_le_add (total z iz (fun _ => norm_nonneg _)) (mul_le_mul_of_nonneg_left (total g ig (fun _ => norm_nonneg _)) (by linarith)))
  change (∑ t∈pts,z t) ≤ (1/δ)*(∫ t in Icc a b,z t)+(1/2)*(∫ t in Icc a b,g t)
  apply le_of_mul_le_mul_left _ hδ
  calc
    _ ≤ _ := hsum
    _ = _ := by field_simp <;> ring


end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

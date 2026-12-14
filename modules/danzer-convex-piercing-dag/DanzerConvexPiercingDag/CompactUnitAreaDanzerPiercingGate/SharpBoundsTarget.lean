import DanzerConvexPiercingDag.Specs
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Basic

open scoped Classical

namespace DanzerConvexPiercingDag.CompactUnitAreaDanzerPiercingGate


open scoped Pointwise

private lemma compact_cut_with_half_area (K : Set (ℝ × ℝ))
    (hclosed : IsClosed K) (hconv : Convex ℝ K)
    (hvol : ENNReal.ofReal 1 ≤ MeasureTheory.volume K) :
    ∃ L ⊆ K, IsCompact L ∧ Convex ℝ L ∧ ENNReal.ofReal (1/2 : ℝ) ≤ MeasureTheory.volume L := by
  let E (n : ℕ) := K ∩ Metric.closedBall (0 : ℝ × ℝ) (n : ℝ)
  have hmono : Monotone E := by
    intro a b hab
    exact Set.inter_subset_inter_right K (Metric.closedBall_subset_closedBall (by exact_mod_cast hab))
  have hUnion : (⋃ n, E n) = K := by
    ext x
    constructor
    · intro hx
      obtain ⟨n, hx⟩ := Set.mem_iUnion.mp hx
      exact hx.1
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_ge (dist x (0 : ℝ × ℝ))
      exact Set.mem_iUnion.mpr ⟨n, hx, Metric.mem_closedBall.mpr hn⟩
  have hLarge : ∃ n, ENNReal.ofReal (1/2 : ℝ) ≤ MeasureTheory.volume (E n) := by
    by_contra! h
    have hu := hmono.measure_iUnion (μ := MeasureTheory.volume)
    rw [hUnion] at hu
    have hle : MeasureTheory.volume K ≤ ENNReal.ofReal (1/2 : ℝ) :=
      hu.le.trans (iSup_le (fun n => (h n).le))
    have hlt : ENNReal.ofReal (1/2 : ℝ) < ENNReal.ofReal 1 := by
      exact ENNReal.ofReal_lt_ofReal_iff'.mpr ⟨by norm_num, by norm_num⟩
    exact (not_le_of_gt hlt) (hvol.trans hle)
  obtain ⟨n, hn⟩ := hLarge
  exact ⟨E n, Set.inter_subset_left, (isCompact_closedBall _ _).inter_left hclosed,
    hconv.inter (convex_closedBall _ _), hn⟩

theorem compact_danzer_piercing_gate_ok : DanzerConvexPiercingDag.Specs.CompactUnitAreaDanzerPiercingGateSpec := by

  rintro ⟨D, C, hC, hdensity, hpierce⟩
  let g (x : ℝ × ℝ) := (1/2 : ℝ) • x
  have hg : Function.Injective g := by
    exact smul_right_injective _ (by norm_num : (1/2 : ℝ) ≠ 0)
  have hscale (x : ℝ × ℝ) : g ((2 : ℝ) • x) = x := by
    simp [g, smul_smul]
  have hball (x : ℝ × ℝ) (R : ℝ) :
      g x ∈ Metric.closedBall (0 : ℝ × ℝ) R ↔
        x ∈ Metric.closedBall (0 : ℝ × ℝ) (2*R) := by
    simp only [Metric.mem_closedBall, dist_zero_right, g, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by norm_num : 0 ≤ (1/2 : ℝ))]
    constructor <;> intro h <;> linarith
  refine ⟨g '' D, 4*C, by positivity, ?_, ?_⟩
  · intro R hR
    have hsets : g '' D ∩ Metric.closedBall (0 : ℝ × ℝ) R =
        g '' (D ∩ Metric.closedBall (0 : ℝ × ℝ) (2*R)) := by
      ext x
      constructor
      · rintro ⟨⟨y, hy, rfl⟩, hb⟩
        exact ⟨y, ⟨hy, (hball y R).mp hb⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hb⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, (hball y R).mpr hb⟩
    obtain ⟨hfin, hcard⟩ := hdensity (2*R) (by linarith)
    rw [hsets, Set.ncard_image_of_injective _ hg]
    exact ⟨hfin.image g, hcard.trans_eq (by ring)⟩
  · intro K hclosed hconv hvol
    obtain ⟨L, hLK, hcompact, hconvL, hvolL⟩ := compact_cut_with_half_area K hclosed hconv hvol
    have hcompact' : IsCompact ((2 : ℝ) • L) :=
      hcompact.image (continuous_id.const_smul (2 : ℝ))
    have _haar : (MeasureTheory.volume : MeasureTheory.Measure (ℝ × ℝ)).IsAddHaarMeasure := by
      rw [MeasureTheory.Measure.volume_eq_prod ℝ ℝ]
      infer_instance
    have hvol' : ENNReal.ofReal 1 ≤ MeasureTheory.volume ((2 : ℝ) • L) := by
      rw [MeasureTheory.Measure.addHaar_smul_of_nonneg MeasureTheory.volume
        (by norm_num : 0 ≤ (2 : ℝ)), Module.finrank_prod, Module.finrank_self]
      calc
        ENNReal.ofReal 1 ≤ ENNReal.ofReal ((2 : ℝ) ^ (1+1 : ℕ)) * ENNReal.ofReal (1/2 : ℝ) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          exact ENNReal.ofReal_le_ofReal (by norm_num)
        _ ≤ _ := mul_le_mul_right hvolL _
    obtain ⟨x, hxD, hxL⟩ := hpierce ((2 : ℝ) • L) hcompact' (hconvL.smul 2) hvol'
    obtain ⟨y, hy, rfl⟩ := hxL
    refine ⟨y, ?_, hLK hy⟩
    exact ⟨(2 : ℝ) • y, hxD, hscale y⟩


end DanzerConvexPiercingDag.CompactUnitAreaDanzerPiercingGate

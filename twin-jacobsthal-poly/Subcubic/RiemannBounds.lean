import Mathlib.MeasureTheory.Integral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Oppermann.Window1Constants

/-! Finite, directional Riemann bounds, including strictness. No limiting
argument or numerical quadrature is accepted as an input. -/
namespace Subcubic
open scoped BigOperators
open MeasureTheory Set

theorem increasing_integral_cell {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hm : StrictMonoOn f (Icc a b)) :
    (b-a)*f a < (∫ t in a..b, f t) ∧
    (∫ t in a..b, f t) < (b-a)*f b := by
  constructor
  · have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab (continuousOn_const (c := f a)) hc
      (fun t ht => (hm ⟨le_rfl, hab.le⟩ ⟨ht.1.le, ht.2⟩ ht.1).le)
      ⟨b, ⟨hab.le, le_rfl⟩, hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab⟩
    simpa using h
  · have h := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      hab hc (continuousOn_const (c := f b))
      (fun t ht => hm.monotoneOn ⟨ht.1.le, ht.2⟩ ⟨hab.le, le_rfl⟩ ht.2)
      ⟨a, ⟨le_rfl, hab.le⟩, hm ⟨le_rfl, hab.le⟩ ⟨hab.le, le_rfl⟩ hab⟩
    simpa using h

theorem decreasing_integral_cell {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Icc a b)) (hm : StrictAntiOn f (Icc a b)) :
    (b-a)*f b < (∫ t in a..b, f t) ∧
    (∫ t in a..b, f t) < (b-a)*f a := by
  have hh := increasing_integral_cell hab hc.neg hm.neg
  simp only [intervalIntegral.integral_neg, mul_neg, neg_lt_neg_iff] at hh
  exact ⟨hh.2, hh.1⟩

theorem partition_strict_enclosure {f : ℝ → ℝ} {a : ℕ → ℝ} {n : ℕ}
    {L R : ℕ → ℝ} (hn : 0 < n)
    (hi : ∀ j < n, IntervalIntegrable f volume (a j) (a (j+1)))
    (hL : ∀ j < n, L j < ∫ t in a j..a (j+1), f t)
    (hR : ∀ j < n, (∫ t in a j..a (j+1), f t) < R j) :
    (∑ j ∈ Finset.range n, L j) < (∫ t in (a 0)..(a n), f t) ∧
    (∫ t in (a 0)..(a n), f t) < ∑ j ∈ Finset.range n, R j := by
  rw [← intervalIntegral.sum_integral_adjacent_intervals hi]
  exact ⟨Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
      (fun j hj => hL j (Finset.mem_range.mp hj)),
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hn.ne')
      (fun j hj => hR j (Finset.mem_range.mp hj))⟩

def gridPoint (a δ : ℝ) (j : ℕ) : ℝ := a+j*δ

theorem gridPoint_cell_mem {a δ : ℝ} {n j : ℕ} (hδ : 0 ≤ δ) (hj : j < n)
    {t : ℝ} (ht : t ∈ Icc (gridPoint a δ j) (gridPoint a δ (j+1))) :
    t ∈ Icc a (gridPoint a δ n) := by
  have hjn : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
  have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg j
  dsimp [gridPoint] at *
  push_cast at ht
  rcases ht with ⟨ht1, ht2⟩
  constructor <;> nlinarith

theorem increasing_grid_enclosure {f : ℝ → ℝ} {a δ : ℝ} {n : ℕ}
    (hn : 0 < n) (hδ : 0 < δ)
    (hc : ContinuousOn f (Icc a (gridPoint a δ n)))
    (hm : StrictMonoOn f (Icc a (gridPoint a δ n))) :
    (∑ j ∈ Finset.range n, δ*f (gridPoint a δ j)) <
      (∫ t in a..gridPoint a δ n, f t) ∧
    (∫ t in a..gridPoint a δ n, f t) <
      ∑ j ∈ Finset.range n, δ*f (gridPoint a δ (j+1)) := by
  have hs (j : ℕ) (hj : j < n) :
      Icc (gridPoint a δ j) (gridPoint a δ (j+1)) ⊆ Icc a (gridPoint a δ n) :=
    fun _ ht => gridPoint_cell_mem hδ.le hj ht
  have hd (j : ℕ) : gridPoint a δ (j+1)-gridPoint a δ j = δ := by
    simp [gridPoint]; ring
  have hlt (j : ℕ) : gridPoint a δ j < gridPoint a δ (j+1) := by
    linarith [hd j]
  have hb (j : ℕ) (hj : j < n) :=
    increasing_integral_cell (hlt j) (hc.mono (hs j hj)) (hm.mono (hs j hj))
  have hh := partition_strict_enclosure hn
    (fun j hj => (hc.mono (hs j hj)).intervalIntegrable_of_Icc (hlt j).le)
    (fun j hj => (hd j ▸ (hb j hj).1))
    (fun j hj => (hd j ▸ (hb j hj).2))
  simpa [gridPoint] using hh

theorem decreasing_grid_enclosure {f : ℝ → ℝ} {a δ : ℝ} {n : ℕ}
    (hn : 0 < n) (hδ : 0 < δ)
    (hc : ContinuousOn f (Icc a (gridPoint a δ n)))
    (hm : StrictAntiOn f (Icc a (gridPoint a δ n))) :
    (∑ j ∈ Finset.range n, δ*f (gridPoint a δ (j+1))) <
      (∫ t in a..gridPoint a δ n, f t) ∧
    (∫ t in a..gridPoint a δ n, f t) <
      ∑ j ∈ Finset.range n, δ*f (gridPoint a δ j) := by
  have hh := increasing_grid_enclosure hn hδ hc.neg hm.neg
  simp only [mul_neg, Finset.sum_neg_distrib, intervalIntegral.integral_neg,
    neg_lt_neg_iff] at hh
  exact ⟨hh.2, hh.1⟩

end Subcubic

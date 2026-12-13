import LebesgueDiameterCoverDag.Specs
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Data.Finset.Max

open scoped Classical

namespace LebesgueDiameterCoverDag.UnitSquareAreaOneTranslationCoverWitness


theorem unit_sq_lebesgue_cover_ok : LebesgueDiameterCoverDag.Specs.UnitSquareAreaOneTranslationCoverWitnessSpec := by
  classical
  let K : Set (Fin 2 → ℝ) := Set.Icc 0 1
  have hVol : MeasureTheory.volume K = 1 := by simp [K, Real.volume_Icc_pi]
  refine ⟨K, convex_Icc _ _, by simp [hVol], by simp [hVol], ?_⟩
  intro m S hS
  have hMin (c : Fin 2) : ∃ i : Fin (m + 1), ∀ j, S i c ≤ S j c := by
    obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ (fun i => S i c) Finset.univ_nonempty
    exact ⟨i, fun j => hi j (Finset.mem_univ j)⟩
  choose i hi using hMin
  refine ⟨-S (i 0) 0, -S (i 1) 1, fun j => ?_⟩
  have hb (c : Fin 2) : S j c - S (i c) c ≤ 1 := by
    fin_cases c
    · change S j 0 - S (i 0) 0 ≤ 1
      have h := hS j (i 0)
      nlinarith [sq_nonneg (S j 1 - S (i 0) 1)]
    · change S j 1 - S (i 1) 1 ≤ 1
      have h := hS j (i 1)
      nlinarith [sq_nonneg (S j 0 - S (i 1) 0)]
  change (∀ c, 0 ≤ _) ∧ (∀ c, _ ≤ 1)
  constructor <;> intro c <;> fin_cases c
  · simpa [sub_eq_add_neg] using sub_nonneg.mpr (hi 0 j)
  · simpa [sub_eq_add_neg] using sub_nonneg.mpr (hi 1 j)
  · simpa [sub_eq_add_neg] using hb 0
  · simpa [sub_eq_add_neg] using hb 1

end LebesgueDiameterCoverDag.UnitSquareAreaOneTranslationCoverWitness

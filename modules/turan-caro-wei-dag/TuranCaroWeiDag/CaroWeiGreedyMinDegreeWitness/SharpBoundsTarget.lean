import TuranCaroWeiDag.Specs
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open scoped Classical

namespace TuranCaroWeiDag.CaroWeiGreedyMinDegreeWitness

-- Proof from CrowdSharp record #4826, rechecked against the locked module specification.
set_option maxHeartbeats 400000 in
theorem caro_wei_greedy_ok : TuranCaroWeiDag.Specs.CaroWeiGreedyMinDegreeWitnessSpec := by
  classical
  intro n adj hloop hsym
  let deg (u : Fin n) := (Finset.univ.filter fun v : Fin n => adj u v = true).card
  let w (u : Fin n) : ℝ := 1 / ((deg u : ℝ) + 1)
  have select (s : Finset (Fin n)) : ∃ I : Finset (Fin n), I ⊆ s ∧
      (∀ u ∈ I, ∀ v ∈ I, adj u v = false) ∧ (∑ u ∈ s, w u) ≤ (I.card : ℝ) := by
    induction s using Finset.strongInductionOn with
    | _ s ih =>
      by_cases hs : s.Nonempty
      · obtain ⟨v, hvs, hvmin⟩ := Finset.exists_min_image s deg hs
        let hood := s.filter (fun u => u = v ∨ adj v u = true)
        have hhood : hood ⊆ s := Finset.filter_subset _ _
        have hvhood : v ∈ hood := Finset.mem_filter.mpr ⟨hvs, Or.inl rfl⟩
        obtain ⟨I, hI, hind, hwI⟩ := ih (s \ hood) (Finset.sdiff_ssubset hhood ⟨v, hvhood⟩)
        have hvI : v ∉ I := fun h => (Finset.mem_sdiff.mp (hI h)).2 hvhood
        have hcross (u : Fin n) (hu : u ∈ I) : adj v u = false := by
          obtain ⟨hus, hun⟩ := Finset.mem_sdiff.mp (hI hu)
          cases ha : adj v u with
          | false => rfl
          | true => exact False.elim (hun (Finset.mem_filter.mpr ⟨hus, Or.inr ha⟩))
        have hcard : hood.card ≤ deg v + 1 := by
          let nbrs := Finset.univ.filter (fun u : Fin n => adj v u = true)
          have hsub : hood ⊆ insert v nbrs := by
            intro u hu
            rcases (Finset.mem_filter.mp hu).2 with rfl | ha
            · exact Finset.mem_insert_self _ _
            · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)
          exact (Finset.card_le_card hsub).trans (Finset.card_insert_le v nbrs)
        have hden : (0 : ℝ) < (deg v : ℝ) + 1 := by positivity
        have hw_nonneg : 0 ≤ w v := div_nonneg (by norm_num) hden.le
        have hwhood : (∑ u ∈ hood, w u) ≤ 1 := calc
          _ ≤ ∑ _u ∈ hood, w v := by
            apply Finset.sum_le_sum
            intro u hu
            have hreal : (deg v : ℝ) ≤ (deg u : ℝ) := by exact_mod_cast hvmin u (hhood hu)
            exact one_div_le_one_div_of_le hden (by linarith only [hreal])
          _ = (hood.card : ℝ) * w v := by simp only [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((deg v : ℝ) + 1) * w v := by
            apply mul_le_mul_of_nonneg_right _ hw_nonneg
            exact_mod_cast hcard
          _ = 1 := by simp only [w, one_div, mul_inv_cancel₀ hden.ne']
        refine ⟨insert v I, ?_, ?_, ?_⟩
        · intro u hu
          rcases Finset.mem_insert.mp hu with rfl | hu
          · exact hvs
          · exact (Finset.mem_sdiff.mp (hI hu)).1
        · intro u hu x hx
          rcases Finset.mem_insert.mp hu with huv | huI
          · rcases Finset.mem_insert.mp hx with hxv | hxI
            · rw [huv, hxv]
              exact hloop v
            · rw [huv]
              exact hcross x hxI
          · rcases Finset.mem_insert.mp hx with hxv | hxI
            · rw [hxv]
              exact (hsym u v).trans (hcross u huI)
            · exact hind u huI x hxI
        · have hsplit := Finset.sum_sdiff (f := w) hhood
          rw [Finset.card_insert_of_notMem hvI, Nat.cast_add, Nat.cast_one]
          linarith only [hsplit, hwhood, hwI]
      · have hempty := Finset.not_nonempty_iff_eq_empty.mp hs
        subst s
        exact ⟨∅, Finset.Subset.rfl, by simp, by simp⟩
  obtain ⟨I, _, hind, hw⟩ := select Finset.univ
  exact ⟨I, hind, hw⟩

end TuranCaroWeiDag.CaroWeiGreedyMinDegreeWitness

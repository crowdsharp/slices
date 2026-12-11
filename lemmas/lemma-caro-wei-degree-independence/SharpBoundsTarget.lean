import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_caro_wei_degree_independence/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Caro–Wei Degree-Sum Independent Set Lower Bound α(G) ≥ ∑ 1/(d(v) + 1) (`lemma-caro-wei-degree-independence`): Standalone Caro–Wei (1979/1981) theorem lower-bounding independence number via vertex degrees. -/
def lemma_caro_wei_degree_independence_spec : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    ∃ I : Finset (Fin n),
      (∀ u ∈ I, ∀ v ∈ I, adj u v = false) ∧
      (∑ u : Fin n, (1 : ℝ) / (((Finset.univ.filter (fun v : Fin n => adj u v = true)).card : ℝ) + 1)) ≤ (I.card : ℝ)

theorem target_lemma : lemma_caro_wei_degree_independence_spec := by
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
          have hvnot : v ∉ nbrs := by
            intro h
            have bad := (Finset.mem_filter.mp h).2
            rw [hloop] at bad
            contradiction
          simpa only [Finset.card_insert_of_notMem hvnot] using Finset.card_le_card hsub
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

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

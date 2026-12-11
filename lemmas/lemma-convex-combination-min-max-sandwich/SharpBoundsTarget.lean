/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_convex_combination_min_max_sandwich/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Simplex Convex-Combination Min–Max Witness Existence Lemma (`lemma-convex-combination-min-max-sandwich`): Every probability distribution w on a non-empty finite set Fin m has an index i at or below the expectation and an index k at or above it. -/
def lemma_convex_combination_min_max_sandwich_spec : Prop :=
  ∀ (m : ℕ) (w v : Fin m → ℝ),
    1 ≤ m → (∀ i : Fin m, 0 ≤ w i) → (∑ i : Fin m, w i = 1) →
    (∃ i : Fin m, v i ≤ ∑ j : Fin m, w j * v j) ∧
    (∃ k : Fin m, (∑ j : Fin m, w j * v j) ≤ v k)

private theorem sandwich {m : ℕ} (w v : Fin m → ℝ) (hm : 1 ≤ m)
    (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1) :
    (∃ i, v i ≤ ∑ j, w j * v j) ∧ (∃ k, (∑ j, w j * v j) ≤ v k) := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_min_image Finset.univ v hne
  obtain ⟨k, _, hk⟩ := Finset.exists_max_image Finset.univ v hne
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (hi j (Finset.mem_univ j)) (hw j))
  have hu := Finset.sum_le_sum (s := Finset.univ) (fun j _ => mul_le_mul_of_nonneg_left (hk j (Finset.mem_univ j)) (hw j))
  rw [← Finset.sum_mul, hs, one_mul] at hl hu
  exact ⟨⟨i, hl⟩, ⟨k, hu⟩⟩

theorem target_lemma : lemma_convex_combination_min_max_sandwich_spec := by
  intro m w v hm hw hs
  exact sandwich w v hm hw hs

#print axioms target_lemma

end CrowdSharp.Lemmas

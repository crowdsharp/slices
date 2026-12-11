/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_bh_zero_insertion_positive_rejections/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Function.Defs
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Benjamini–Hochberg Zero-Replacement Positivity Lemma (Setting P_i := 0 Guarantees k̂(P_{i:=0}) ≥ 1) (`lemma-bh-zero-insertion-positive-rejections`): Proves that replacing any hypothesis's p-value by 0 guarantees at least k = 1 hypothesis satisfies P₀(j) ≤ (1/m)α (since 0 ≤ α/m), making 1 / k̂(P_{i:=0}) strictly well-defined and finite in the leave-one-out proof. -/
def lemma_bh_zero_insertion_positive_rejections_spec : Prop :=
  ∀ (m : ℕ), 1 ≤ m →
    ∀ (α : ℝ), 0 ≤ α →
      ∀ (P : Fin m → ℝ) (i : Fin m),
        1 ≤ (Finset.univ.filter (fun j : Fin m =>
          Function.update P i 0 j ≤ ((1 : ℝ) / (m : ℝ)) * α)).card

theorem target_lemma : lemma_bh_zero_insertion_positive_rejections_spec := by
  intro m hm α hα P i
  apply Finset.one_le_card.mpr
  refine ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  rw [Function.update_self]
  positivity

#print axioms target_lemma

end CrowdSharp.Lemmas

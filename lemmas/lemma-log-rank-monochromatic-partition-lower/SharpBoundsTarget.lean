/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_log_rank_monochromatic_partition_lower/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Mehlhorn–Schmidt Monochromatic Rectangle Rank Lower Bound (rank(M) ≤ K ⟹ log₂ rank ≤ D(M)) (`lemma-log-rank-monochromatic-partition-lower`): Proves the converse half of Lovász–Saks: any partition of M into K constant combinatorial rectangles decomposes M as a sum of K rank-1 outer products. -/
def lemma_log_rank_monochromatic_partition_lower_spec : Prop :=
  ∀ (m n K : ℕ) (M : Fin m → Fin n → ℝ) (lbl : Fin m → Fin n → Fin K)
    (Rset : Fin K → Fin m → Prop) (Cset : Fin K → Fin n → Prop) (val : Fin K → ℝ),
    (∀ i j, Rset (lbl i j) i ∧ Cset (lbl i j) j ∧ M i j = val (lbl i j)) →
    (∀ q i j, lbl i j ≠ q → ¬ (Rset q i ∧ Cset q j)) →
    ∃ (u : Fin K → Fin m → ℝ) (v : Fin K → Fin n → ℝ),
      ∀ i : Fin m, ∀ j : Fin n, M i j = ∑ q : Fin K, u q i * v q j

theorem target_lemma : lemma_log_rank_monochromatic_partition_lower_spec := by
  intro m n K M lbl Rset Cset val hcover hdisj
  let u (q : Fin K) (i : Fin m) := if Rset q i then val q else 0
  let v (q : Fin K) (j : Fin n) : ℝ := if Cset q j then 1 else 0
  refine ⟨u,v,?_⟩
  intro i j
  obtain ⟨hR,hC,hM⟩ := hcover i j
  rw [Finset.sum_eq_single (lbl i j)]
  · simpa [u,v,hR,hC] using hM
  · intro q _ hq
    have h' := hdisj q i j hq.symm
    by_cases h : Rset q i
    · have hc : ¬ Cset q j := fun hc => h' ⟨h,hc⟩
      simp [v,hc]
    · simp [u,h]
  · simp

#print axioms target_lemma

end CrowdSharp.Lemmas

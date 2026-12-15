import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Rat.Cast.Order

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b89_lipton_perm_rsr_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b89_lipton_perm_rsr_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b89-lipton-perm-rsr`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b89-lipton-perm-rsr/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Lipton Polynomial Interpolation Random Self-Reducibility: Establishes worst-case to average-case equivalence for the #P-complete permanent. -/
noncomputable def lemma_b89_lipton_perm_rsr_spec : Prop :=
  ∀ (P Q : Polynomial ℚ), P.natDegree ≤ 5 → Q.natDegree ≤ 5 → (∀ k ∈ Finset.range 6, P.eval (k : ℚ) = Q.eval (k : ℚ)) → P = Q

theorem target_lemma : lemma_b89_lipton_perm_rsr_spec := by
  intro P Q hP hQ h
  apply Polynomial.eq_of_natDegree_lt_card_of_eval_eq P Q
    (f := fun i : Fin 6 => (i.val : ℚ)) (Nat.cast_injective.comp Fin.val_injective)
  · intro i
    exact h i.val (Finset.mem_range.mpr i.isLt)
  · simpa only [Fintype.card_fin] using (show max P.natDegree Q.natDegree < 6 by omega)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

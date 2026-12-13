import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w2_comb_involution_le_fact_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w2_comb_involution_le_fact_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w2-comb-involution-le-fact`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w2-comb-involution-le-fact/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Involutions Bounded by All Permutations I_n ≤ n!. -/
noncomputable def lemma_w2_comb_involution_le_fact_spec : Prop :=
  ∀ n : ℕ, (Finset.filter (fun σ : Equiv.Perm (Fin n) => σ * σ = 1) Finset.univ).card ≤ Nat.factorial n

theorem target_lemma : lemma_w2_comb_involution_le_fact_spec := by
  intro n
  simpa only [Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (Equiv.Perm (Fin n))) (fun s => s * s = 1)

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

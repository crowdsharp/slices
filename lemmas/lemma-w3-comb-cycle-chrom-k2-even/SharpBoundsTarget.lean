import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comb_cycle_chrom_k2_even_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comb_cycle_chrom_k2_even_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comb-cycle-chrom-k2-even`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comb-cycle-chrom-k2-even/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Even Cycles Have Exactly 2 Proper 2-Colorings: P(C_{2m}, 2) = 2. -/
noncomputable def lemma_w3_comb_cycle_chrom_k2_even_spec : Prop :=
  ∀ m : ℕ, ((2 - 1 : ℤ) ^ (2 * m) + (-1 : ℤ) ^ (2 * m) * (2 - 1 : ℤ)) = 2

theorem target_lemma : lemma_w3_comb_cycle_chrom_k2_even_spec := by
  intro m
  norm_num [pow_mul]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

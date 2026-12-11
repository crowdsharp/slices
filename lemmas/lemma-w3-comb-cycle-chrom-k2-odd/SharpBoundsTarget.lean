/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w3_comb_cycle_chrom_k2_odd_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w3_comb_cycle_chrom_k2_odd_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w3-comb-cycle-chrom-k2-odd`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w3-comb-cycle-chrom-k2-odd/ (exclude .lake/) -/

import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Odd Cycles Have Zero Proper 2-Colorings: P(C_{2m+1}, 2) = 0. -/
noncomputable def lemma_w3_comb_cycle_chrom_k2_odd_spec : Prop :=
  ∀ m : ℕ, ((2 - 1 : ℤ) ^ (2 * m + 1) + (-1 : ℤ) ^ (2 * m + 1) * (2 - 1 : ℤ)) = 0

theorem target_lemma : lemma_w3_comb_cycle_chrom_k2_odd_spec := by
  intro m
  have hm : Odd (2*m+1) := ⟨m,by omega⟩
  simp [hm.neg_pow]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

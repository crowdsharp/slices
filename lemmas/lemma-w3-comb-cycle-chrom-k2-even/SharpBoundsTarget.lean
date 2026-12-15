import Mathlib.Data.Int.Basic
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Even Cycles Have Exactly 2 Proper 2-Colorings: P(C_{2m}, 2) = 2. -/
noncomputable def lemma_w3_comb_cycle_chrom_k2_even_spec : Prop :=
  ∀ m : ℕ, ((2 - 1 : ℤ) ^ (2 * m) + (-1 : ℤ) ^ (2 * m) * (2 - 1 : ℤ)) = 2

theorem target_lemma : lemma_w3_comb_cycle_chrom_k2_even_spec := by
  intro m
  rw [pow_mul (-1 : ℤ)]
  norm_num

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

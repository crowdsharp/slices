import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.NormNum

namespace CrowdSharp.Lemmas

/-- Central Binomial Upper Bound C(2n, n) ≤ 4^n. -/
noncomputable def lemma_comb_central_binom_le_4pow_spec : Prop :=
  ∀ n : ℕ, Nat.choose (2 * n) n ≤ 4 ^ n

theorem target_lemma : lemma_comb_central_binom_le_4pow_spec := by
  intro n
  have hm : n ∈ Finset.range (2 * n + 1) := Finset.mem_range.mpr (by omega)
  have h := Finset.single_le_sum (fun k _ => Nat.zero_le ((2 * n).choose k)) hm
  rw [Nat.sum_range_choose, pow_mul] at h
  norm_num at h
  exact h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

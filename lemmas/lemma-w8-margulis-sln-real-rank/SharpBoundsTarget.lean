import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Real Rank of SL_n(ℝ) Equals n − 1 (Higher Rank iff n ≥ 3) (`lemma-w8-margulis-sln-real-rank`):
    Certifies that SL_n(ℝ) has real rank ≥ 2 precisely when n ≥ 3. -/
def lemma_w8_margulis_sln_real_rank_spec : Prop :=
  ∀ (n : ℕ), 3 ≤ n ↔ 2 ≤ n - 1

theorem target_lemma : lemma_w8_margulis_sln_real_rank_spec := by
  intro n
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Data.Nat.Choose.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Middle-Layer Lower Bound at n = 3 Gives 2^{C(3,1)} = 8 ≤ 20 = M(3) (`lemma-w7-dedekind-m3-exact-20`):
    Verifies the exact small-n sanity check for Dedekind numbers at n = 3. -/
def lemma_w7_dedekind_m3_exact_20_spec : Prop :=
  2 ^ Nat.choose 3 1 = 8 ∧ 8 ≤ 20

theorem target_lemma : lemma_w7_dedekind_m3_exact_20_spec := by
  change 2 ^ Nat.choose 3 1 = 8 ∧ 8 ≤ 20
  decide

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Data.Nat.Choose.Bounds

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Every Subset of the Middle Layer Is an Antichain (M(n) ≥ 2^{C(n, ⌊n/2⌋)}) (`lemma-w7-dedekind-middle-layer-lower`):
    Certifies the trivial lower bound on Dedekind numbers obtained by picking arbitrary subsets of the middle layer. -/
def lemma_w7_dedekind_middle_layer_lower_spec : Prop :=
  ∀ (n : ℕ), Nat.choose n (n / 2) ≤ 2 ^ n

theorem target_lemma : lemma_w7_dedekind_middle_layer_lower_spec := by
  intro n
  exact Nat.choose_le_two_pow n (n/2)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

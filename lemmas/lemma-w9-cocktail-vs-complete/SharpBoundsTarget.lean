import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace CrowdSharp.Lemmas

/-- Cocktail Party Is K_{2n} Minus Perfect Matching. -/
noncomputable def lemma_w9_cocktail_vs_complete_spec : Prop :=
  ∀ n : ℕ, 1 ≤ n → 2 * n * (n - 1) + n = (2 * n) * (2 * n - 1) / 2

theorem target_lemma : lemma_w9_cocktail_vs_complete_spec := by
  intro n hn
  have h : (2*n)*(2*n-1) = (2*n*(n-1)+n)*2 := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n-1, by omega⟩
    rw [show 2*(m+1)-1 = 2*m+1 by omega, Nat.add_sub_cancel]
    ring
  rw [h]
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

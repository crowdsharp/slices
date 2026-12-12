import Mathlib.Data.Nat.Basic


/-!
# Sylvester–Frobenius Coin Formula for (3, 5): g(3, 5) = 3·5 - 3 - 5 = 7
CrowdSharp Structural Lemma `lemma-addc-frobenius-coin-3-5` (Additive Combinatorics — `summit-additive-sumsets-cauchy-davenport`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-frobenius-coin-3-5`. -/
def addc_frobenius_coin_3_5 : Prop :=
  (¬ ∃ a b : ℕ, 3 * a + 5 * b = 7) ∧ (∀ n : ℕ, 8 ≤ n → ∃ a b : ℕ, 3 * a + 5 * b = n)

theorem target_lemma : addc_frobenius_coin_3_5 := by
  constructor
  · rintro ⟨a,b,h⟩
    omega
  · intro n hn
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      by_cases hlarge : 11 ≤ n
      · obtain ⟨a,b,hab⟩ := ih (n-3) (by omega) (by omega)
        exact ⟨a+1,b,by omega⟩
      · have hs : n=8 ∨ n=9 ∨ n=10 := by omega
        rcases hs with rfl|rfl|rfl
        · exact ⟨1,1,rfl⟩
        · exact ⟨3,0,rfl⟩
        · exact ⟨0,2,rfl⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

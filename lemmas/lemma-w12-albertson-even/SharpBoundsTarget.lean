import Mathlib.Data.Nat.Basic

namespace CrowdSharp.Lemmas

/-- Albertson Irregularity Is Always Even for K_{m,n}. -/
noncomputable def lemma_w12_albertson_even_spec : Prop :=
  ∀ m n : ℕ, 2 ∣ m * n * (m - n)

theorem target_lemma : lemma_w12_albertson_even_spec := by
  intro m n
  by_cases hm : 2 ∣ m
  · exact Nat.dvd_trans (Nat.dvd_trans hm (Nat.dvd_mul_right m n)) (Nat.dvd_mul_right _ _)
  by_cases hn : 2 ∣ n
  · exact Nat.dvd_trans (Nat.dvd_trans hn (Nat.dvd_mul_left n m)) (Nat.dvd_mul_right _ _)
  exact Nat.dvd_trans (show 2 ∣ m-n by omega) (Nat.dvd_mul_left _ _)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

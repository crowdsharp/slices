import Mathlib.Data.Real.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Sylvester–Schur 5-Term Greatest Prime Factor Floor min_{6 ≤ n ≤ 50} P⁺(∏_{j=1}^5 (n + j)) ≥ C (`min_{6 <= n <= 50} max{p prime : p | (n+1)(n+2)(n+3)(n+4)(n+5)} >= C  (7 -> sharp 11)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ n ∈ Finset.Icc 6 50, ∃ p : ℕ, Nat.Prime p ∧ p ∣ ((n + 1) * (n + 2) * (n + 3) * (n + 4) * (n + 5)) ∧ C ≤ (p : ℝ)

end SharpBounds
namespace SharpBounds
private def witness (n : ℕ) : ℕ := ([11,11,13,13,13,13,17,17,19,19,19,19,23,23,23,23,23,13,29,29,31,31,31,31,31,17,37,37,37,37,41,41,43,43,43,43,47,47,47,47,47,17,53,53,53] : List ℕ).getD (n-6) 0

theorem target_bound : target_pred 11 := by
  have cert : ∀ n ∈ Finset.Icc 6 50, (witness n).Prime ∧ witness n ∣ ((n+1)*(n+2)*(n+3)*(n+4)*(n+5)) ∧ 11 ≤ witness n := by decide +kernel
  intro n hn
  obtain ⟨hp,hd,hl⟩ := cert n hn
  exact ⟨_,hp,hd,by exact_mod_cast hl⟩
end SharpBounds
#print axioms SharpBounds.target_bound

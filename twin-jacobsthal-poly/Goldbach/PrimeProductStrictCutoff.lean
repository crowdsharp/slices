import Goldbach.ArithmeticSupports
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Strict product separation for at least two distinct natural factors. -/
set_option Elab.async false
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

theorem primeProduct_gt_pow_of_two_le_card {D : Finset ℕ} {q : ℝ}
    (hq : 0 < q) (hD : ∀ p ∈ D, q ≤ (p : ℝ)) (hcard : 2 ≤ D.card) :
    q^D.card < (primeProduct D : ℝ) := by
  have hex : ∃ p ∈ D, q < (p : ℝ) := by
    by_contra! hn
    have hc : D.card ≤ 1 := Finset.card_le_one.mpr (by
      intro a ha b hb
      have he : (a : ℝ) = (b : ℝ) :=
        (le_antisymm (hn a ha) (hD a ha)).trans (le_antisymm (hn b hb) (hD b hb)).symm
      exact_mod_cast he)
    omega
  rw [primeProduct, Nat.cast_prod]
  simpa only [Finset.prod_const] using Finset.prod_lt_prod (fun _ _ => hq) hD hex

end ArithmeticSupports
end Goldbach

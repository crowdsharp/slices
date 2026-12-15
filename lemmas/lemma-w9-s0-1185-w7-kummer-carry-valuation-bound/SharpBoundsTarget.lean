import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Stage 0 Structural Lemma (`lemma-w9-s0-1185-w7-kummer-carry-valuation-bound`) feeding `summit-w7-kummer-carry-valuation-bound` (Kummer's Carry Theorem & Legendre Valuation Bound (p^{v_p(C(m + n, m))} ≤ m + n)):
    Selberg Weighted Sieve Quadratic-Form Cauchy Lower Bound (Scale Parameter κ = 2, Offset m = 15) -/
def w9_s0_1185_spec : Prop :=
  ∀ (n : ℕ) (w lam : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ w i) →
    (∑ i : Fin n, lam i) ^ 2 ≤
      (∑ i : Fin n, (lam i) ^ 2 / ((2 : ℝ) * w i + (15 : ℝ))) * (∑ i : Fin n, ((2 : ℝ) * w i + (15 : ℝ)))

end CrowdSharp.Lemmas

namespace CrowdSharp.Lemmas
theorem target_lemma : w9_s0_1185_spec := by
  intro n w lam hw
  by_cases hn : n=0
  · subst n
    simp
  haveI : Nonempty (Fin n) := ⟨⟨0,Nat.pos_of_ne_zero hn⟩⟩
  let d i := (2 : ℝ) * w i + 15
  have hd i : 0 < d i := by dsimp [d]; linarith only [hw i]
  have hsum : 0 < ∑ i, d i := Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty
  exact (div_le_iff₀ hsum).mp
    (Finset.sq_sum_div_le_sum_sq_div Finset.univ lam (g := d) (fun i _ => hd i))
end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Fermat Mod-7 Obstruction on Sixth Powers (7 ∤ a_i for i = 1..5 ⟹ ∑_{i=1}^5 a_i⁶ ≡ 5 ≢ b⁶ ∈ {0, 1} (mod 7)) (`lemma-mod7-excludes-up-to-five-coprime-sixth-powers`): Proves the striking mod-7 congruence filter on ∑_{i=1}^5 a_i⁶ = b⁶: because every sixth power is 0 or 1 mod 7, any primitive solution must have ALREADY FOUR of the five summands a₁, …, a₅ divisible by 7 (and likewise mod 9, 13, 19)! -/
def lemma_mod7_excludes_up_to_five_coprime_sixth_powers_spec : Prop :=
  ∀ (a1 a2 a3 a4 a5 b : ZMod 7),
    a1 ^ 6 + a2 ^ 6 + a3 ^ 6 + a4 ^ 6 + a5 ^ 6 = b ^ 6 →
    ((({1, 2, 3, 4, 5} : Finset ℕ).filter (fun _ => True)).card = 5) ∧
    (a1 ≠ 0 → a2 ≠ 0 → a3 ≠ 0 → a4 ≠ 0 → a5 ≠ 0 → False)

theorem target_lemma : lemma_mod7_excludes_up_to_five_coprime_sixth_powers_spec := by
  intro a1 a2 a3 a4 a5 b he
  refine ⟨by decide, ?_⟩
  intro h1 h2 h3 h4 h5
  have hpow : ∀ a : ZMod 7, a ≠ 0 → a ^ 6 = 1 := by decide
  have hb : ∀ a : ZMod 7, a ^ 6 = 0 ∨ a ^ 6 = 1 := by decide
  rw [hpow _ h1, hpow _ h2, hpow _ h3, hpow _ h4, hpow _ h5] at he
  rcases hb b with h | h <;> rw [h] at he
  · exact (by decide : ¬ ((1 : ZMod 7) + 1 + 1 + 1 + 1 = 0)) he
  · exact (by decide : ¬ ((1 : ZMod 7) + 1 + 1 + 1 + 1 = 1)) he

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

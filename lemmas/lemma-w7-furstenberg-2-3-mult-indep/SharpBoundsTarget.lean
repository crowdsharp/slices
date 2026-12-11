import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Open Frontier Foundation Lemma — Multiplicative Independence of 2 and 3 (2^a = 3^b Implies a = b = 0) (`lemma-w7-furstenberg-2-3-mult-indep`):
    Certifies multiplicative independence of 2 and 3, the arithmetic condition making the (×2, ×3) semigroup non-lacunary. -/
def lemma_w7_furstenberg_2_3_mult_indep_spec : Prop :=
  ∀ (a b : ℕ), 2 ^ a = 3 ^ b → a = 0 ∧ b = 0

theorem target_lemma : lemma_w7_furstenberg_2_3_mult_indep_spec := by
  intro a b h
  cases a with
  | zero =>
    have hb : (3 : ℕ) ^ b = 1 := h.symm
    exact ⟨rfl, (Nat.pow_eq_one.mp hb).resolve_left (by decide)⟩
  | succ a =>
    have hleft : (2 ^ a.succ : ℕ) % 2 = 0 := by
      rw [Nat.pow_succ, Nat.mul_mod]
      simp
    have hright : (3 ^ b : ℕ) % 2 = 1 := by
      rw [Nat.pow_mod]
      change (1 : ℕ) ^ b % 2 = 1
      simp
    rw [h, hright] at hleft
    contradiction

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

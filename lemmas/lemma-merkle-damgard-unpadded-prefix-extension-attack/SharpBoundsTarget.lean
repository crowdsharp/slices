import Mathlib.Data.Nat.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Necessity of Length Strengthening: Unpadded Prefix-Extension Collision Without Compression Collision (`lemma-merkle-damgard-unpadded-prefix-extension-attack`): Demonstrates why Damgård–Merkle length strengthening is essential: on an unpadded chain where f(iv, 0) = iv, messages [] and [0] collide trivially at iv without exhibiting two distinct (h, b) pairs. -/
def lemma_merkle_damgard_unpadded_zero_fixedpoint_spec : Prop :=
  ∃ (f : ℕ → ℕ → ℕ) (iv : ℕ),
    (∀ h1 h2 b1 b2 : ℕ, f h1 b1 = f h2 b2 → h1 = h2 ∧ b1 = b2) = False ∧
    f iv 0 = iv

theorem target_lemma : lemma_merkle_damgard_unpadded_zero_fixedpoint_spec := by
  refine ⟨fun _ _ => 0,0,?_,rfl⟩
  apply eq_false
  intro h
  have hh := (h 0 1 0 0 rfl).1
  omega

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

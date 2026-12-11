import Mathlib.Data.Nat.Bitwise

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_nim_xor_highest_bit_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_nim_xor_highest_bit_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-nim-xor-highest-bit`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-nim-xor-highest-bit/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Nim Highest-Bit Reduction: x ≠ 0 ⇒ ∃ y < x with y = x ⊕ s when msb(s) Set in x -/
noncomputable def lemma_nim_xor_highest_bit_spec : Prop :=
  ∀ a b c : ℕ,
    let s := a ^^^ b ^^^ c
    s ≠ 0 → (a ^^^ s < a) ∨ (b ^^^ s < b) ∨ (c ^^^ s < c)

theorem target_lemma : lemma_nim_xor_highest_bit_spec := by
  intro a b c
  dsimp only
  intro h
  have hab : a ^^^ b = c ^^^ (a ^^^ b ^^^ c) := by
    rw [Nat.xor_comm c, Nat.xor_xor_cancel_right]
  have hbc : b ^^^ c = a ^^^ (a ^^^ b ^^^ c) := by
    rw [← Nat.xor_assoc, Nat.xor_xor_cancel_left]
  have hca : c ^^^ a = b ^^^ (a ^^^ b ^^^ c) := by
    rw [Nat.xor_assoc, Nat.xor_comm a, ← Nat.xor_assoc, Nat.xor_xor_cancel_left]
  simpa only [← hab, ← hbc, ← hca] using Nat.xor_trichotomy h

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

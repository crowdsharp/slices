import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Card
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ni/b54-nim-boutons-xor-3/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Bouton's 3-Pile Nim Invariant:
    if `a ^^^ b ^^^ c ≠ 0`, then at least one pile can be strictly reduced to achieve XOR `0` (`C ≤ 1`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ a b c : ℕ, (a ^^^ b ^^^ c) ≠ 0 →
    let w1 := (Finset.range a).filter (fun a' => (a' ^^^ b ^^^ c) = 0)
    let w2 := (Finset.range b).filter (fun b' => (a ^^^ b' ^^^ c) = 0)
    let w3 := (Finset.range c).filter (fun c' => (a ^^^ b ^^^ c') = 0)
    C ≤ ((w1.card + w2.card + w3.card : ℕ) : ℝ)

theorem target_bound : target_pred (1) := by
  intro a b c hs
  let w1 := (Finset.range a).filter (fun a' => (a' ^^^ b ^^^ c) = 0)
  let w2 := (Finset.range b).filter (fun b' => (a ^^^ b' ^^^ c) = 0)
  let w3 := (Finset.range c).filter (fun c' => (a ^^^ b ^^^ c') = 0)
  have h : 1 ≤ w1.card + w2.card + w3.card := by
    rcases Nat.xor_trichotomy hs with h₁ | h₂ | h₃
    · have hp : 0 < w1.card := Finset.card_pos.mpr
        ⟨b ^^^ c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₁, by
          rw [Nat.xor_assoc (b ^^^ c), Nat.xor_self]⟩⟩
      omega
    · have hp : 0 < w2.card := Finset.card_pos.mpr
        ⟨c ^^^ a, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₂, by
          rw [← Nat.xor_assoc a c a, Nat.xor_comm a c, Nat.xor_xor_cancel_right, Nat.xor_self]⟩⟩
      omega
    · have hp : 0 < w3.card := Finset.card_pos.mpr
        ⟨a ^^^ b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h₃, Nat.xor_self _⟩⟩
      omega
  change (1 : ℝ) ≤ (↑(w1.card + w2.card + w3.card) : ℝ)
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

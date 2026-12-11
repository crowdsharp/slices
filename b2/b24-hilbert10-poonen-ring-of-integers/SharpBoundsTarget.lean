/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24Hilbert10PoonenRingOfIntegersBound (δ : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24Hilbert10PoonenRingOfIntegersBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/hi/b24-hilbert10-poonen-ring-of-integers/ (exclude .lake/) -/

import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Poonen (2009) undecidability over large subrings `ℤ[S⁻¹] ⊂ ℚ`
    with `S` a set of primes of natural density `1 - δ` (Poonen 2009 proved `δ = 0`, i.e., density 1
    of primes inverted while `ℤ` remains Diophantine over `ℤ[S⁻¹]`). -/
def B24Hilbert10PoonenRingOfIntegersBound (δ : ℝ) : Prop :=
  0 ≤ δ ∧
  ∃ S : Set ℕ, (∀ p ∈ S, Nat.Prime p) ∧
    (∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      1 - δ - ε ≤
        (((Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ p ∈ S)).card : ℝ) /
          (Nat.primeCounting N : ℝ))

private theorem full_density (N : ℕ) (hN : 2 ≤ N) (p : ℕ → Prop) [DecidablePred p]
    (hp : ∀ n, p n ↔ n.Prime) :
    (((Finset.Icc 2 N).filter p).card : ℝ) /
      (Nat.primeCounting N : ℝ) = 1 := by
  have hc : ((Finset.Icc 2 N).filter p) =
      Nat.primesLE N := by
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_primesLE,hp]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨h.2.two_le,h.1⟩,h.2⟩⟩
  rw [hc,Nat.primesLE_card_eq_primeCounting]
  exact div_self (by exact_mod_cast (show N.primeCounting ≠ 0 by
    intro h
    have := Nat.primeCounting_eq_zero_iff.1 h
    omega))

theorem target_bound : B24Hilbert10PoonenRingOfIntegersBound 0 := by
  refine ⟨le_rfl,{p | p.Prime},fun _ h => h,?_⟩
  intro ε he
  refine ⟨2,?_⟩
  intro N hN
  apply le_trans (show _ ≤ (1:ℝ) by linarith)
  apply le_of_eq
  symm
  let S : Set ℕ := {n | n.Prime}
  exact @full_density N hN (fun p => p.Prime ∧ p ∈ S)
    (fun p => @instDecidableAnd (Nat.Prime p) (p ∈ S)
      (Nat.decidablePrime p) (Classical.propDecidable (p ∈ S)))
    (fun _ => ⟨And.left,fun h => ⟨h,h⟩⟩)

#print axioms target_bound

end SharpBounds

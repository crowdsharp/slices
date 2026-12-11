/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B19PoonenSIntDensityBound (δ : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B19PoonenSIntDensityBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/po/b19-poonen-s-int-density/ (exclude .lake/) -/

import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Poonen (2009) S-integer undecidability prime-density bound `δ`:
    there exists a set `S` of primes of natural density `≥ δ` where Hilbert's 10th problem over
    `ℤ[S⁻¹]` is undecidable (Poonen 2009: exact `δ = 1`). -/
def B19PoonenSIntDensityBound (δ : ℝ) : Prop :=
  δ ≤ 1 ∧
  ∃ S : Set ℕ, (∀ p ∈ S, Nat.Prime p) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      δ - ε ≤
        (((Finset.Icc 2 N).filter (fun p => Nat.Prime p ∧ p ∈ S)).card : ℝ) /
          (Nat.primeCounting N : ℝ)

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

theorem target_bound : B19PoonenSIntDensityBound 1 := by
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

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/bridge-euler-odd-perfect-touchstone/ -/

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace CrowdSharp.Lemmas

/-- Parity core of Euler's odd-perfect theorem: if p^a ‖ N and σ(p^a) is odd, then a must be even. -/
def bridge_euler_odd_perfect_parity_spec : Prop :=
  ∀ (p a : ℕ), Nat.Prime p → p ≠ 2 →
    Odd (∑ i ∈ Finset.range (a + 1), p ^ i) → Even a

theorem target_lemma : bridge_euler_odd_perfect_parity_spec := by
  intro p a hp hp₂ h
  have hpodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp₂)
  have hmod (n : ℕ) : (∑ i ∈ Finset.range n, p ^ i) % 2 = n % 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, Nat.add_mod, ih, Nat.pow_mod, hpodd, one_pow]
      omega
  have hs := Nat.odd_iff.mp h
  rw [hmod] at hs
  exact Nat.even_iff.mpr (by omega)

#print axioms target_lemma

end CrowdSharp.Lemmas

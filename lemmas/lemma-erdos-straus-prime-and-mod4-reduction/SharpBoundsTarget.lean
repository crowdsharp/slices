/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_erdos_straus_prime_and_mod4_reduction/ -/

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős–Straus Prime-Divisor Lift & Complete Closed Forms for Even n and n ≡ 3 (mod 4) (`lemma-erdos-straus-prime-and-mod4-reduction`): Isolates the exact prime congruence frontier of Erdős–Straus: solvability lifts from any divisor d | n to n, and explicit polynomial identities solve all even n >= 2 and all n = 4k + 3, leaving only primes p ≡ 1 (mod 4). -/
def lemma_erdos_straus_prime_and_mod4_reduction_spec : Prop :=
  (∀ d k x y z : ℕ, 1 ≤ d → 1 ≤ k → 1 ≤ x → 1 ≤ y → 1 ≤ z →
    4 * x * y * z = d * (y * z + x * z + x * y) →
    ∃ X Y Z : ℕ, 1 ≤ X ∧ 1 ≤ Y ∧ 1 ≤ Z ∧
      4 * X * Y * Z = (d * k) * (Y * Z + X * Z + X * Y)) ∧
  (∀ m : ℕ, 1 ≤ m →
    ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
      4 * x * y * z = (2 * m) * (y * z + x * z + x * y)) ∧
  (∀ k : ℕ,
    ∃ x y z : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ 1 ≤ z ∧
      4 * x * y * z = (4 * k + 3) * (y * z + x * z + x * y))

theorem target_lemma : lemma_erdos_straus_prime_and_mod4_reduction_spec := by
  refine ⟨?_, ?_, ?_⟩
  · intro d k x y z _ hk hx hy hz h
    refine ⟨k*x, k*y, k*z, by change 0 < _; positivity, by change 0 < _; positivity, by change 0 < _; positivity, ?_⟩
    calc
      4 * (k*x) * (k*y) * (k*z) = k^3 * (4*x*y*z) := by ring
      _ = k^3 * (d * (y*z+x*z+x*y)) := by rw [h]
      _ = (d*k) * ((k*y)*(k*z) + (k*x)*(k*z) + (k*x)*(k*y)) := by ring
  · intro m hm
    exact ⟨m, 2*m, 2*m, hm, by change 0 < _; positivity, by change 0 < _; positivity, by ring⟩
  · intro k
    refine ⟨k+1, 2*(k+1)*(4*k+3), 2*(k+1)*(4*k+3), by change 0 < _; positivity, by change 0 < _; positivity, by change 0 < _; positivity, ?_⟩
    ring

#print axioms target_lemma

end CrowdSharp.Lemmas

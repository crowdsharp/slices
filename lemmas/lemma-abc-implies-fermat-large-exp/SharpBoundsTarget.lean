/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_abc_implies_fermat_large_exp/ -/

import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Conditional Reduction: Effective abc (c < rad(abc)^{7/6}) Implies Fermat for All n ≥ 4 (`lemma-abc-implies-fermat-large-exp`): Formal Lean 4 reduction demonstrating how explicit abc immediately kills generalized Fermat/Beal equations at all exponents n >= 4: if c^6 < (x y z)^7 whenever coprime a + b = c has radical dividing x y z, then x^n + y^n = z^n has no positive integer solutions with z >= 2 and n >= 4. -/
def lemma_abc_implies_fermat_large_exp_spec : Prop :=
  ∀ (x y z n : ℕ),
    1 ≤ x → 1 ≤ y → 2 ≤ z → 4 ≤ n →
    x ^ n + y ^ n = z ^ n →
    ¬ ((z ^ n) ^ 6 < (x * y * z) ^ 7)

theorem target_lemma : lemma_abc_implies_fermat_large_exp_spec := by
  intro x y z n _ _ hz hn he
  have hx : x ≤ z := by
    by_contra! h
    have H := Nat.pow_lt_pow_left h (show n ≠ 0 by omega)
    omega
  have hy : y ≤ z := by
    by_contra! h
    have H := Nat.pow_lt_pow_left h (show n ≠ 0 by omega)
    omega
  apply not_lt.mpr
  calc
    (x * y * z) ^ 7 ≤ (z * z * z) ^ 7 :=
      Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul hx hy)) _
    _ = z ^ 21 := by rw [show z * z * z = z ^ 3 by ring, ← pow_mul]
    _ ≤ z ^ (n * 6) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = (z ^ n) ^ 6 := pow_mul z n 6

#print axioms target_lemma

end CrowdSharp.Lemmas

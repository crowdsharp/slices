/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ac/b111-achilles-powerful-1323/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Achilles Powerful Number 1323: Radical rad(1323) ≤ C (Exact 21) (Achilles number n = 1323 (powerful yet not a perfect power)). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  (∀ p ∈ (1323 : ℕ).primeFactors, p ^ 2 ∣ 1323) ∧
  ((∏ p ∈ (1323 : ℕ).primeFactors, p : ℕ) : ℝ) ≤ C

private theorem two_prime_factors {p q a b : ℕ} (hp : p.Prime) (hq : q.Prime)
    (ha : a ≠ 0) (hb : b ≠ 0) : (p ^ a * q ^ b).primeFactors = {p, q} := by
  calc
    _ = ({p} : Finset ℕ) ∪ {q} := by
      rw [Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) (pow_ne_zero _ hq.ne_zero),
        Nat.primeFactors_pow _ ha, Nat.primeFactors_pow _ hb, hp.primeFactors, hq.primeFactors]
    _ = _ := by
      ext r
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]

theorem target_bound : target_pred 21 := by
  have hs : (1323 : ℕ).primeFactors = ({3, 7} : Finset ℕ) :=
    two_prime_factors (p := 3) (q := 7) (a := 3) (b := 2)
      (by decide) (by decide) (by decide) (by decide)
  unfold target_pred
  rw [hs, Finset.prod_pair (by decide : (3 : ℕ) ≠ 7)]
  constructor
  · intro r hr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> decide
  · norm_num

#print axioms target_bound

end SharpBounds

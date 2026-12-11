/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24FermatLucasDivisorFormBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24FermatLucasDivisorFormBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under fe/b24-fermat-lucas-divisor-form/ (exclude .lake/) -/

import Mathlib.NumberTheory.Fermat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Lucas's theorem (1878) — for every `n ≥ 2` and every prime `p`
    dividing `F_n = 2^(2^n) + 1`, `2^(n + 2) ∣ (p - 1)` (`C = 2` exponent offset). -/
def B24FermatLucasDivisorFormBound (C : ℝ) : Prop :=
  C = 2 ∧ ∀ n p : ℕ, 2 ≤ n → p.Prime → p ∣ (2 ^ (2 ^ n) + 1) → 2 ^ (n + 2) ∣ (p - 1)

theorem target_bound : B24FermatLucasDivisorFormBound 2 := by
  refine ⟨rfl, ?_⟩
  intro n p hn hp hd
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt n p hn hp hd
  rw [hk, Nat.add_sub_cancel]
  exact dvd_mul_left _ _

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

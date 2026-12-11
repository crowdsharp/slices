/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under se/b46-second-carmichael-number-1105-korselt-exact/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.CarmichaelNumber
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Second Carmichael Number n₂ ≤ C Beyond 561 (1,105 = 5 × 13 × 17 Satisfying Korselt's Criterion) (`min{n > 561 composite sqfree : forall p | n prime, (p - 1) | (n - 1)} <= C  (1729 -> sharp 1105)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n ∈ Finset.Icc 562 2000, ¬ Nat.Prime n ∧ Squarefree n ∧ (∀ p ∈ n.primeFactors, (n - 1) % (p - 1) = 0) ∧ ((n : ℕ) : ℝ) ≤ C

theorem target_bound : target_pred 1105 := by
  have h := Nat.isCarmichael_1105
  refine ⟨1105, by norm_num, h.not_prime, h.squarefree, ?_, by norm_num⟩
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mod_eq_zero_of_dvd (h.prime_sub_one_dvd hprime hdvd)
end SharpBounds

#print axioms SharpBounds.target_bound

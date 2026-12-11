/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ca/b26-carmichael-3prime-korselt-min/ (exclude .lake/) -/

import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

namespace SharpBounds

/-- Smallest Carmichael number `n ≤ C`: there exists a composite Korselt/Carmichael integer `n ≥ 3`
    with `n ≤ C` (`C = 561 = 3 · 11 · 17` is the exact minimum). -/
def target_pred (C : ℝ) : Prop :=
  ∃ n : ℕ, 2 < n ∧ ¬ Nat.Prime n ∧ Squarefree n ∧
    (∀ p : ℕ, Nat.Prime p → p ∣ n → (p - 1) ∣ (n - 1)) ∧
    (n : ℝ) ≤ C


private theorem witness_561 :
    ¬ Nat.Prime 561 ∧ Squarefree (561 : ℕ) ∧
      ∀ p : ℕ, p.Prime → p ∣ 561 → (p - 1) ∣ (560 : ℕ) := by
  refine ⟨Nat.not_prime_of_dvd_of_lt (m := 3) (by norm_num) (by norm_num) (by norm_num), ?_, ?_⟩
  · rw [show (561 : ℕ) = 3*(11*17) by norm_num]
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 3 (11*17))).mpr
      ⟨(show Nat.Prime 3 by norm_num).squarefree,
       (Nat.squarefree_mul (by decide : Nat.Coprime 11 17)).mpr
         ⟨(show Nat.Prime 11 by norm_num).squarefree,(show Nat.Prime 17 by norm_num).squarefree⟩⟩
  · intro p hp hdiv
    have hmem : p ∈ Nat.primeFactors 561 := Nat.mem_primeFactors.mpr ⟨hp,hdiv,by norm_num⟩
    have hf : Nat.primeFactors 561 = {3,11,17} := by
      rw [show (561 : ℕ) = 3*(11*17) by norm_num,
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        Nat.primeFactors_mul (by norm_num) (by norm_num),
        (show Nat.Prime 3 by norm_num).primeFactors, (show Nat.Prime 11 by norm_num).primeFactors,
        (show Nat.Prime 17 by norm_num).primeFactors]
      decide
    rw [hf] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    rcases hmem with rfl | rfl | rfl <;> norm_num

theorem target_bound : target_pred 561 := by
  exact ⟨561,by norm_num,witness_561.1,witness_561.2.1,witness_561.2.2,by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

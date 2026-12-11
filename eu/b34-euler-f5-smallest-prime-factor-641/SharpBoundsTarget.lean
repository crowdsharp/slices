/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under eu/b34-euler-f5-smallest-prime-factor-641/ (exclude .lake/) -/

import Mathlib.NumberTheory.Fermat
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

namespace SharpBounds

/-- Euler (1732) Smallest Prime Divisor of the Fifth Fermat Number F₅ = 2^{32} + 1 (`min {p prime : p | (2^(2^5) + 1)} = C = 641`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ p : ℕ, p.Prime → (p : ℝ) < C → ¬ (p ∣ (2 ^ 32 + 1))) ∧ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ C ∧ p ∣ (2 ^ 32 + 1)

private theorem noSmallerIndex (i : Fin 5) :
    Nat.Prime (i.val * 128 + 1) → ¬ (i.val * 128 + 1 ∣ (2^32 + 1 : ℕ)) := by
  have h : ∀ j : Fin 5, Nat.Prime (j.val * 128 + 1) →
      ¬ (j.val * 128 + 1 ∣ (2^32 + 1 : ℕ)) := by decide +kernel
  exact h i

theorem target_bound : target_pred 641 := by
  refine ⟨?_, 641, by norm_num, by norm_num, by decide⟩
  intro p hp hlt hd
  obtain ⟨k,hk⟩ := Nat.fermat_primeFactors_one_lt 5 p (by decide) hp hd
  change p = k*128+1 at hk
  have hpn : p < 641 := by exact_mod_cast hlt
  have hk' : k < 5 := by omega
  exact noSmallerIndex ⟨k,hk'⟩ (hk ▸ hp) (hk ▸ hd)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

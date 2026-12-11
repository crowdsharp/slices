import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mi/b34-minimal-5ap-primes-last-term/ (exclude .lake/) -/


namespace SharpBounds

/-- Minimal Terminal Prime p + 4d of a 5-Term Arithmetic Progression of Primes (`min {p + 4d : d >= 1 and p, p+d, p+2d, p+3d, p+4d all prime} = C = 29`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ p d : ℕ, 1 ≤ d → (p + 4 * d : ℝ) < C → ¬ (∀ j ∈ Finset.range 5, Nat.Prime (p + j * d))) ∧ ∃ p d : ℕ, 1 ≤ d ∧ (p + 4 * d : ℝ) ≤ C ∧ ∀ j ∈ Finset.range 5, Nat.Prime (p + j * d)

theorem target_bound : target_pred (29) := by
  constructor
  · intro p d hd htotal
    have hsmall : p + 4 * d < 29 := by exact_mod_cast htotal
    have hcert : ∀ (a : Fin 29) (b : Fin 8), 1 ≤ b.val → a.val + 4 * b.val < 29 →
        ¬ ∀ j ∈ Finset.range 5, Nat.Prime (a.val + j * b.val) := by
      decide +kernel
    exact hcert ⟨p, by omega⟩ ⟨d, by omega⟩ hd hsmall
  · refine ⟨5, 6, by decide, by norm_num, ?_⟩
    intro j hj
    have h := Finset.mem_range.mp hj
    interval_cases j <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

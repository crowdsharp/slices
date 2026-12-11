import Mathlib.NumberTheory.LucasLehmer
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.IntervalCases

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under me/b33-mersenne-first-composite-prime-exp-11/ (exclude .lake/) -/


namespace SharpBounds

/-- Smallest Prime Exponent p ≥ 2 for Which the Mersenne Number 2^p − 1 Is Composite (`min {p prime : not Prime (2^p - 1)} = C = 11  (M_2=3, M_3=7, M_5=31, M_7=127 prime; M_11=23*89)`). -/
def target_pred (C : ℝ) : Prop :=
  (∀ p : ℕ, p.Prime → (p : ℝ) < C → Nat.Prime (2 ^ p - 1)) ∧ ∃ p : ℕ, p.Prime ∧ (p : ℝ) ≤ C ∧ ¬ Nat.Prime (2 ^ p - 1)

theorem target_bound : target_pred (11) := by
  constructor
  · intro p hp hl
    have hu : p < 11 := by exact_mod_cast hl
    have h2 := hp.two_le
    interval_cases p <;> norm_num at hp <;> norm_num
  · exact ⟨11, by norm_num, by norm_num, by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b81_quantum_hamming_knill_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b81_quantum_hamming_knill_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b81-quantum-hamming-knill`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b81-quantum-hamming-knill/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Quantum Hamming & Knill–Laflamme Singleton Bounds -/
noncomputable def lemma_b81_quantum_hamming_knill_spec : Prop :=
  2 ^ 1 * (1 + 3 * 5) = 2 ^ 5 ∧ ∀ n : ℕ, 1 ≤ n → n < 5 → 2 ^ 1 * (1 + 3 * n) > 2 ^ n

theorem target_lemma : lemma_b81_quantum_hamming_knill_spec := by
  constructor
  · norm_num
  · intro n hn hlt
    interval_cases n <;> norm_num

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

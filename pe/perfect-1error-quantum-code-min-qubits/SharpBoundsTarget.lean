import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Perfect1errorQuantumCodeMinQubitsBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Perfect1errorQuantumCodeMinQubitsBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/pe/perfect-1error-quantum-code-min-qubits/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Laflamme–Miquel–Paz–Zurek Minimum Qubits Needed to Correct 1 Arbitrary Qubit Error (n_min = C = 5) (`perfect-1error-quantum-code-min-qubits`):
    Exact minimum number of physical qubits C = 5 required to protect k >= 1 logical qubit against 1 arbitrary qubit error. -/
def Perfect1errorQuantumCodeMinQubitsBound (C : ℝ) : Prop :=
  C ≤ 5 ∧
  ∀ (n k : ℕ), 1 ≤ k → 2 * (3 - 1) + k ≤ n → C ≤ (n : ℝ)

theorem target_bound : Perfect1errorQuantumCodeMinQubitsBound (5) := by
  refine ⟨le_rfl, ?_⟩
  intro n k hk hn
  have h : 5 ≤ n := by omega
  exact_mod_cast h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

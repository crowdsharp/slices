import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Algebra.Order.Group.Unbundled.Abs

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-bqp-chsh-classical-bound-2/ -/



/-!
# CHSH Classical Deterministic Bound: |a(b + b') + a'(b - b')| ≤ 2 for ±1 Variables
CrowdSharp Structural Lemma `lemma-bqp-chsh-classical-bound-2` (BQP & Quantum Complexity — `summit-bell-tsirelson-nonlocality`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-bqp-chsh-classical-bound-2`. -/
def bqp_chsh_classical_bound_2 : Prop :=
  ∀ a a' b b' : ℤ,
    (a = 1 ∨ a = -1) → (a' = 1 ∨ a' = -1) → (b = 1 ∨ b = -1) → (b' = 1 ∨ b' = -1) →
    |a * (b + b') + a' * (b - b')| ≤ 2

theorem target_lemma : bqp_chsh_classical_bound_2 := by
  intro a a' b b' ha ha' hb hb'
  rcases ha with rfl | rfl <;> rcases ha' with rfl | rfl <;>
    rcases hb with rfl | rfl <;> rcases hb' with rfl | rfl <;> decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/cr/b76-crossing-lemma-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Probabilistic Crossing Lemma algebra: for `m ≥ 4*n > 0` and `p = 4*n/m`, `(p*m - 3*n) / p^3 ≥ C * m^3 / n^2` (`C = 1/64`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ m n : ℝ, 0 < n → 4 * n ≤ m →
    let p := 4 * n / m
    C * (m ^ 3 / n ^ 2) ≤ (p * m - 3 * n) / p ^ 3

theorem target_bound : target_pred (1/64) := by
  intro m n hn hm
  have hm₀ : 0 < m := by linarith
  change (1/64:ℝ)*(m^3/n^2) ≤ (((4*n/m)*m-3*n)/((4*n/m)^3))
  apply le_of_eq
  field_simp [hm₀.ne',hn.ne']
  <;> ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

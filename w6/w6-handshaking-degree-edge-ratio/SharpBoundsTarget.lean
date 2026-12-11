/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under w6/w6-handshaking-degree-edge-ratio/ (exclude .lake/) -/

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Classical ∀n Capstone Constant — Euler Handshaking Degree-Sum-to-Edge Ratio (∑ deg(v) = C · |E|, Exact C = 2) (`w6-handshaking-degree-edge-ratio`):
    Exact universal ratio 2 between total vertex degree and edge count in every simple graph. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    C * (G.edgeFinset.card : ℝ) ≤ ((∑ v : Fin n, G.degree v : ℕ) : ℝ)

theorem target_bound : target_pred 2 := by
  refine ⟨by norm_num, ?_⟩
  intro n G hG
  rw [G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

#print axioms target_bound

end SharpBounds

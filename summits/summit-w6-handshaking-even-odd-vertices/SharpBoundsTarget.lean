/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.Summits.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds.Summits` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-w6-handshaking-even-odd-vertices`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-w6-handshaking-even-odd-vertices/ (exclude .lake/) -/

import Mathlib.Combinatorics.SimpleGraph.DegreeSum

open scoped Classical

namespace SharpBounds.Summits

/-- Classical ∀n Capstone Summit — Euler's Handshaking Lemma (Sum of Degrees Equals 2|E|; Even Number of Odd-Degree Vertices) (`summit-w6-handshaking-even-odd-vertices`):
    Leonhard Euler's 1736 Königsberg foundation: in every finite simple graph G = (V, E), ∑_{v ∈ V} deg(v) = 2|E|, forcing the count of odd-degree vertices to be even. 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-w6-handshaking-even-odd-vertices/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    (∑ v : Fin n, G.degree v) = 2 * G.edgeFinset.card

theorem target_theorem : target_conjecture := by
  intro n G hG
  exact G.sum_degrees_eq_twice_card_edges

#print axioms target_theorem

end SharpBounds.Summits

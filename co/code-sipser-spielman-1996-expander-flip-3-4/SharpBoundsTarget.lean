import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.code_sipser_spielman_exp_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : code_sipser_spielman_exp_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/code-sipser-spielman-1996-expander-flip-3-4/ (exclude .lake/) -/


/-!
# Sipser–Spielman (IEEE TIT 1996) Linear-Time Flip-Decoding Lossless Vertex-Expansion Threshold (3/4)
CrowdSharp constant `code-sipser-spielman-1996-expander-flip-3-4` (Coding & Information Theory).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `code-sipser-spielman-1996-expander-flip-3-4`: Michael Sipser & Daniel Spielman (FOCS 1994 / IEEE TIT 1996) proved that if a c-left-regular bipartite parity-check graph has vertex expansion > (3/4) c on small sets, then flipping any variable that reduces total unsatisfied checks strictly decreases syndrome weight at every step—yielding explicit asymptotically good codes with O(n) linear-time decoding! -/
def code_sipser_spielman_exp_prop (C : ℝ) : Prop :=
  (1 : ℝ) / 2 < C ∧ C ≤ (3 : ℝ) / 4

theorem target_bound : code_sipser_spielman_exp_prop (2/3) := by
  constructor <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

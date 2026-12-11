import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.code_rm_bms_capacity_gap_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : code_rm_bms_capacity_gap_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/code-kudekar-abbe-sandon-rm-capacity-gap-0/ (exclude .lake/) -/


/-!
# Kudekar et al. (STOC 2016) & Reeves–Pfister / Abbe–Sandon (FOCS 2023) Reed–Muller BMS Capacity Gap (0)
CrowdSharp constant `code-kudekar-abbe-sandon-rm-capacity-gap-0` (Coding & Information Theory).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `code-kudekar-abbe-sandon-rm-capacity-gap-0`: Shrinivas Kudekar, Santhosh Kumar, Marco Mondelli, Henry Pfister, Eren Şaşoğlu & Rüdiger Urbanke (STOC 2016 / IEEE TIT 2017) used Bourgain–Kahn–Kalai–Katznelson–Linial sharp Boolean threshold theory (owing to RM's doubly transitive AGL(m, 2) automorphism group!) to prove Reed–Muller codes achieve BEC capacity, and Galen Reeves & Henry Pfister / Emmanuel Abbe & Colin Sandon (FOCS 2023) extended it to ALL BMS channels (bit-error & block-error)! -/
def code_rm_bms_capacity_gap_prop (C : ℝ) : Prop :=
  C = 0

theorem target_bound : code_rm_bms_capacity_gap_prop (0) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

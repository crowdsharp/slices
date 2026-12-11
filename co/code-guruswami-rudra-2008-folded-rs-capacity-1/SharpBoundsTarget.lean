import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.code_gr_folded_rs_cap_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : code_gr_folded_rs_cap_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/code-guruswami-rudra-2008-folded-rs-capacity-1/ (exclude .lake/) -/


/-!
# Guruswami–Rudra (STOC 2006 / IEEE TIT 2008) Folded Reed–Solomon List-Decoding Capacity Slope (1 − 1 · R)
CrowdSharp constant `code-guruswami-rudra-2008-folded-rs-capacity-1` (Coding & Information Theory).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `code-guruswami-rudra-2008-folded-rs-capacity-1`: Venkatesan Guruswami & Atri Rudra (STOC 2006 / IEEE TIT 2008, building on Parvaresh–Vardy 2005) proved that folding Reed–Solomon evaluations along cyclic shifts x ↦ γx lets multivariate linear-algebraic interpolation reach the optimal information-theoretic list-decoding capacity 1 − R − ε (with Kopparty–Ron-Zewi–Saraf–Wootters 2018 pinning list size down to O(1/ε))! -/
def code_gr_folded_rs_cap_prop (C : ℝ) : Prop :=
  C = 1

theorem target_bound : code_gr_folded_rs_cap_prop (1) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

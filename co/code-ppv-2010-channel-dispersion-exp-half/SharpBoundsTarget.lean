import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.code_ppv_dispersion_half_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : code_ppv_dispersion_half_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/code-ppv-2010-channel-dispersion-exp-half/ (exclude .lake/) -/


/-!
# Polyanskiy–Poor–Verdú (IEEE TIT 2010) Finite-Blocklength Channel Dispersion Exponent 1/2 (C − √(V/n) Q⁻¹(ε))
CrowdSharp constant `code-ppv-2010-channel-dispersion-exp-half` (Coding & Information Theory).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `code-ppv-2010-channel-dispersion-exp-half`: Yury Polyanskiy, H. Vincent Poor & Sergio Verdú (IEEE TIT 2010, IEEE Information Theory Paper Award) nailed the non-asymptotic second-order coding rate R*(n, ε) = C − √(V/n) Q⁻¹(ε) + O(log n / n) via the meta-converse (Neyman–Pearson hypothesis testing) and RCU bound—explaining why optimal scaling exponent μ* = 1 / (1/2) = 2! -/
def code_ppv_dispersion_half_prop (C : ℝ) : Prop :=
  C = (1 : ℝ) / 2

theorem target_bound : code_ppv_dispersion_half_prop (1/2) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

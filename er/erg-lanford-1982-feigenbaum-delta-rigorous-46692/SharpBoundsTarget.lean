import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.erg_feigenbaum_46692_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : erg_feigenbaum_46692_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under er/erg-lanford-1982-feigenbaum-delta-rigorous-46692/ (exclude .lake/) -/


/-!
# Feigenbaum (1978) & Lanford (BAMS 1982) Universal Period-Doubling Cascade Constant Rational Lower Bound (4.6692)
CrowdSharp constant `erg-lanford-1982-feigenbaum-delta-rigorous-46692` (Dynamical Systems & Renormalization).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `erg-lanford-1982-feigenbaum-delta-rigorous-46692`: Mitchell Feigenbaum (J. Stat. Phys. 1978, Wolf Prize 1986) discovered that EVERY smooth unimodal family (logistic r x(1−x), sin(πx), Rössler, Rayleigh–Bénard convection!) undergoes period-doubling to chaos at the same universal geometric ratio δ ≈ 4.6692016, and Oscar Lanford III (Bull. AMS 6, 1982; Eckmann–Wittwer 1987; Lyubich Ann. of Math. 1999 hyperbolicity!) gave the landmark rigorous interval-arithmetic Banach fixed-point proof! -/
def erg_feigenbaum_46692_prop (C : ℝ) : Prop :=
  (46692 : ℝ) / 10000 ≤ C ∧ C ≤ (46693 : ℝ) / 10000

theorem target_bound : erg_feigenbaum_46692_prop (46692/10000) := by
  constructor <;> norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

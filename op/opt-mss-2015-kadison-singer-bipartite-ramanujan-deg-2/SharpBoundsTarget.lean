import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.opt_mss_kadison_singer_r2_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : opt_mss_kadison_singer_r2_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under op/opt-mss-2015-kadison-singer-bipartite-ramanujan-deg-2/ (exclude .lake/) -/


/-!
# Marcus–Spielman–Srivastava (Ann. of Math. 2015) Interlacing-Families Kadison–Singer Weaver KS₂ Minimum Paving Partition Count (2)
CrowdSharp constant `opt-mss-2015-kadison-singer-bipartite-ramanujan-deg-2` (Spectral Graph Theory, Random Matrices & Convex Geometry).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `opt-mss-2015-kadison-singer-bipartite-ramanujan-deg-2`: Richard Kadison & Isadore Singer (AJM 1959) asked whether every pure state on the diagonal Masa ℓ^∞(ℕ) ⊂ B(ℓ²) extends uniquely to B(ℓ²); Nik Weaver (2004) proved KS is equivalent to partitioning rank-1 decompositions ∑ u_i u_i* = I_d with ‖u_i‖² ≤ δ into r ≥ 2 subsets of bounded operator norm < 1 − η, and Adam Marcus, Daniel Spielman & Nikhil Srivastava (Ann. of Math. 182:327–350, 2015, Pólya Prize 2014) stunned operator algebras and CS by proving KS₂ (r = 2 subsets!) via expected real-rooted mixed characteristic polynomials! -/
def opt_mss_kadison_singer_r2_prop (C : ℝ) : Prop :=
  C = 2

theorem target_bound : opt_mss_kadison_singer_r2_prop (2) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

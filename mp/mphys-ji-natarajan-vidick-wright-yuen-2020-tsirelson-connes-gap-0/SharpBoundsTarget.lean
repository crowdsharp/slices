import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.NormNum.Inv
import Mathlib.Tactic.NormNum.OfScientific

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.mphys_tsirelson_chsh_cstar_gap0_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : mphys_tsirelson_chsh_cstar_gap0_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under mp/mphys-ji-natarajan-vidick-wright-yuen-2020-tsirelson-connes-gap-0/ (exclude .lake/) -/


/-!
# Tsirelson (1980) CHSH Tensor-vs-Commuting Gap (0 at 2×2 CHSH: 2√2 = 2√2) vs. MIP* = RE Connes-Embedding Separation
CrowdSharp constant `mphys-ji-natarajan-vidick-wright-yuen-2020-tsirelson-connes-gap-0` (Quantum Information, Operator Algebras & Mathematical Physics).
-/

namespace SharpBounds

/-- Locked CrowdSharp specification for `mphys-ji-natarajan-vidick-wright-yuen-2020-tsirelson-connes-gap-0`: Boris Tsirelson (Lett. Math. Phys. 4, 1980) proved via the C*-algebraic identity (A₁B₁ + A₁B₂ + A₂B₁ − A₂B₂)² = 4I − [A₁,A₂][B₁,B₂] ≤ 8I that EVEN commuting-operator Haag–Kastler algebraic QFT correlations obey |S| ≤ 2√2 (matching finite 2-qubit singlets with gap 0!), before Zhengfeng Ji, Anand Natarajan, Thomas Vidick, John Wright & Henry Yuen (arXiv:2001.04383 / CACM, MIP* = RE) proved that for larger nonlocal games C_q closure is STRICTLY smaller than C_qc—refuting Tsirelson's Problem and Alain Connes's 1976 von Neumann II₁-factor Embedding Conjecture! -/
def mphys_tsirelson_chsh_cstar_gap0_prop (C : ℝ) : Prop :=
  C = 0

theorem target_bound : mphys_tsirelson_chsh_cstar_gap0_prop (0) := by
  rfl

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

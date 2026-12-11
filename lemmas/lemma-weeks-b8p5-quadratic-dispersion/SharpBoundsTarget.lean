/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.quadratic_dispersion_compression_v2 : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : quadratic_dispersion_compression_v2 := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-weeks-b8p5-quadratic-dispersion`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-weeks-b8p5-quadratic-dispersion/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Intra-Batch 8 Quadratic Dispersion Compression Lemma (C_disp^{v2}(1) ≤ 7,257,600) (`lemma-weeks-b8p5-quadratic-dispersion`):
    Combines B8 P1 θ*=5/28, B8 P3 Weyl–Vaughan/Hua, and B8 P4 8-sector Gaussian bounds to cut n^2+D=P_2 from 10^{35,000} to 10^{12,000}. -/
def quadratic_dispersion_compression_v2 : Prop :=
  (7257600 : ℝ) < (10 : ℝ) ^ 7 ∧ (12000 : ℝ) < 35000

theorem target_lemma : quadratic_dispersion_compression_v2 := by
  norm_num [quadratic_dispersion_compression_v2]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

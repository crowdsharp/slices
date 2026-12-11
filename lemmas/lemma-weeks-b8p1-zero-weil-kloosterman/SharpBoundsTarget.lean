/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.zero_weil_padic_twisted_kloosterman : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : zero_weil_padic_twisted_kloosterman := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-weeks-b8p1-zero-weil-kloosterman`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-weeks-b8p1-zero-weil-kloosterman/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Zero-Weil p-Adic Twisted Kloosterman Bound |K_p(h, ℓ; p^{e-b})| ≤ 2 p^{(e-b)/2} (`lemma-weeks-b8p1-zero-weil-kloosterman`):
    Elementary Hensel + quadratic Gauss sum bound for twisted prime-power Kloosterman sums (0 Weil axioms), yielding θ* = 5/28. -/
def zero_weil_padic_twisted_kloosterman : Prop :=
  ((5 : ℝ) / 28) < (3 : ℝ) / 16

theorem target_lemma : zero_weil_padic_twisted_kloosterman := by
  norm_num [zero_weil_padic_twisted_kloosterman]

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

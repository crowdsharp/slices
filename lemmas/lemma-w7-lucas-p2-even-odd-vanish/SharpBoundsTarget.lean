/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_w7_lucas_p2_even_odd_vanish_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_w7_lucas_p2_even_odd_vanish_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-w7-lucas-p2-even-odd-vanish`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-w7-lucas-p2-even-odd-vanish/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Lucas

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Classical ∀n Capstone Lemma — Lucas Mod-2 Zero Criterion: C(2a, 2b + 1) Is Always Even (`lemma-w7-lucas-p2-even-odd-vanish`):
    Certifies the classic p = 2 specialization of Lucas's theorem (since C(0, 1) = 0). -/
def lemma_w7_lucas_p2_even_odd_vanish_spec : Prop :=
  ∀ (a b : ℕ), 2 ∣ Nat.choose (2 * a) (2 * b + 1)



theorem target_lemma : lemma_w7_lucas_p2_even_odd_vanish_spec  := by
  intro a b
  haveI : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat
    (p := 2) (n := 2*a) (k := 2*b+1)
  have ha : (2*a) % 2 = 0 := by omega
  have hb : (2*b+1) % 2 = 1 := by omega
  simp only [ha, hb, Nat.choose_eq_zero_of_lt (by decide : 0 < 1), zero_mul] at h
  exact Nat.dvd_iff_mod_eq_zero.mpr h

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

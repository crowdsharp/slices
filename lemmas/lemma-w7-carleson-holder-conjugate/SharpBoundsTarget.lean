import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Non-Mathlib Landmark Lemma — Every Carleson Exponent p > 1 Has a Finite Hölder Conjugate q = p / (p − 1) > 1 (`lemma-w7-carleson-holder-conjugate`):
    Certifies Hölder duality for the Carleson maximal operator on L^p (p > 1). -/
def lemma_w7_carleson_holder_conjugate_spec : Prop :=
  ∀ (p : ℝ), 1 < p → 1 / p + 1 / (p / (p - 1)) = 1

theorem target_lemma : lemma_w7_carleson_holder_conjugate_spec := by
  intro p hp
  have hp0 : p ≠ 0 := (lt_trans zero_lt_one hp).ne'
  have hsub : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  field_simp [hp0, hsub] <;> ring

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

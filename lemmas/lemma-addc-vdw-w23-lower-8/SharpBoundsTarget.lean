import Mathlib.Tactic.IntervalCases


/-!
# Van der Waerden W(2; 3) > 8 Witness 2-Coloring Avoiding Monochromatic 3-APs
CrowdSharp Structural Lemma `lemma-addc-vdw-w23-lower-8` (Additive Combinatorics — `summit-schur-vdw-ramsey`).
-/

namespace CrowdSharp.Lemmas

/-- Locked CrowdSharp lemma specification for `lemma-addc-vdw-w23-lower-8`. -/
def addc_vdw_w23_lower_8 : Prop :=
  let col : ℕ → Bool := fun n => n = 1 || n = 4 || n = 5 || n = 8
  ∀ a d : ℕ, 1 ≤ a → 1 ≤ d → a + 2 * d ≤ 8 →
    ¬ (col a = col (a + d) ∧ col (a + d) = col (a + 2 * d))

theorem target_lemma : addc_vdw_w23_lower_8 := by
  intro a d ha hd h
  have ha' : a ≤ 8 := by omega
  have hd' : d ≤ 4 := by omega
  interval_cases a <;> interval_cases d <;> first | omega | decide

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

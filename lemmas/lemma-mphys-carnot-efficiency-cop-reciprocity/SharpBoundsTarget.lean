import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Carnot Heat-Engine Efficiency η = 1 − T_C/T_H & Refrigerator COP = T_C/(T_H − T_C) Exact Reciprocity ((1 − η) / η = COP_fridge!)
CrowdSharp Stage 0 structural lemma `lemma-mphys-carnot-efficiency-cop-reciprocity` feeding `summit-classical-mechanics-optics-circuits`.
-/

namespace SharpBounds

/-- Locked CrowdSharp lemma specification for `lemma-mphys-carnot-efficiency-cop-reciprocity`. -/
def lemma_statement : Prop :=
  ∀ tc th : ℝ, 0 < tc → tc < th → (1 - (1 - tc / th)) / (1 - tc / th) = tc / (th - tc)

theorem target_lemma : lemma_statement := by
  intro tc th hc hct
  have hh : th ≠ 0 := ne_of_gt (hc.trans hct)
  have hd : th - tc ≠ 0 := sub_ne_zero.mpr (ne_of_gt hct)
  have hf : 1 - tc / th = (th - tc) / th := by field_simp
  rw [hf]
  field_simp
  ring

end SharpBounds

#print axioms SharpBounds.target_lemma

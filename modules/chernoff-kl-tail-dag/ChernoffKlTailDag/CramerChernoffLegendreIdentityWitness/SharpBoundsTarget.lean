import ChernoffKlTailDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open scoped Classical

namespace ChernoffKlTailDag.CramerChernoffLegendreIdentityWitness


theorem cramer_chernoff_id_ok : ChernoffKlTailDag.Specs.CramerChernoffLegendreIdentityWitnessSpec := by
  intro p a hp hpa ha
  let A := a / p
  let B := (1 - a) / (1 - p)
  have hp1 : 0 < 1 - p := by linarith
  have ha1 : 0 < 1 - a := sub_pos.mpr ha
  have hA : 0 < A := div_pos (hp.trans_le hpa) hp
  have hB : 0 < B := div_pos ha1 hp1
  have hAl : 1 ≤ A := (le_div_iff₀ hp).mpr (by simpa using hpa)
  have hBl : B ≤ 1 := (div_le_iff₀ hp1).mpr (by linarith)
  have hratio : 0 < A / B := div_pos hA hB
  refine ⟨Real.log (A / B), Real.log_nonneg ((le_div_iff₀ hB).mpr (by simpa using hBl.trans hAl)), ?_⟩
  have hsum : 1 - p + p * (A / B) = B⁻¹ := by
    dsimp [A, B]
    field_simp [hp.ne', hp1.ne', ha1.ne']
    <;> ring
  have hexp : B⁻¹ = Real.exp (-Real.log B) := by rw [Real.exp_neg, Real.exp_log hB]
  rw [Real.exp_log hratio, hsum, hexp, ← Real.exp_add,
    Real.log_div hA.ne' hB.ne']
  congr 1
  change -(Real.log A - Real.log B) * a + -Real.log B =
    -(a * Real.log A + (1 - a) * Real.log B)
  ring

end ChernoffKlTailDag.CramerChernoffLegendreIdentityWitness

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

namespace CrowdSharp.Pareto

/-- 2D Pareto Frontier Specification: Constant-Weight Code Trade-off (w/n, log₂ A(n, 4, w) / n) -/
noncomputable def pareto_pred (x y : ℝ) : Prop :=
  0 < x ∧ x < 1 ∧ 0 < y ∧ ∃ (n w : ℕ) (C : Finset (Fin n → Bool)), 4 ≤ n ∧ 1 ≤ w ∧ (w : ℝ) / (n : ℝ) ≤ x ∧ y ≤ Real.log (C.card : ℝ) / ((n : ℝ) * Real.log 2) ∧ (∀ u ∈ C, (Finset.univ.filter (fun i => u i = true)).card = w) ∧ (∀ u ∈ C, ∀ v ∈ C, u ≠ v → 4 ≤ (Finset.univ.filter (fun i => u i ≠ v i)).card)

end CrowdSharp.Pareto

namespace CrowdSharp.Pareto

private def lineMask : Fin 12 → ℕ :=
  ![7, 56, 448, 73, 146, 292, 273, 98, 140, 161, 266, 84]

private def affineLine (t : Fin 12) (i : Fin 9) : Bool :=
  decide (lineMask t / 2 ^ i.val % 2 = 1)

private theorem affineLineWeight :
    ∀ t : Fin 12, (Finset.univ.filter (fun i => affineLine t i = true)).card = 3 := by
  decide +kernel

private theorem affineLineDistance :
    ∀ t u : Fin 12, t ≠ u →
      4 ≤ (Finset.univ.filter (fun i => affineLine t i ≠ affineLine u i)).card := by
  decide +kernel

theorem target_point : pareto_pred (1/3 : ℝ) (199/500 : ℝ) := by
  classical
  let C := (Finset.univ : Finset (Fin 12)).image affineLine
  have hinj : Function.Injective affineLine := by
    intro t u he
    by_contra hne
    have hd := affineLineDistance t u hne
    simp [he] at hd
  have hc : C.card = 12 := by
    simp [C, Finset.card_image_of_injective _ hinj]
  refine ⟨by norm_num, by norm_num, by norm_num, 9, 3, C, by decide, by decide,
    by norm_num, ?_, ?_, ?_⟩
  · rw [hc]
    norm_num only [Nat.cast_ofNat]
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    apply (le_div_iff₀ (mul_pos (by norm_num) hlog2)).2
    have hpow : (2 : ℝ)^1791 ≤ (12 : ℝ)^500 := by
      exact_mod_cast (by decide +kernel : (2 : ℕ)^1791 ≤ (12 : ℕ)^500)
    have hlog := Real.log_le_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog
    norm_num at hlog
    linarith
  · intro v hv
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    exact affineLineWeight t
  · intro v hv z hz hne
    obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hz
    exact affineLineDistance t u (fun h => hne (congrArg affineLine h))

end CrowdSharp.Pareto

set_option pp.fullNames true in
#print axioms CrowdSharp.Pareto.target_point

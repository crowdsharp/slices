import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

open MeasureTheory
open scoped ENNReal

def target_conjecture : Prop :=
  -- Formalizes the open upper-bound side of Conway & Romik's Ambidextrous Moving Sofa Problem:
  -- Every measurable planar body S <= R^2 admitting rigid-motion trajectories around BOTH a unit-width right-turn L-corridor
  -- (from y in [0,1] into x in [0,1] rotating 0 -> -pi/2) AND a left-turn L-corridor (from y in [0,1] into x in [-1,0] or y >= 0)
  -- has area <= 1645 / 1000 (Romik's algebraic constant ~ 1.6449552)!
  let LcorrR : Set (Fin 2 → ℝ) := {p | (p 0 ≤ 1 ∧ p 1 ≤ 1) ∧ (0 ≤ p 1 ∨ 0 ≤ p 0) ∧ ¬(p 0 < 0 ∧ p 1 < 0)}
  ∀ S : Set (Fin 2 → ℝ),
    MeasurableSet S → IsConnected S →
    (∃ (txR tyR : ℝ → ℝ), Continuous txR ∧ Continuous tyR ∧
      txR 0 = -2 ∧ tyR 0 = 0 ∧ txR 1 = 0 ∧ tyR 1 = -2 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ S,
        let θ := -(Real.pi / 2) * t
        (fun i : Fin 2 =>
          if i = 0 then Real.cos θ * p 0 - Real.sin θ * p 1 + txR t
          else Real.sin θ * p 0 + Real.cos θ * p 1 + tyR t) ∈ LcorrR) →
    (∃ (txL tyL : ℝ → ℝ), Continuous txL ∧ Continuous tyL ∧
      txL 0 = -2 ∧ tyL 0 = 0 ∧ txL 1 = 0 ∧ tyL 1 = -2 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ p ∈ S,
        let θ := (Real.pi / 2) * t
        (fun i : Fin 2 =>
          if i = 0 then Real.cos θ * p 0 - Real.sin θ * p 1 + txL t
          else -(Real.sin θ * p 0 + Real.cos θ * p 1) + 1 + tyL t) ∈ LcorrR) →
    (MeasureTheory.volume S).toReal ≤ (1645 / 1000 : ℝ)

private abbrev box (a b c d : ℝ) : Set (Fin 2 → ℝ) :=
  Set.Icc ![a, c] ![b, d]

private theorem mem_box {a b c d : ℝ} {p : Fin 2 → ℝ} :
    p ∈ box a b c d ↔ (a ≤ p 0 ∧ c ≤ p 1) ∧ (p 0 ≤ b ∧ p 1 ≤ d) := by
  simp [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]

private theorem volume_box (a b c d : ℝ) :
    volume (box a b c d) = ENNReal.ofReal (b - a) * ENNReal.ofReal (d - c) := by
  rw [box, Real.volume_Icc_pi, Fin.prod_univ_two]
  simp

/- The endpoint obstruction is specific to the locked translations. The
   endpoint box and null horizontal segment were recorded by albenweeks
   and ChubbyChaCha in CrowdSharp dead ends 2390 and 2643. The set and
   measure calculations below reuse ChubbyChaCha's lock diagnostic. -/
theorem target_theorem : target_conjecture := by
  intro S _ _ hright hleft
  obtain ⟨txR, tyR, _, _, hxR0, hyR0, _, _, right⟩ := hright
  obtain ⟨txL, tyL, _, _, hxL0, hyL0, hxL1, hyL1, left⟩ := hleft
  let W := box (-2) (-1) 0 1 ∪ box (-2) 3 0 0
  have hW : volume W ≤ 1 := by
    dsimp [W]
    apply (measure_union_le _ _).trans
    rw [volume_box, volume_box]
    norm_num [ENNReal.ofReal_one]
  have hS : S ⊆ W := by
    intro p hp
    have hr0 := right 0 (by norm_num) p hp
    have hl0 := left 0 (by norm_num) p hp
    have hl1 := left 1 (by norm_num) p hp
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [Set.mem_ofPred_eq, ite_eq_left trivial, ite_eq_right h10, mul_zero, Real.cos_zero, Real.sin_zero,
      one_mul, zero_mul, sub_zero, zero_add, hxR0, hyR0, add_zero] at hr0
    simp only [Set.mem_ofPred_eq, ite_eq_left trivial, ite_eq_right h10, mul_zero, Real.cos_zero, Real.sin_zero,
      one_mul, zero_mul, sub_zero, zero_add, hxL0, hyL0, add_zero] at hl0
    simp only [Set.mem_ofPred_eq, ite_eq_left trivial, ite_eq_right h10, mul_one, Real.cos_pi_div_two,
      Real.sin_pi_div_two, zero_mul, one_mul, zero_add, sub_zero, add_zero, hxL1, hyL1] at hl1
    have hylo : 0 ≤ p 1 := by linarith only [hl0.1.2]
    have hxlo : -2 ≤ p 0 := by linarith only [hl1.1.2]
    by_cases h0 : p 1 = 0
    · exact Or.inr (mem_box.mpr ⟨⟨hxlo, hylo⟩,
        ⟨by linarith only [hr0.1.1], h0.le⟩⟩)
    · have hxhi : p 0 ≤ -1 := by
        rcases hl1.2.1 with hh | hh
        · linarith only [hh]
        · have hypos := lt_of_le_of_ne hylo (Ne.symm h0)
          linarith only [hh, hypos]
      exact Or.inl (mem_box.mpr ⟨⟨hxlo, hylo⟩, ⟨hxhi, hr0.1.2⟩⟩)
  have hArea := ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ⊤)
    ((measure_mono hS).trans hW)
  exact (by simpa using hArea : (volume S).toReal ≤ 1).trans (by norm_num)

#print axioms target_theorem

end SharpBounds

import ErdosUlamRationalDag.Specs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Topology.Algebra.Order.Field

open scoped Classical

namespace ErdosUlamRationalDag.UnitAxisNormalizedErdosUlamGate


theorem unit_axis_erdos_ulam_gate_ok : ErdosUlamRationalDag.Specs.UnitAxisNormalizedErdosUlamGateSpec := by

  intro gate
  rintro ⟨S, hS, distRat⟩
  obtain ⟨p, hp⟩ := hS.nonempty
  have hne : ({p}ᶜ : Set (Fin 2 → ℝ)).Nonempty := by
    refine ⟨fun i => p i + 1, ?_⟩
    change (fun i => p i + 1) ≠ p
    intro he
    have h := congrFun he (0 : Fin 2)
    change p 0 + 1 = p 0 at h
    linarith
  obtain ⟨q, hqp, hq⟩ := hS.inter_open_nonempty _ isClosed_singleton.isOpen_compl hne
  have hpq : q ≠ p := hqp
  obtain ⟨r, hr⟩ := distRat q hq p hp
  let a := q 0 - p 0
  let b := q 1 - p 1
  let d := a^2 + b^2
  have hdr : d = (r : ℝ)^2 := hr
  have hd : d ≠ 0 := by
    intro hd0
    have hs : a^2 + b^2 = 0 := hd0
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    apply hpq
    funext i
    fin_cases i
    · exact sub_eq_zero.mp ha
    · exact sub_eq_zero.mp hb
  let f (x : Fin 2 → ℝ) (i : Fin 2) :=
    if i = 0 then (a * (x 0 - p 0) + b * (x 1 - p 1))/d
    else (a * (x 1 - p 1) - b * (x 0 - p 0))/d
  have hF : Continuous f := by
    apply continuous_pi
    intro i
    by_cases hi : i = 0
    · simp only [f, hi, ite_true]
      fun_prop
    · simp only [f, hi, ite_false]
      fun_prop
  have hOnto : Function.Surjective f := by
    intro y
    let x (i : Fin 2) :=
      if i = 0 then p 0 + a*y 0 - b*y 1 else p 1 + b*y 0 + a*y 1
    refine ⟨x, ?_⟩
    funext i
    fin_cases i
    · simp only [f, x, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      apply (div_eq_iff hd).mpr
      dsimp [d]
      ring
    · simp only [f, x, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
      apply (div_eq_iff hd).mpr
      dsimp [d]
      ring
  have hFp : f p = fun _ : Fin 2 => (0 : ℝ) := by
    funext i
    by_cases hi : i = 0 <;> simp [f, hi]
  have hFq : f q = fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0 := by
    funext i
    by_cases hi : i = 0
    · simp only [f, hi, ite_true]
      apply (div_eq_iff hd).mpr
      dsimp [d, a, b]
      ring
    · simp only [f, hi, ite_false]
      apply (div_eq_iff hd).mpr
      dsimp [d, a, b]
      ring
  apply gate
  refine ⟨f '' S, hOnto.denseRange.dense_image hF hS, ⟨p, hp, hFp⟩, ⟨q, hq, hFq⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  obtain ⟨s, hs⟩ := distRat x hx y hy
  have hDist :
      (f x 0 - f y 0)^2 + (f x 1 - f y 1)^2 =
        ((x 0-y 0)^2 + (x 1-y 1)^2) / d := by
    simp only [f, ite_eq_left rfl, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)]
    field_simp
    dsimp [d]
    ring
  refine ⟨s/r, ?_⟩
  rw [hDist, hs, hdr, Rat.cast_div, div_pow]


end ErdosUlamRationalDag.UnitAxisNormalizedErdosUlamGate

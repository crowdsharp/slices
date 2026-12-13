import TverbergRadonHullDag.Specs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace TverbergRadonHullDag.RadonTwoPartConvexHullEliminator

open Finset

theorem radon_two_part_ok : Specs.RadonTwoPartConvexHullEliminatorSpec := by
  classical
  intro d pts
  let I := Fin (1 * (d + 1) + 1)
  let lift (i : I) : ℝ × (Fin d → ℝ) := (1, pts i)
  have hd : ¬LinearIndependent ℝ lift := by
    intro h
    have hb := h.fintype_card_le_finrank
    rw [Module.finrank_prod, Module.finrank_self, Module.finrank_pi] at hb
    simp [I] at hb
    omega
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hd
  have htotal : ∑ i : I, c i = 0 := by
    simpa [lift, smul_eq_mul, Prod.fst_sum] using congrArg Prod.fst hc
  have hmoment (j : Fin d) : ∑ i : I, c i * pts i j = 0 := by
    simpa [lift, smul_eq_mul, Prod.snd_sum, Finset.sum_apply, Pi.smul_apply] using congrArg (fun x => x.2 j) hc
  let pos : Finset I := univ.filter fun i => 0 < c i
  let nonpos : Finset I := univ.filter fun i => ¬0 < c i
  let mass := ∑ i ∈ pos, c i
  have hm : (∑ i ∈ nonpos, c i) = -mass := by
    have hs := sum_filter_add_sum_filter_not univ (fun i => 0 < c i) c
    change mass + (∑ i ∈ nonpos, c i) = _ at hs
    linarith
  have hp (i : I) (hi : i ∈ pos) : 0 < c i := (mem_filter.mp hi).2
  have hn (i : I) (hi : i ∈ nonpos) : c i ≤ 0 := le_of_not_gt (mem_filter.mp hi).2
  have hmass : 0 < mass := by
    by_cases hi : 0 < c i₀
    · exact lt_of_lt_of_le hi (single_le_sum (fun i h => (hp i h).le) (mem_filter.mpr ⟨mem_univ _, hi⟩))
    · have hneg : c i₀ < 0 := lt_of_le_of_ne (le_of_not_gt hi) hi₀
      have hs : 0 < ∑ i ∈ nonpos, -c i :=
        sum_pos' (fun i hi => neg_nonneg.mpr (hn i hi))
          ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi⟩, neg_pos.mpr hneg⟩
      rw [sum_neg_distrib, hm, neg_neg] at hs
      exact hs
  let part (i : I) : Fin 2 := if 0 < c i then 0 else 1
  let w (i : I) := |c i| / mass
  let x (j : Fin d) := (∑ i ∈ pos, c i * pts i j) / mass
  have hpart₀ : univ.filter (fun i => part i = 0) = pos := by
    ext i
    by_cases hi : 0 < c i <;> simp [part, pos, hi]
  have hpart₁ : univ.filter (fun i => part i = 1) = nonpos := by
    ext i
    by_cases hi : 0 < c i <;> simp [part, nonpos, hi]
  have hwp (i : I) (hi : i ∈ pos) : w i = c i / mass := by
    simp [w, abs_of_pos (hp i hi)]
  have hwn (i : I) (hi : i ∈ nonpos) : w i = -(c i / mass) := by
    change |c i| / mass = _
    rw [abs_of_nonpos (hn i hi), neg_div]
  refine ⟨part, w, x, fun i => div_nonneg (abs_nonneg _) hmass.le, ?_, ?_⟩
  · intro q
    fin_cases q
    · change (∑ i ∈ univ.filter (fun i => part i = 0), w i) = 1
      rw [hpart₀, sum_congr rfl hwp, ← sum_div]
      exact div_self hmass.ne'
    · change (∑ i ∈ univ.filter (fun i => part i = 1), w i) = 1
      rw [hpart₁, sum_congr rfl hwn, sum_neg_distrib, ← sum_div, hm, neg_div, neg_neg]
      exact div_self hmass.ne'
  · intro q j
    have hsplit := sum_filter_add_sum_filter_not univ (fun i => 0 < c i) (fun i => c i * pts i j)
    change (∑ i ∈ pos, c i * pts i j) + (∑ i ∈ nonpos, c i * pts i j) = _ at hsplit
    have hn_moment : (∑ i ∈ nonpos, c i * pts i j) = -(∑ i ∈ pos, c i * pts i j) := by
      linarith [hmoment j]
    fin_cases q
    · change (∑ i ∈ univ.filter (fun i => part i = 0), w i * pts i j) = x j
      rw [hpart₀, show (∑ i ∈ pos, w i * pts i j) =
          ∑ i ∈ pos, (c i * pts i j) / mass from
        sum_congr rfl (fun i hi => by rw [hwp i hi, div_mul_eq_mul_div]), ← sum_div]
    · change (∑ i ∈ univ.filter (fun i => part i = 1), w i * pts i j) = x j
      rw [hpart₁, show (∑ i ∈ nonpos, w i * pts i j) =
          ∑ i ∈ nonpos, -((c i * pts i j) / mass) from
        sum_congr rfl (fun i hi => by rw [hwn i hi, neg_mul, div_mul_eq_mul_div]),
        sum_neg_distrib, ← sum_div, hn_moment, neg_div, neg_neg]

#print axioms radon_two_part_ok
end TverbergRadonHullDag.RadonTwoPartConvexHullEliminator

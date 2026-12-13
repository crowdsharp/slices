import Tutte5flowDag.Specs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.SplitIfs

open scoped Classical

namespace Tutte5flowDag.SmallEdgesUpToTwoBridgelessEliminator

private def crosses {n m : ℕ} (u v : Fin m → Fin n) (S : Finset (Fin n)) (e : Fin m) : Prop :=
  (u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S)

private def crossingEdges {n m : ℕ} (u v : Fin m → Fin n) (S : Finset (Fin n)) : Finset (Fin m) :=
  Finset.univ.filter fun e => (u e ∈ S ∧ v e ∉ S) ∨ (u e ∉ S ∧ v e ∈ S)

private theorem crossesBoth {n : ℕ} (u v : Fin 2 → Fin n) (S : Finset (Fin n))
    (h0 : crosses u v S 0) (hcut : (crossingEdges u v S).card ≠ 1) :
    crosses u v S 1 := by
  classical
  by_contra hn
  have he : crossingEdges u v S = ({0} : Finset (Fin 2)) := by
    ext e
    fin_cases e
    · simpa [crossingEdges, crosses] using h0
    · simpa [crossingEdges, crosses] using hn
  exact hcut (by simp [he])
theorem small_edges_two_5flow_ok : Tutte5flowDag.Specs.SmallEdgesUpToTwoBridgelessEliminatorSpec := by
  intro n m u v hm hloop hcut
  interval_cases m
  · exact ⟨fun _ => 1, fun e => Fin.elim0 e, fun x => by simp⟩
  · let S : Finset (Fin n) := {u 0}
    have h0 : crosses u v S 0 := by simp [crosses, S, Ne.symm (hloop 0)]
    apply (hcut S ?_).elim
    have he : crossingEdges u v S = ({0} : Finset (Fin 1)) := by
      ext e
      fin_cases e
      simpa [crossingEdges, crosses] using h0
    change (crossingEdges u v S).card = 1
    simp [he]
  · let x := u 0
    let y := v 0
    have hxy : x ≠ y := hloop 0
    have hx : crosses u v ({x} : Finset (Fin n)) 0 := by
      change (x ∈ ({x} : Finset (Fin n)) ∧ y ∉ ({x} : Finset (Fin n))) ∨
        (x ∉ ({x} : Finset (Fin n)) ∧ y ∈ ({x} : Finset (Fin n)))
      simp [Ne.symm hxy]
    have hy : crosses u v ({y} : Finset (Fin n)) 0 := by
      change (x ∈ ({y} : Finset (Fin n)) ∧ y ∉ ({y} : Finset (Fin n))) ∨
        (x ∉ ({y} : Finset (Fin n)) ∧ y ∈ ({y} : Finset (Fin n)))
      simp [hxy]
    have hₓ := crossesBoth u v _ hx (hcut {x})
    have hᵧ := crossesBoth u v _ hy (hcut {y})
    simp only [crosses, Finset.mem_singleton] at hₓ hᵧ
    have ep : (u 1 = x ∧ v 1 = y) ∨ (u 1 = y ∧ v 1 = x) := by grind
    rcases ep with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · refine ⟨fun e => if e = 0 then 1 else -1, ?_, ?_⟩
      · intro e
        dsimp only
        split_ifs <;> decide
      · intro w
        simp [Finset.sum_filter, Fin.sum_univ_two, hu, hv, x, y]
        split_ifs <;> decide
    · refine ⟨fun _ => 1, fun _ => (by decide : (1 : ℤ) ≠ 0 ∧ |(1 : ℤ)| < 5), ?_⟩
      intro w
      change (∑ e ∈ Finset.univ.filter (fun e => u e = w), (1 : ℤ)) =
        ∑ e ∈ Finset.univ.filter (fun e => v e = w), (1 : ℤ)
      simp only [Finset.sum_filter, Fin.sum_univ_two, hu, hv, x, y]
      exact add_comm _ _

end Tutte5flowDag.SmallEdgesUpToTwoBridgelessEliminator

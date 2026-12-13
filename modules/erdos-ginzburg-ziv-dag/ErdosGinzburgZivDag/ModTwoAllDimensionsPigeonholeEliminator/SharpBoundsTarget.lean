import ErdosGinzburgZivDag.Specs
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace ErdosGinzburgZivDag.ModTwoAllDimensionsPigeonholeEliminator

open Specs

theorem mod_two_all_dim_egz_ok : ModTwoAllDimensionsPigeonholeEliminatorSpec := by
  intro d _ f
  let parity (i : Fin (4 ^ d * (2 - 1) + 1)) (j : Fin d) : Fin 2 :=
    ⟨f i j % 2, Nat.mod_lt _ (by decide)⟩
  have hle : 2 ^ d ≤ 4 ^ d := Nat.pow_le_pow_left (by decide) _
  have hdup : ∃ i j, i ≠ j ∧ parity i = parity j := by
    by_contra h
    have hinj : Function.Injective parity := by
      intro i j hij
      by_contra hne
      exact h ⟨i, j, hne, hij⟩
    have hc := Fintype.card_le_of_injective parity hinj
    simp only [Fintype.card_pi_const, Fintype.card_fin, Nat.reduceSub, Nat.mul_one] at hc
    omega
  obtain ⟨i, j, hij, hp⟩ := hdup
  have hi : i ∉ ({j} : Finset _) := by simpa
  refine ⟨{i, j}, by rw [Finset.card_insert_of_notMem hi, Finset.card_singleton], ?_⟩
  intro t
  rw [Finset.sum_insert hi, Finset.sum_singleton]
  have he := congrArg Fin.val (congrFun hp t)
  change f i t % 2 = f j t % 2 at he
  omega

#print axioms mod_two_all_dim_egz_ok

end ErdosGinzburgZivDag.ModTwoAllDimensionsPigeonholeEliminator

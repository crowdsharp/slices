import ErdosGyarfasCyclesDag.Specs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.FinCases

open scoped Classical

namespace ErdosGyarfasCyclesDag.CherryPigeonholeFourCycleEliminator


private theorem four_cycle_of_edges {n : ℕ} {adj : Fin n → Fin n → Bool}
    (u v w z : Fin n) (huv : u ≠ v) (huw : u ≠ w) (huz : u ≠ z)
    (hvw : v ≠ w) (hvz : v ≠ z) (hwz : w ≠ z)
    (euv : adj u v = true) (evw : adj v w = true) (ewz : adj w z = true)
    (ezu : adj z u = true) : Specs.HasPowerOfTwoCycle n adj := by
  let four : Fin 4 → Fin n := ![u,v,w,z]
  have hinj : Function.Injective four := by
    intro i j eq
    fin_cases i <;> fin_cases j <;>
      simp [four, huv, huw, huz, hvw, hvz, hwz, Ne.symm huv, Ne.symm huw, Ne.symm huz,
        Ne.symm hvw, Ne.symm hvz, Ne.symm hwz] at eq ⊢
  have hedges (i : Fin 4) : adj (four i) (four (i+1)) = true := by
    fin_cases i
    · exact euv
    · exact evw
    · exact ewz
    · exact ezu
  let wrap (i : ℕ) : Fin 4 := ⟨i % 4, Nat.mod_lt _ (by decide)⟩
  refine ⟨2, fun i => four (wrap i), by decide, ?_, ?_⟩
  · intro i j hi hj eq
    change i < 4 at hi
    change j < 4 at hj
    have he := congrArg Fin.val (hinj eq)
    change i % 4 = j % 4 at he
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at he
  · intro i _
    change adj (four (wrap i)) (four (wrap ((i+1)%4))) = true
    have hw : wrap ((i+1)%4) = wrap i + 1 := by
      apply Fin.ext
      change ((i+1)%4)%4 = (i%4+1)%4
      omega
    rw [hw]
    exact hedges _

theorem cherry_pigeonhole_c4_ok : ErdosGyarfasCyclesDag.Specs.CherryPigeonholeFourCycleEliminatorSpec := by

  intro n adj hloop hsym hmany
  let neighbors (u : Fin n) := Finset.univ.filter (fun v => adj u v = true)
  let cherries : Finset (Σ _ : Fin n, Fin n × Fin n) :=
    Finset.univ.sigma (fun u => (neighbors u).offDiag)
  let ends : Finset (Fin n × Fin n) := Finset.univ.offDiag
  have hcard : ends.card < cherries.card := by
    simpa only [ends, cherries, neighbors, Finset.card_sigma, Finset.offDiag_card,
      Finset.card_univ, Fintype.card_fin, Nat.mul_sub_one] using hmany
  have hMap : Set.MapsTo (fun c : Σ _ : Fin n, Fin n × Fin n => c.2) cherries ends := by
    intro c hc
    have he := (Finset.mem_sigma.mp hc).2
    exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, (Finset.mem_offDiag.mp he).2.2⟩
  obtain ⟨⟨u,v,z⟩, hu, ⟨w,v',z'⟩, hw, hne, he⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hMap
  have hv : v = v' := congrArg Prod.fst he
  have hz : z = z' := congrArg Prod.snd he
  subst v'
  subst z'
  have huw : u ≠ w := by
    intro he
    subst w
    exact hne rfl
  obtain ⟨hvu, hzu, hvz⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hu).2
  obtain ⟨hvw, hzw, _⟩ := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hw).2
  have huv : adj u v = true := (Finset.mem_filter.mp hvu).2
  have huz : adj u z = true := (Finset.mem_filter.mp hzu).2
  have hwv : adj w v = true := (Finset.mem_filter.mp hvw).2
  have hwz : adj w z = true := (Finset.mem_filter.mp hzw).2
  have no_self {a b : Fin n} (hh : adj a b = true) : a ≠ b := by
    rintro rfl
    have hf := hloop a
    rw [hf] at hh
    cases hh
  exact four_cycle_of_edges u v w z (no_self huv) huw (no_self huz)
    (no_self hwv).symm hvz (no_self hwz) huv ((hsym v w).trans hwv) hwz ((hsym z u).trans huz)


end ErdosGyarfasCyclesDag.CherryPigeonholeFourCycleEliminator

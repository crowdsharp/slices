import RamseyR55ExactDag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Bits

namespace RamseyR55ExactDag.ExooFortyTwoRamseyLowerWitness

open Specs

/- Exoo (1989), "A lower bound for R(5,5)", doi:10.1002/jgt.3190130113.
   The 42-vertex graph6 data are distributed in ajprjx/ramsey-55 at
   ae55d005010cc0bc1489d15f518561d1eb8e9993. The certificate below uses
   a kernel-checked search restricted to increasing monochromatic paths
   through the candidate sets. Each extension must meet every selected vertex. -/

private def rowMask : Fin 42 → Nat :=
  ![1653258022940, 3306520240184, 2214977192048, 306769002720, 63782191552, 127765709696, 255531419392, 510257532416, 1020515064832, 2038882646016, 4086355226624, 3766074007552, 3134101504000, 1904516235264, 3843392208896, 3151366062080, 1767112441856, 3534224883712, 4319670697984, 4241294884864, 1885520003072, 3771040006144, 3144033501184, 1890020491264, 3780040982528, 3162035453952, 1926024396800, 3852048793600, 3306051076096, 2214055641088, 30064771072, 60129542144, 120259084288, 240518168576, 481036337152, 962072674304, 1924145348608, 3848290697216, 3298534883328, 2199023255552, 0, 0]

private def edge (u v : Fin 42) : Bool :=
  if u = v then false else (rowMask (min u v)).testBit (max u.val v.val)

private def exooGraph : SimpleGraph (Fin 42) where
  Adj := fun u v => edge u v = true
  symm := ⟨fun {u v} h => by simpa only [edge, eq_comm, min_comm v u, max_comm v.val u.val]
    using h⟩
  loopless := ⟨fun u h => by simp [edge] at h⟩

private def extensions (color : Bool) (u : Fin 42) (vertices : List (Fin 42)) :
    List (Fin 42) :=
  vertices.filter (fun v => decide (u < v) && (edge u v == color))

private def noMono (color : Bool) : Nat → List (Fin 42) → Bool
  | 0, _ => false
  | k + 1, xs => xs.all (fun u => noMono color k (extensions color u xs))

private theorem checkedNoMono (color : Bool) (k : Nat) (xs : List (Fin 42))
    (h : noMono color k xs = true)
    (S : Finset (Fin 42)) (hcard : S.card = k) (hsub : ∀ u ∈ S, u ∈ xs)
    (hmono : ∀ u ∈ S, ∀ v ∈ S, u < v → edge u v = color) : False := by
  induction k generalizing xs S with
  | zero => cases h
  | succ k ih =>
    have hn : S.Nonempty := Finset.card_pos.mp (by omega)
    let u := S.min' hn
    have hu : u ∈ S := Finset.min'_mem S hn
    have hnext : noMono color k (extensions color u xs) = true :=
      (List.all_eq_true.mp h) u (hsub u hu)
    refine ih _ hnext (S.erase u) (by rw [Finset.card_erase_of_mem hu]; omega) ?_ ?_
    · intro v hv
      obtain ⟨hne, hvS⟩ := Finset.mem_erase.mp hv
      have huv : u < v := lt_of_le_of_ne (Finset.min'_le S v hvS) (Ne.symm hne)
      simp [extensions, hsub v hvS, huv, hmono u hu v hvS huv]
    · intro v hv w hw hvw
      exact hmono v (Finset.mem_of_mem_erase hv) w (Finset.mem_of_mem_erase hw) hvw

private def vertices : List (Fin 42) := List.finRange 42

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16000 in
private theorem redCheck : noMono true 5 vertices = true := by rfl

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 16000 in
private theorem blueCheck : noMono false 5 vertices = true := by rfl

theorem exoo_42_r55_lower_ok : ExooFortyTwoRamseyLowerWitnessSpec := by
  refine ⟨exooGraph, ?_⟩
  intro h
  rcases h with ⟨S, hs, hS⟩ | ⟨S, hs, hS⟩
  · refine checkedNoMono true 5 vertices redCheck S hs (fun u _ => by simp [vertices]) ?_
    intro u hu v hv huv
    exact hS u hu v hv (ne_of_lt huv)
  · refine checkedNoMono false 5 vertices blueCheck S hs (fun u _ => by simp [vertices]) ?_
    intro u hu v hv huv
    have hne : edge u v ≠ true := hS u hu v hv (ne_of_lt huv)
    simpa using hne

#print axioms exoo_42_r55_lower_ok

end RamseyR55ExactDag.ExooFortyTwoRamseyLowerWitness

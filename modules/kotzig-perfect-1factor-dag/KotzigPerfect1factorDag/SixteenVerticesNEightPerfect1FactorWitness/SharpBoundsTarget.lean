import KotzigPerfect1factorDag.Specs
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.FinCases

namespace KotzigPerfect1factorDag.SixteenVerticesNEightPerfect1FactorWitness

open KotzigPerfect1factorDag.Specs

/- The sixteen-vertex matching and color tables are from ChubbyChaCha's
   CrowdSharp record 30771. Connectivity is independently checked by
   alternating the two involutions, starting at vertex zero. -/
private def rows : Array ℕ := #[233389546905732548380103055, 1334706939897563947553289165, 2498911363217031928899236742, 3969532137825547546783384002, 4953616569659515471988555982, 6328160439471959941035868161, 7643165357487564524828758152, 8861426642872754219977814604, 10077936200523639210946634571, 11182266543979790519143031562, 12534766341351094312362889923, 13676890589519027342524596489, 14972315545405394731308176004, 16175172620209322712020595015, 17624642429593652253858750981]
private def colors : Array ℕ := #[77707141347628472903151936, 1279086770285499144834408453, 2653040625630810432738165123, 3930284618024263622584201482, 5203264105832061015563457228, 6212382243800709031490274126, 7661001070244010087956144130, 8765043055497133029905666253, 10099087911715428827291730822, 11298036038262768259432710603, 12516372632944743618938438409, 13737633273774356646798348936, 14855885023182818378453135943, 16151259433676783749138784769, 17332067695299295875749941380, 274785884255585795461357632]

private def entry (t : Array ℕ) (i j : ℕ) : ℕ :=
  ((t[i]?.getD 0) >>> (6 * j)) &&& 63

private def fact (c : Fin 15) (u : Fin 16) : Fin 16 :=
  Fin.ofNat 16 (entry rows c.val u.val)

private def color (u v : Fin 16) : Fin 15 :=
  Fin.ofNat 15 (entry colors u.val v.val)

private theorem involutive : ∀ c u, fact c u ≠ u ∧ fact c (fact c u) = u := by decide

private theorem color_correct : ∀ u v : Fin 16, u ≠ v → fact (color u v) u = v := by decide

private theorem color_unique : ∀ (c : Fin 15) (u : Fin 16),
    color u (fact c u) = c := by decide

private def alternating (a b : Fin 15) (u : Fin 16) : Fin 16 := fact a (fact b u)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem reaches_zero (a : Fin 15) : ∀ b, a ≠ b → ∀ v : Fin 16,
    ∃ k : Fin 8, ((alternating a b)^[k.val]) 0 = v ∨
      fact b (((alternating a b)^[k.val]) 0) = v := by
  fin_cases a <;> decide

theorem n8_k16_p1f_ok : SixteenVerticesNEightPerfect1FactorWitnessSpec := by
  let σ (c : Fin 15) : Equiv.Perm (Fin 16) :=
    ⟨fact c, fact c, fun u => (involutive c u).2, fun u => (involutive c u).2⟩
  refine ⟨σ, involutive, ?_, ?_⟩
  · intro u v huv
    refine ⟨color u v, color_correct u v huv, ?_⟩
    intro c hc
    change fact c u = v at hc
    exact (color_unique c u).symm.trans (congrArg (color u) hc)
  · intro a b hab u v
    let step (x y : Fin 16) := fact a x = y ∨ fact b x = y
    change Relation.ReflTransGen step u v
    have reversible : Symmetric step := by
      intro x y h
      rcases h with h | h
      · exact Or.inl (h ▸ (involutive a x).2)
      · exact Or.inr (h ▸ (involutive b x).2)
    letI : Std.Symm step := ⟨reversible⟩
    have at_root (k : ℕ) : Relation.ReflTransGen step 0 (((alternating a b)^[k]) 0) := by
      induction k with
      | zero => exact .refl
      | succ k ih =>
        rw [Function.iterate_succ_apply']
        exact (ih.tail (Or.inr rfl)).tail (Or.inl rfl)
    have to_vertex (w : Fin 16) : Relation.ReflTransGen step 0 w := by
      obtain ⟨k, h | h⟩ := reaches_zero a b hab w
      · exact h ▸ at_root k.val
      · exact h ▸ (at_root k.val).tail (Or.inr rfl)
    exact (symm (to_vertex u)).trans (to_vertex v)

#print axioms n8_k16_p1f_ok

end KotzigPerfect1factorDag.SixteenVerticesNEightPerfect1FactorWitness

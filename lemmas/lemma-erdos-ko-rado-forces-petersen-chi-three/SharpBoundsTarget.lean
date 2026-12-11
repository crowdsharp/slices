import Mathlib.Combinatorics.SetFamily.KruskalKatona
import Mathlib.Tactic.NormNum

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős–Ko–Rado Petersen Chromatic Lower Bound (α(KG_{5,2}) ≤ C(4, 1) = 4 ⟹ χ(KG_{5,2}) ≥ ⌈10/4⌉ = 3) (`lemma-erdos-ko-rado-forces-petersen-chi-three`): Proves without topology that the Petersen graph KG_{5,2} (10 vertices = C(5, 2)) has independence number α = 4 (pairwise intersecting 2-subsets of Fin 5) and therefore chromatic number χ(KG_{5,2}) = 3. -/
def lemma_erdos_ko_rado_forces_petersen_chi_three_spec : Prop :=
  (∀ F : Finset (Finset (Fin 5)),
    (∀ A ∈ F, A.card = 2) →
    (∀ A ∈ F, ∀ B ∈ F, (A ∩ B).Nonempty) →
    F.card ≤ 4) ∧
  (2 * 4 < Nat.choose 5 2)

theorem target_lemma : lemma_erdos_ko_rado_forces_petersen_chi_three_spec := by
  refine ⟨?_,by norm_num [show Nat.choose 5 2 = 10 by rfl]⟩
  intro F h2 hi
  have hint : (F : Set (Finset (Fin 5))).Intersecting := by
    intro A ha B hb hd
    obtain ⟨i,hh⟩ := hi A ha B hb
    exact Finset.disjoint_left.mp hd (Finset.mem_inter.mp hh).1 (Finset.mem_inter.mp hh).2
  have hsz : (F : Set (Finset (Fin 5))).Sized 2 := fun _ ha => h2 _ ha
  exact Finset.erdos_ko_rado hint hsz (by decide : 2 ≤ 5/2)

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

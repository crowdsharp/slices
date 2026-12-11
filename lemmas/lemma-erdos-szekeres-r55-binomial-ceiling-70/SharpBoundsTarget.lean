import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_erdos_szekeres_r55_binomial_ceiling_70/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős–Szekeres Binomial Ramsey Upper Bound (R(5, 5) ≤ C(8, 4) = 70) (`lemma-erdos-szekeres-r55-binomial-ceiling-70`): Applies the Erdős–Szekeres neighborhood pigeonhole recursion R(s, t) ≤ R(s − 1, t) + R(s, t − 1) to prove R(5, 5) ≤ C(8, 4) = 70 unconditionally. -/
def lemma_erdos_szekeres_r55_binomial_ceiling_70_spec : Prop :=
  ∀ G : SimpleGraph (Fin 70),
    (∃ S : Finset (Fin 70), S.card = 5 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → G.Adj u v) ∨
    (∃ S : Finset (Fin 70), S.card = 5 ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.Adj u v)

private def monochromatic {V : Type} (red : V → V → Bool) (color : Bool)
    (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → red u v = color

private theorem insertMonochromatic {V : Type} [DecidableEq V] (red : V → V → Bool)
    (hsym : ∀ x y, red x y = red y x) {color : Bool} {s : Finset V} {z : V}
    (hs : monochromatic red color s) (hz : ∀ w ∈ s, red z w = color) :
    monochromatic red color (insert z s) := by
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with huz | huS
  · rcases Finset.mem_insert.mp hv with hvz | hvS
    · exact False.elim (huv (huz.trans hvz.symm))
    · rw [huz]
      exact hz v hvS
  · rcases Finset.mem_insert.mp hv with hvz | hvS
    · rw [hvz, hsym u z]
      exact hz u huS
    · exact hs u huS v hvS huv

private theorem ramseyBinomial {V : Type} [DecidableEq V] (red : V → V → Bool)
    (hsym : ∀ x y, red x y = red y x) (a b : ℕ) (s : Finset V)
    (hlarge : (a + b).choose a ≤ s.card) :
    (∃ A : Finset V, A ⊆ s ∧ A.card = a + 1 ∧ monochromatic red true A) ∨
    (∃ B : Finset V, B ⊆ s ∧ B.card = b + 1 ∧ monochromatic red false B) := by
  classical
  have hsng (z : V) (color : Bool) : monochromatic red color ({z} : Finset V) := by
    intro u hu v hv huv
    exact False.elim (huv ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm))
  induction a generalizing b s with
  | zero =>
    simp only [Nat.zero_add, Nat.choose_zero_right] at hlarge
    obtain ⟨z, hz⟩ := Finset.one_le_card.mp hlarge
    exact Or.inl ⟨{z}, Finset.singleton_subset_iff.mpr hz, Finset.card_singleton _, hsng z true⟩
  | succ a ihA =>
    induction b generalizing s with
    | zero =>
      simp only [Nat.add_zero, Nat.choose_self] at hlarge
      obtain ⟨z, hz⟩ := Finset.one_le_card.mp hlarge
      exact Or.inr ⟨{z}, Finset.singleton_subset_iff.mpr hz, Finset.card_singleton _, hsng z false⟩
    | succ b ihB =>
      have hpos : 0 < ((a + 1) + (b + 1)).choose (a + 1) := Nat.choose_pos (by omega)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (hpos.trans_le hlarge)
      let U := s.erase z
      let R := U.filter (fun w => red z w = true)
      let B := U.filter (fun w => ¬ red z w = true)
      have hsplit : R.card + B.card = U.card := Finset.card_filter_add_card_filter_not _
      have hsize : U.card = s.card - 1 := Finset.card_erase_of_mem hz
      have hPascal : ((a + 1) + (b + 1)).choose (a + 1) =
          (a + (b + 1)).choose a + ((a + 1) + b).choose (a + 1) := by
        rw [show (a + 1) + (b + 1) = (a + (b + 1)) + 1 by omega, Nat.choose_succ_succ',
          show a + (b + 1) = (a + 1) + b by omega]
      have hUs : U ⊆ s := Finset.erase_subset z s
      have hRU : R ⊆ U := Finset.filter_subset _ _
      have hBU : B ⊆ U := Finset.filter_subset _ _
      have hRz : z ∉ R := fun hm => Finset.notMem_erase z s (hRU hm)
      have hBz : z ∉ B := fun hm => Finset.notMem_erase z s (hBU hm)
      by_cases hr : (a + (b + 1)).choose a ≤ R.card
      · rcases ihA (b + 1) R hr with ⟨A, hAR, hcard, hcolor⟩ | ⟨T, hTR, hcard, hcolor⟩
        · have hzA : z ∉ A := fun h => hRz (hAR h)
          refine Or.inl ⟨insert z A, Finset.insert_subset_iff.mpr ⟨hz, hAR.trans (hRU.trans hUs)⟩,
            ?_, insertMonochromatic red hsym hcolor ?_⟩
          · rw [Finset.card_insert_of_notMem hzA, hcard]
          · intro w hw
            exact (Finset.mem_filter.mp (hAR hw)).2
        · exact Or.inr ⟨T, hTR.trans (hRU.trans hUs), hcard, hcolor⟩
      · have hb : ((a + 1) + b).choose (a + 1) ≤ B.card := by omega
        rcases ihB B hb with ⟨A, hAB, hcard, hcolor⟩ | ⟨T, hTB, hcard, hcolor⟩
        · exact Or.inl ⟨A, hAB.trans (hBU.trans hUs), hcard, hcolor⟩
        · have hzT : z ∉ T := fun h => hBz (hTB h)
          refine Or.inr ⟨insert z T, Finset.insert_subset_iff.mpr ⟨hz, hTB.trans (hBU.trans hUs)⟩,
            ?_, insertMonochromatic red hsym hcolor ?_⟩
          · rw [Finset.card_insert_of_notMem hzT, hcard]
          · intro w hw
            simpa using (Finset.mem_filter.mp (hTB hw)).2

theorem target_lemma : lemma_erdos_szekeres_r55_binomial_ceiling_70_spec := by
  intro G
  classical
  let red (u v : Fin 70) := decide (G.Adj u v)
  have hr (u v : Fin 70) : red u v = red v u :=
    decide_eq_decide.mpr ⟨fun h => h.symm, fun h => h.symm⟩
  have hsize : (4+4 : ℕ).choose 4 ≤ (Finset.univ : Finset (Fin 70)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    decide
  rcases ramseyBinomial red hr 4 4 Finset.univ hsize with ⟨A,_,ha,hA⟩ | ⟨B,_,hb,hB⟩
  · exact Or.inl ⟨A,ha,fun u hu v hv hne => of_decide_eq_true (hA u hu v hv hne)⟩
  · exact Or.inr ⟨B,hb,fun u hu v hv hne => of_decide_eq_false (hB u hu v hv hne)⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

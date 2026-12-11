/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_graham_pollak_star_decomposition_upper/ -/

import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Disjoint
import Mathlib.Data.Finset.Card

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Constructive Star Biclique Partition of K_n into Exactly n − 1 Bicliques (`lemma-graham-pollak-star-decomposition-upper`): Constructs an explicit partition of E(K_n) (n ≥ 2) into n − 1 edge-disjoint complete bipartite stars A_r = {r}, B_r = {j : j > r}, proving Graham–Pollak's n − 1 bound is tight for every n ≥ 2. -/
def lemma_graham_pollak_star_decomposition_upper_spec : Prop :=
  ∀ n : ℕ, 2 ≤ n →
    ∃ (A B : Fin (n - 1) → Finset (Fin n)),
      (∀ r : Fin (n - 1), Disjoint (A r) (B r)) ∧
      (∀ u v : Fin n, u < v →
        (Finset.univ.filter (fun r : Fin (n - 1) =>
          (u ∈ A r ∧ v ∈ B r) ∨ (v ∈ A r ∧ u ∈ B r))).card = 1)

private theorem stars (n : ℕ) (hn : 2≤n) :
    ∃ (A B : Fin (n-1) → Finset (Fin n)),
      (∀ r, Disjoint (A r) (B r)) ∧
      (∀ u v : Fin n, u<v → (Finset.univ.filter (fun r : Fin (n-1) =>
        (u∈A r ∧ v∈B r) ∨ (v∈A r ∧ u∈B r))).card=1) := by
  let f (r : Fin (n-1)) : Fin n := ⟨r.val,by have := r.isLt; omega⟩
  let A (r : Fin (n-1)) : Finset (Fin n) := {f r}
  let B (r : Fin (n-1)) : Finset (Fin n) := Finset.univ.filter (fun v => f r<v)
  refine ⟨A,B,?_,?_⟩
  · intro r
    apply Finset.disjoint_left.mpr
    intro v hA hB
    have he : v=f r := Finset.mem_singleton.mp hA
    have hlt := (Finset.mem_filter.mp hB).2
    exact (lt_irrefl _) (he ▸ hlt)
  · intro u v huv
    have hval : u.val < v.val := huv
    let j : Fin (n-1) := ⟨u.val,by have := v.isLt; omega⟩
    have he : (Finset.univ.filter (fun r : Fin (n-1) =>
        (u∈A r ∧ v∈B r) ∨ (v∈A r ∧ u∈B r))) = {j} := by
      ext r
      simp only [A,B,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      constructor
      · rintro (⟨h,_⟩|⟨h,hh⟩)
        · apply Fin.ext
          exact (congrArg Fin.val h).symm
        · rw [← h] at hh
          exact False.elim (lt_asymm huv hh)
      · rintro rfl
        exact Or.inl ⟨Fin.ext rfl,huv⟩
    rw [he,Finset.card_singleton]

theorem target_lemma : lemma_graham_pollak_star_decomposition_upper_spec := stars

#print axioms target_lemma

end CrowdSharp.Lemmas

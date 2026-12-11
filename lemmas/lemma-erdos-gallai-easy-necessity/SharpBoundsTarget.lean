/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_erdos_gallai_easy_necessity/ -/

import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Lattice.Basic

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Erdős–Gallai Necessity: Top-k Vertex Degree Sum ≤ k(k − 1) + ∑_{i > k} min(d_i, k) (`lemma-erdos-gallai-easy-necessity`): Splits ∑_{u∈S} deg(u) into internal directed edges inside S (at most |S|(|S|−1) = k(k−1)) plus edges from S to V \ S (each v ∉ S sends at most min(deg(v), k) edges into S). -/
def lemma_erdos_gallai_easy_necessity_spec : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n)),
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    let deg := fun u : Fin n => (Finset.univ.filter (fun v => adj u v = true)).card
    (∑ u ∈ S, deg u) ≤ S.card * (S.card - 1) + (∑ v ∈ Finset.univ \ S, min (deg v) S.card)

private theorem prefix_bound (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n))
    (hl : ∀ u, adj u u=false) (hs : ∀ u v, adj u v=adj v u) :
    let deg (u : Fin n) := (Finset.univ.filter (fun v => adj u v=true)).card
    (∑ u ∈ S, deg u) ≤ S.card*(S.card-1) + ∑ v ∈ Finset.univ \ S, min (deg v) S.card := by
  let T := Finset.univ \ S
  let deg (u : Fin n) := (Finset.univ.filter (fun v => adj u v=true)).card
  let into (A : Finset (Fin n)) (u : Fin n) := (A.filter (fun v => adj u v=true)).card
  change (∑ u ∈ S, deg u) ≤ S.card*(S.card-1) + ∑ v ∈ T, min (deg v) S.card
  have hsplit (u : Fin n) : deg u = into S u + into T u := by
    have he : (∑ v ∈ T, if adj u v=true then (1:ℕ) else 0) +
        (∑ v ∈ S, if adj u v=true then (1:ℕ) else 0) =
          ∑ v : Fin n, if adj u v=true then (1:ℕ) else 0 :=
      Finset.sum_sdiff (Finset.subset_univ S)
    simp only [Finset.sum_boole,Nat.cast_id] at he
    exact he.symm.trans (Nat.add_comm _ _)
  have hSwap : (∑ u ∈ S, into T u) = ∑ v ∈ T, into S v := by
    calc
      _ = ∑ u ∈ S, ∑ v ∈ T, if adj u v=true then (1:ℕ) else 0 := by
        exact Finset.sum_congr rfl (fun u _ => (Finset.sum_boole (R:=ℕ) _ T).symm)
      _ = ∑ v ∈ T, ∑ u ∈ S, if adj u v=true then (1:ℕ) else 0 := Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro v _
        calc
          _ = ∑ u ∈ S, if adj v u=true then (1:ℕ) else 0 :=
            Finset.sum_congr rfl (fun u _ => by rw [hs u v])
          _ = _ := Finset.sum_boole (R:=ℕ) (fun u => adj v u=true) S
  have hInside : (∑ u ∈ S, into S u) ≤ S.card*(S.card-1) := by
    calc
      _ ≤ ∑ _u ∈ S, (S.card-1) := by
        apply Finset.sum_le_sum
        intro u hu
        have hsub : (S.filter fun v => adj u v=true) ⊆ S.erase u := by
          intro v hv
          obtain ⟨hS,hadj⟩ := Finset.mem_filter.mp hv
          have hne : v≠u := by
            rintro rfl
            rw [hl] at hadj
            contradiction
          exact Finset.mem_erase.mpr ⟨hne,hS⟩
        exact (Finset.card_le_card hsub).trans_eq (Finset.card_erase_of_mem hu)
      _ = _ := by simp [nsmul_eq_mul]
  have hOutside : (∑ v ∈ T, into S v) ≤ ∑ v ∈ T, min (deg v) S.card := by
    apply Finset.sum_le_sum
    intro v _
    apply le_min
    · apply Finset.card_le_card
      exact Finset.filter_subset_filter _ (Finset.subset_univ S)
    · exact Finset.card_filter_le _ _
  calc
    _ = (∑ u ∈ S, into S u) + (∑ v ∈ T, into S v) := by
      simp_rw [hsplit,Finset.sum_add_distrib,hSwap]
    _ ≤ _ := Nat.add_le_add hInside hOutside

theorem target_lemma : lemma_erdos_gallai_easy_necessity_spec := prefix_bound

#print axioms target_lemma

end CrowdSharp.Lemmas

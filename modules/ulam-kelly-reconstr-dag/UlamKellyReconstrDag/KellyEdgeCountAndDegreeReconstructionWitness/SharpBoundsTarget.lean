import UlamKellyReconstrDag.Specs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

namespace UlamKellyReconstrDag.KellyEdgeCountAndDegreeReconstructionWitness

open UlamKellyReconstrDag.Specs

private def edges {n : ℕ} (G : Fin n → Fin n → Bool) : Finset (Fin n × Fin n) :=
  Finset.univ.filter (fun p => G p.1 p.2 = true)

private def deleted {n : ℕ} (G : Fin n → Fin n → Bool) (u : Fin n) :
    Finset (Fin n × Fin n) :=
  (edges G).filter (fun p => p.1 ≠ u ∧ p.2 ≠ u)

private theorem mem_deleted {n : ℕ} {G : Fin n → Fin n → Bool} {u : Fin n}
    {p : Fin n × Fin n} : p ∈ deleted G u ↔ G p.1 p.2 = true ∧ p.1 ≠ u ∧ p.2 ≠ u := by
  simp [deleted, edges]

private theorem deleted_card_eq {n : ℕ} {G H : Fin n → Fin n → Bool} {u w : Fin n}
    (h : CardIso G H u w) : (deleted G u).card = (deleted H w).card := by
  obtain ⟨f, hf⟩ := h
  let i (p : Fin n × Fin n) (hp : p ∈ deleted G u) : Fin n × Fin n :=
    ((f ⟨p.1, (mem_deleted.mp hp).2.1⟩).val, (f ⟨p.2, (mem_deleted.mp hp).2.2⟩).val)
  let j (p : Fin n × Fin n) (hp : p ∈ deleted H w) : Fin n × Fin n :=
    ((f.symm ⟨p.1, (mem_deleted.mp hp).2.1⟩).val, (f.symm ⟨p.2, (mem_deleted.mp hp).2.2⟩).val)
  refine Finset.card_bij' i j ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨hpG, h₁, h₂⟩ := mem_deleted.mp hp
    exact mem_deleted.mpr ⟨(hf ⟨p.1, h₁⟩ ⟨p.2, h₂⟩).symm.trans hpG,
      (f ⟨p.1, h₁⟩).property, (f ⟨p.2, h₂⟩).property⟩
  · intro p hp
    obtain ⟨hpH, h₁, h₂⟩ := mem_deleted.mp hp
    have he := hf (f.symm ⟨p.1, h₁⟩) (f.symm ⟨p.2, h₂⟩)
    refine mem_deleted.mpr ⟨?_, (f.symm ⟨p.1, h₁⟩).property, (f.symm ⟨p.2, h₂⟩).property⟩
    simpa [j, hpH] using he
  · intro p hp
    simp [i, j]
  · intro p hp
    simp [i, j]

private theorem count_cards {n : ℕ} (G : Fin n → Fin n → Bool)
    (diag : ∀ x, G x x = false) : (∑ u : Fin n, (deleted G u).card) =
      (n - 2) * (edges G).card := by
  classical
  have card_as_sum (u : Fin n) :
      (deleted G u).card = ∑ p ∈ edges G, (if p.1 ≠ u ∧ p.2 ≠ u then 1 else 0 : ℕ) :=
    (Finset.sum_boole _ _).symm
  simp_rw [card_as_sum]
  rw [Finset.sum_comm]
  calc
    _ = ∑ _p ∈ edges G, (n - 2) := by
      apply Finset.sum_congr rfl
      intro p hp
      have hne : p.2 ≠ p.1 := by
        intro h
        have htrue := (Finset.mem_filter.mp hp).2
        rw [h, diag] at htrue
        contradiction
      rw [Finset.sum_boole]
      have hf : Finset.univ.filter (fun u => p.1 ≠ u ∧ p.2 ≠ u) =
          ((Finset.univ : Finset (Fin n)).erase p.1).erase p.2 := by
        ext v
        simp [Finset.mem_erase, ne_comm, and_comm]
      rw [hf, Finset.card_erase_of_mem (by simpa using hne),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
      rw [Nat.sub_sub]
      rfl
    _ = _ := by simp [Nat.mul_comm]

private theorem split_incident {n : ℕ} (G : Fin n → Fin n → Bool)
    (diag : ∀ x, G x x = false) (symm : ∀ x y, G x y = G y x) (u : Fin n) :
    (edges G).card = (deleted G u).card +
      2 * (Finset.univ.filter (fun v => G u v = true)).card := by
  classical
  let out := (edges G).filter (fun p => p.1 = u)
  let incoming := (edges G).filter (fun p => p.2 = u)
  let nbr := Finset.univ.filter (fun v => G u v = true)
  have hout : out.card = nbr.card := by
    refine Finset.card_bij' (fun p _ => p.2) (fun v _ => (u, v)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [out, edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [nbr, ← hp.2, hp.1]
    · intro v hv
      simpa [out, edges, nbr] using hv
    · intro p hp
      exact Prod.ext (Finset.mem_filter.mp hp).2.symm rfl
    · intro v _
      rfl
  have hin : incoming.card = nbr.card := by
    refine Finset.card_bij' (fun p _ => p.1) (fun v _ => (v, u)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [incoming, edges, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [nbr, ← hp.2, ← symm p.1 p.2, hp.1]
    · intro v hv
      simpa [incoming, edges, nbr, symm v u] using hv
    · intro p hp
      exact Prod.ext rfl (Finset.mem_filter.mp hp).2.symm
    · intro v _
      rfl
  have hsplit : (edges G).card = (deleted G u).card + out.card + incoming.card := by
    calc
      (edges G).card = ∑ _p ∈ edges G, (1 : ℕ) := by simp
      _ = (deleted G u).card + out.card + incoming.card := by
        unfold deleted out incoming
        rw [Finset.card_eq_sum_ite (Finset.filter_subset (fun p => p.1 ≠ u ∧ p.2 ≠ u) (edges G)),
          Finset.card_eq_sum_ite (Finset.filter_subset (fun p => p.1 = u) (edges G)),
          Finset.card_eq_sum_ite (Finset.filter_subset (fun p => p.2 = u) (edges G))]
        simp only [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro p hp
        by_cases h₁ : p.1 = u <;> by_cases h₂ : p.2 = u
        · have : G u u = true := by simpa [h₁, h₂] using (Finset.mem_filter.mp hp).2
          rw [diag] at this
          contradiction
        all_goals simp [hp, h₁, h₂]
  rw [hsplit, hout, hin]
  change _ = (deleted G u).card + 2 * nbr.card
  omega

theorem kelly_degree_lemma_ok : KellyEdgeCountAndDegreeReconstructionWitnessSpec := by
  classical
  intro n G H π hn diag symm hdeck u
  have cards (v : Fin n) : (deleted G v).card = (deleted H (π v)).card :=
    deleted_card_eq (hdeck v)
  have hsum :
      (∑ v : Fin n, (deleted G v).card) = ∑ w : Fin n, (deleted H w).card := calc
    _ = ∑ v : Fin n, (deleted H (π v)).card := Finset.sum_congr rfl fun v _ => cards v
    _ = _ := Equiv.sum_comp π (fun w => (deleted H w).card)
  rw [count_cards G (fun v => (diag v).1), count_cards H (fun v => (diag v).2)] at hsum
  have he : (edges G).card = (edges H).card := Nat.eq_of_mul_eq_mul_left (by omega) hsum
  have hG := split_incident G (fun v => (diag v).1) (fun x y => (symm x y).1) u
  have hH := split_incident H (fun v => (diag v).2) (fun x y => (symm x y).2) (π u)
  rw [he, hH, cards u] at hG
  omega

#print axioms kelly_degree_lemma_ok

end UlamKellyReconstrDag.KellyEdgeCountAndDegreeReconstructionWitness

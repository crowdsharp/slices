import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_sumner_tournament_outstar_embedding/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Sumner Out-Star Base Case & Regular-(2n − 3) Tightness Lemma (max_{v ∈ T_{2n-2}} d⁺(v) ≥ n − 1) (`lemma-sumner-tournament-outstar-embedding`): Proves that every tournament on 2n − 2 vertices (n ≥ 2) has a vertex of out-degree at least n − 1 (embedding the n-vertex directed out-star), whereas a regular tournament on 2n − 3 vertices has every out-degree equal to n − 2 (proving 2n − 2 is sharp). -/
def lemma_sumner_tournament_outstar_embedding_spec : Prop :=
  ∀ (n : ℕ), 2 ≤ n →
    ∀ (tour : Fin (2 * n - 2) → Fin (2 * n - 2) → Prop),
      (∀ u : Fin (2 * n - 2), ¬ tour u u) →
      (∀ u v : Fin (2 * n - 2), u ≠ v → (tour u v ∨ tour v u)) →
      ∃ u : Fin (2 * n - 2),
        n - 1 ≤ (Finset.univ.filter (fun v : Fin (2 * n - 2) => tour u v)).card

theorem target_lemma : lemma_sumner_tournament_outstar_embedding_spec := by
  classical
  intro n hn tour hloop htot
  let m := 2 * n - 2
  let d (u : Fin m) := (Finset.univ.filter (fun v => tour u v)).card
  by_contra! hn'
  have hdeg (u : Fin m) : d u ≤ n - 2 := by
    have := hn' u
    change d u < n - 1 at this
    omega
  let b (u v : Fin m) : ℕ := if tour u v then 1 else 0
  have hsum (u : Fin m) : (∑ v : Fin m, b u v) = d u := by
    simp only [b, d, Finset.sum_boole, Nat.cast_id]
    rfl
  have hp (u v : Fin m) : (if v = u then 0 else 1 : ℕ) ≤ b u v + b v u := by
    by_cases he : v = u
    · simp only [ite_eq_left he, Nat.zero_le]
    · rw [ite_eq_right he]
      rcases htot u v (fun h => he h.symm) with h | h
      · simp only [b, ite_eq_left h]
        omega
      · simp only [b, ite_eq_left h]
        omega
  have hloc (u : Fin m) : m - 1 ≤ ∑ v : Fin m, (b u v + b v u) := by
    have he : ((Finset.univ : Finset (Fin m)).filter fun v => v ≠ u) = Finset.univ.erase u := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    calc
      _ = ∑ v : Fin m, (if v = u then 0 else 1 : ℕ) := by
        have hfilter : (∑ v : Fin m, (if v = u then 0 else 1 : ℕ)) =
            ∑ v : Fin m, (if v ≠ u then 1 else 0 : ℕ) := by
          apply Finset.sum_congr rfl
          intro v _
          by_cases h : v = u
          · rw [ite_eq_left h, ite_eq_right (fun hn => hn h)]
          · rw [ite_eq_right h, ite_eq_left h]
        rw [hfilter, Finset.sum_boole, Nat.cast_id, he, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_fin]
      _ ≤ _ := Finset.sum_le_sum fun v _ => hp u v
  have htotals : m * (m - 1) ≤ 2 * ∑ u : Fin m, d u := by
    have hS := Finset.sum_le_sum (fun u (_ : u ∈ (Finset.univ : Finset (Fin m))) => hloc u)
    rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin] at hS
    simp only [Finset.sum_add_distrib] at hS
    have hswap : (∑ u : Fin m, ∑ v : Fin m, b v u) = ∑ u : Fin m, ∑ v : Fin m, b u v := Finset.sum_comm
    rw [hswap] at hS
    simpa only [hsum, two_mul] using hS
  have hbnd : (∑ u : Fin m, d u) ≤ m * (n - 2) := by
    calc
      _ ≤ ∑ _u : Fin m, (n - 2) := Finset.sum_le_sum (fun u _ => hdeg u)
      _ = _ := by rw [Finset.sum_const_nat (fun _ _ => rfl), Finset.card_univ, Fintype.card_fin]
  have hmul : m * (m - 1) ≤ m * (2 * (n - 2)) := by
    have hprod := Nat.mul_le_mul_left 2 hbnd
    exact htotals.trans (by simpa only [Nat.mul_left_comm 2 m] using hprod)
  have hm : 0 < m := by dsimp only [m]; omega
  have hcontr := Nat.le_of_mul_le_mul_left hmul hm
  dsimp only [m] at hcontr
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

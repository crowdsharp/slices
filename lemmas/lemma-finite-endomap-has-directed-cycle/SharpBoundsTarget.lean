/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_finite_endomap_has_directed_cycle/ -/

import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Finite Functional Digraph Cycle Lemma (Every f : S → S on Non-Empty Finite S Has a Simple Directed Cycle) (`lemma-finite-endomap-has-directed-cycle`): Iterating f^{t}(x₀) over 0 ≤ t ≤ |S| inside S triggers pigeonhole f^a(x₀) = f^b(x₀) (a < b); choosing minimal b − a ≥ 1 extracts an injective directed top-trading cycle in S! -/
def lemma_finite_endomap_has_directed_cycle_spec : Prop :=
  ∀ (n : ℕ) (S : Finset (Fin n)) (f : Fin n → Fin n),
    S.Nonempty → (∀ x ∈ S, f x ∈ S) →
    ∃ (k : ℕ) (cyc : Fin (k + 1) → Fin n),
      Function.Injective cyc ∧
      (∀ j : Fin (k + 1), cyc j ∈ S) ∧
      (∀ j : Fin (k + 1), f (cyc j) = cyc ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩)

open Function

private theorem cycle (n : ℕ) (S : Finset (Fin n)) (f : Fin n → Fin n)
    (hS : S.Nonempty) (hf : ∀ x ∈ S, f x ∈ S) :
    ∃ (k : ℕ) (cyc : Fin (k + 1) → Fin n),
      Injective cyc ∧ (∀ j, cyc j ∈ S) ∧
      ∀ j, f (cyc j) = cyc ⟨(j.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ := by
  obtain ⟨x, hx⟩ := hS
  have hall (i : ℕ) : f^[i] x ∈ S := by
    induction i with
    | zero => exact hx
    | succ i ih => rw [iterate_succ_apply']; exact hf _ ih
  obtain ⟨i,j,hij,heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (n+1) => f^[i.val] x) (by simp)
  obtain ⟨a,b,hab,he⟩ : ∃ a b : ℕ, a < b ∧ f^[a] x = f^[b] x := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact ⟨i,j,h,heq⟩
    · exact ⟨j,i,h,heq.symm⟩
  let y := f^[a] x
  have hy : y ∈ periodicPts f := by
    refine ⟨b-a, by omega, ?_⟩
    change f^[b-a] (f^[a] x) = f^[a] x
    rw [← iterate_add_apply, Nat.sub_add_cancel hab.le]
    exact he.symm
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (minimalPeriod_pos_of_mem_periodicPts hy).ne'
  refine ⟨k, fun i => f^[i.val] y, ?_, ?_, ?_⟩
  · intro u v huv
    apply Fin.ext
    apply iterate_injOn_Iio_minimalPeriod (x := y) (f := f) (show u.val < minimalPeriod f y by omega)
      (show v.val < minimalPeriod f y by omega) huv
  · intro j
    change f^[j.val] (f^[a] x) ∈ S
    rw [← iterate_add_apply]
    exact hall _
  · intro j
    change f (f^[j.val] y) = f^[((j.val+1)%(k+1))] y
    calc
      _ = f^[j.val+1] y := (iterate_succ_apply' f j.val y).symm
      _ = _ := by
        have hk' : minimalPeriod f y = k+1 := hk
        have he' := iterate_mod_minimalPeriod_eq (f := f) (x := y) (n := j.val+1)
        rw [hk'] at he'
        exact he'.symm

theorem target_lemma : lemma_finite_endomap_has_directed_cycle_spec := cycle

#print axioms target_lemma

end CrowdSharp.Lemmas

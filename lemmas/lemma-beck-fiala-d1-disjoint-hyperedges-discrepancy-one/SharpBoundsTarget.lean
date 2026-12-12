import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Data.Fintype.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_beck_fiala_d1_disjoint_hyperedges_discrepancy_one/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Beck–Fiala Degree-1 Base Case (Pairwise Disjoint Hyperedges Have Discrepancy ≤ 1) (`lemma-beck-fiala-d1-disjoint-hyperedges-discrepancy-one`): When each vertex lies in at most d = 1 hyperedge, the hyperedges are pairwise disjoint and alternating ±1 signs inside each hyperedge achieve discrepancy ≤ 1 = 2(1) − 1. -/
def lemma_beck_fiala_d1_disjoint_hyperedges_discrepancy_one_spec : Prop :=
  ∀ (n m : ℕ) (H : Fin m → Finset (Fin n)),
    (∀ v : Fin n, (Finset.univ.filter (fun j : Fin m => v ∈ H j)).card ≤ 1) →
    ∃ χ : Fin n → ℤ,
      (∀ v : Fin n, χ v = 1 ∨ χ v = -1) ∧
      ∀ j : Fin m, |∑ v ∈ H j, χ v| ≤ 1

theorem target_lemma : lemma_beck_fiala_d1_disjoint_hyperedges_discrepancy_one_spec := by
  intro n m H hd
  classical
  have hp (j : Fin m) := Finset.exists_subset_card_eq (s := H j) (Nat.div_le_self (H j).card 2)
  let A (j : Fin m) := Classical.choose (hp j)
  have hA (j : Fin m) := Classical.choose_spec (hp j)
  let χ (v : Fin n) : ℤ := if ∃ j, v ∈ A j then 1 else -1
  refine ⟨χ, ?_, ?_⟩
  · intro v
    by_cases hv : ∃ j, v ∈ A j <;> simp [χ, hv]
  · intro j
    have he (v : Fin n) (hv : v ∈ H j) : χ v = if v ∈ A j then 1 else -1 := by
      have htest : (∃ k, v ∈ A k) ↔ v ∈ A j := by
        constructor
        · rintro ⟨k,hk⟩
          let S := Finset.univ.filter (fun k => v ∈ H k)
          have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
          have hkS : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hA k).1 hk⟩
          have he := Finset.card_le_one.mp (hd v) k hkS j hjS
          rwa [he] at hk
        · exact fun h => ⟨j,h⟩
      simp only [χ, htest]
    have hF : (H j).filter (fun v => v ∈ A j) = A j :=
      (Finset.filter_mem_eq_inter (s := H j) (t := A j)).trans (Finset.inter_eq_right.mpr (hA j).1)
    have hcard := Finset.card_filter_add_card_filter_not (s := H j) (p := fun v => v ∈ A j)
    rw [hF] at hcard
    have hsum : (∑ v ∈ H j, χ v) = (A j).card - (((H j).filter (fun v => v ∉ A j)).card : ℤ) := by
      calc
        _ = ∑ v ∈ H j, (if v ∈ A j then 1 else -1) := Finset.sum_congr rfl he
        _ = _ := by rw [Finset.sum_ite, hF]; simp [sub_eq_add_neg]
    rw [hsum, abs_le]
    have ha : (A j).card = (H j).card / 2 := (hA j).2
    omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

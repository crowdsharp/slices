import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_frankl_small_set_reduction/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Frankl Union-Closed Reduction: Any Family With a Singleton or Doubleton Satisfies Freq ≥ 1/2 (`lemma-frankl-small-set-reduction`): Classic Poonen / Sarvate–Renaud structural reduction for Frankl's Union-Closed Conjecture: if a finite union-closed family contains a 1-element set {x} or a 2-element set {x, y}, at least one element of that set appears in >= |F|/2 members (forcing every minimal counterexample to have minimum set size >= 3). -/
def lemma_frankl_small_set_reduction_spec : Prop :=
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∀ A ∈ F, ∀ B ∈ F, (A ∪ B) ∈ F) →
    (∃ A ∈ F, A.card = 1 ∨ A.card = 2) →
    ∃ x : Fin n, F.card ≤ 2 * (F.filter (fun B => x ∈ B)).card

theorem target_lemma : lemma_frankl_small_set_reduction_spec := by
  intro n F hUnion hSmall
  obtain ⟨A,hA,hcard⟩ := hSmall
  obtain ⟨x,y,hxy⟩ : ∃ x y : Fin n, A = {x,y} := by
    rcases hcard with h | h
    · obtain ⟨x,hx⟩ := Finset.card_eq_one.mp h
      exact ⟨x,x,by simpa only [Finset.insert_eq_of_mem (Finset.mem_singleton_self x)] using hx⟩
    · obtain ⟨x,y,_,hxy⟩ := Finset.card_eq_two.mp h
      exact ⟨x,y,hxy⟩
  subst A
  let Sx := F.filter (fun A => x ∈ A)
  let Sy := F.filter (fun A => y ∈ A)
  let Empty := F.filter (fun A => x ∉ A ∧ y ∉ A)
  let Both := F.filter (fun A => x ∈ A ∧ y ∈ A)
  have hcardEB : Empty.card ≤ Both.card := by
    apply Finset.card_le_card_of_injOn (fun B => B ∪ {x,y})
    · intro B hB
      obtain ⟨hBF, _⟩ := Finset.mem_filter.mp (show B ∈ Empty from hB)
      exact Finset.mem_filter.mpr ⟨hUnion B hBF _ hA,
        Finset.mem_union_right _ (Finset.mem_insert_self _ _),
        Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self y))⟩
    · intro B hB C hC he
      have hb := (Finset.mem_filter.mp (show B ∈ Empty from hB)).2
      have hc := (Finset.mem_filter.mp (show C ∈ Empty from hC)).2
      ext t
      by_cases ht : t ∈ ({x,y} : Finset (Fin n))
      · simp only [Finset.mem_insert,Finset.mem_singleton] at ht
        rcases ht with rfl | rfl
        · exact iff_of_false hb.1 hc.1
        · exact iff_of_false hb.2 hc.2
      · have hh := congrArg (fun D : Finset (Fin n) => t ∈ D) he
        simp only [Finset.mem_union,ht,or_false] at hh
        exact iff_of_eq hh
  have hbalance : Sx.card+Sy.card+Empty.card = F.card+Both.card := by
    calc
      _ = ∑ B ∈ F, ((if x ∈ B then 1 else 0) + (if y ∈ B then 1 else 0) +
          (if x ∉ B ∧ y ∉ B then 1 else 0) : ℕ) := by
        simp only [Finset.sum_add_distrib,Finset.sum_boole,Sx,Sy,Empty]; rfl
      _ = ∑ B ∈ F, (1+(if x ∈ B ∧ y ∈ B then 1 else 0) : ℕ) := by
        apply Finset.sum_congr rfl
        intro B _
        by_cases hx : x ∈ B <;> by_cases hy : y ∈ B <;> simp [hx,hy]
      _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.sum_boole,nsmul_eq_mul,mul_one,Both]; rfl
  by_cases hfreq : F.card ≤ 2*Sx.card
  · exact ⟨x,hfreq⟩
  · exact ⟨y,show F.card ≤ 2*Sy.card by omega⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_unanimity_game_mobius_basis_expansion/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Ring

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Cooperative Game Unanimity Basis Möbius Expansion (v(S) = ∑_{∅ ≠ T ⊆ S} (∑_{R ⊆ T} (−1)^{|T|−|R|} v(R))) (`lemma-unanimity-game-mobius-basis-expansion`): Boolean lattice inclusion-exclusion expresses every game v (with v(∅) = 0) uniquely as a linear combination of unanimity games u_T(S) = 1_{T ⊆ S}, forcing axiomatic uniqueness of the Shapley value. -/
def lemma_unanimity_game_mobius_basis_expansion_spec : Prop :=
  ∀ (n : ℕ) (v : Finset (Fin n) → ℝ),
    v ∅ = 0 →
    ∀ S : Finset (Fin n),
      v S = ∑ T ∈ S.powerset.erase ∅,
        ∑ R ∈ T.powerset, ((-1 : ℝ) ^ (T.card - R.card)) * v R

private theorem coeff_cancel {α : Type} [DecidableEq α] (S R : Finset α) (hR : R⊆S) :
    (∑ T ∈ S.powerset, if R⊆T then (-1:ℝ)^(T.card-R.card) else 0) =
      if R=S then 1 else 0 := by
  induction S using Finset.induction_on generalizing R with
  | empty =>
    have h : R=∅ := Finset.subset_empty.mp hR
    subst R
    simp
  | @insert a S ha ih =>
    let f (T : Finset α) : ℝ := if R⊆T then (-1:ℝ)^(T.card-R.card) else 0
    change (∑ T ∈ (insert a S).powerset, f T) = _
    rw [Finset.sum_powerset_insert ha]
    by_cases har : a∈R
    · let Q := R.erase a
      have hq : Q⊆S := by
        intro x hx
        obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
        exact (Finset.mem_insert.mp (hR hx')).resolve_left hne
      have hzero : (∑ T ∈ S.powerset, f T)=0 := by
        apply Finset.sum_eq_zero
        intro T hT
        have hno : ¬ R⊆T := fun hh => ha (Finset.mem_powerset.mp hT (hh har))
        simp [f,hno]
      have her (T : Finset α) (hT : T∈S.powerset) :
          f (insert a T) = if Q⊆T then (-1:ℝ)^(T.card-Q.card) else 0 := by
        have haT : a∉T := fun h => ha (Finset.mem_powerset.mp hT h)
        have hiff : R⊆insert a T ↔ Q⊆T := by
          constructor
          · intro h x hx
            obtain ⟨hne,hx'⟩ := Finset.mem_erase.mp hx
            exact (Finset.mem_insert.mp (h hx')).resolve_left hne
          · intro h x hx
            by_cases he : x=a
            · exact Finset.mem_insert.mpr (Or.inl he)
            · exact Finset.mem_insert_of_mem (h (Finset.mem_erase.mpr ⟨he,hx⟩))
        have hcard : Q.card+1=R.card := by
          rw [show Q.card=(R.erase a).card from rfl,Finset.card_erase_of_mem har]
          have hh := Finset.one_le_card.mpr ⟨a,har⟩
          omega
        simp only [f,hiff,Finset.card_insert_of_notMem haT]
        have he : T.card+1-R.card=T.card-Q.card := by omega
        rw [he]
      rw [hzero,zero_add,Finset.sum_congr rfl her,ih Q hq]
      have he : Q=S ↔ R=insert a S := by
        constructor
        · intro hh
          calc R = insert a Q := (Finset.insert_erase har).symm
               _ = _ := by rw [hh]
        · intro hh
          dsimp [Q]
          rw [hh,Finset.erase_insert ha]
      simp only [he]
    · have hNo : R≠insert a S := by
        intro h
        exact har (h.symm ▸ Finset.mem_insert_self _ _)
      have hterm (T : Finset α) (hT : T∈S.powerset) : f (insert a T) = -f T := by
        have haT : a∉T := fun h => ha (Finset.mem_powerset.mp hT h)
        have he : R⊆insert a T ↔ R⊆T := by
          constructor
          · intro h x hx
            exact (Finset.mem_insert.mp (h hx)).resolve_left (fun he => har (he ▸ hx))
          · intro h x hx
            exact Finset.mem_insert_of_mem (h hx)
        by_cases h : R⊆T
        · have hc := Finset.card_le_card h
          simp only [f,he,ite_eq_left h,Finset.card_insert_of_notMem haT,
            show T.card+1-R.card=T.card-R.card+1 by omega,pow_succ]
          ring
        · simp [f,he,h]
      rw [Finset.sum_congr rfl hterm,Finset.sum_neg_distrib,add_neg_cancel,ite_eq_right hNo]

theorem target_lemma : lemma_unanimity_game_mobius_basis_expansion_spec := by
  intro n v hv S
  have hzero : (∑ R ∈ (∅ : Finset (Fin n)).powerset,
      (-1:ℝ)^((∅:Finset (Fin n)).card-R.card)*v R)=0 := by simp [hv]
  rw [Finset.sum_erase_eq_sub (Finset.empty_mem_powerset S),hzero,sub_zero]
  symm
  calc
    _ = ∑ T ∈ S.powerset, ∑ R ∈ S.powerset,
      (if R⊆T then (-1:ℝ)^(T.card-R.card) else 0)*v R := by
      apply Finset.sum_congr rfl
      intro T hT
      have he : T.powerset = S.powerset.filter (fun R => R⊆T) := by
        ext R
        simp only [Finset.mem_powerset,Finset.mem_filter]
        exact ⟨fun h => ⟨h.trans (Finset.mem_powerset.mp hT),h⟩,fun h => h.2⟩
      rw [he,Finset.sum_filter]
      exact Finset.sum_congr rfl (fun R _ => by split <;> simp_all)
    _ = ∑ R ∈ S.powerset,
      (∑ T ∈ S.powerset, if R⊆T then (-1:ℝ)^(T.card-R.card) else 0)*v R := by
      rw [Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ = ∑ R ∈ S.powerset, (if R=S then (1:ℝ) else 0)*v R :=
      Finset.sum_congr rfl (fun R hR => by rw [coeff_cancel S R (Finset.mem_powerset.mp hR)])
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem S (Finset.mem_powerset.mpr (Finset.Subset.refl S))]
      · simp
      · intro R _ h
        simp [h]

#print axioms target_lemma

end CrowdSharp.Lemmas

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_unanimity_game_mobius_basis_expansion/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Interval

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Cooperative Game Unanimity Basis Möbius Expansion (v(S) = ∑_{∅ ≠ T ⊆ S} (∑_{R ⊆ T} (−1)^{|T|−|R|} v(R))) (`lemma-unanimity-game-mobius-basis-expansion`): Boolean lattice inclusion-exclusion expresses every game v (with v(∅) = 0) uniquely as a linear combination of unanimity games u_T(S) = 1_{T ⊆ S}, forcing axiomatic uniqueness of the Shapley value. -/
def lemma_unanimity_game_mobius_basis_expansion_spec : Prop :=
  ∀ (n : ℕ) (v : Finset (Fin n) → ℝ),
    v ∅ = 0 →
    ∀ S : Finset (Fin n),
      v S = ∑ T ∈ S.powerset.erase ∅,
        ∑ R ∈ T.powerset, ((-1 : ℝ) ^ (T.card - R.card)) * v R

private theorem coeff_cancel {α : Type} [DecidableEq α] (S R : Finset α) (hR : R ⊆ S) :
    (∑ T ∈ S.powerset, if R ⊆ T then (-1 : ℝ) ^ (T.card - R.card) else 0) =
      if R = S then 1 else 0 := by
  rw [← Finset.sum_filter, ← Finset.Icc_eq_filter_powerset, Finset.Icc_eq_image_powerset hR]
  have disjoint_of_mem (T : Finset α) (hT : T ∈ (S \ R).powerset) : Disjoint R T :=
    disjoint_sdiff_self_right.mono_right (Finset.mem_powerset.mp hT)
  rw [Finset.sum_image]
  · calc
      _ = ∑ T ∈ (S \ R).powerset, (-1 : ℝ) ^ T.card := by
        refine Finset.sum_congr rfl fun T hT => ?_
        rw [Finset.card_union_of_disjoint (disjoint_of_mem T hT), Nat.add_sub_cancel_left]
      _ = (0 : ℝ) ^ (S \ R).card := by
        simpa only [one_pow, mul_one, neg_add_cancel] using
          Finset.sum_pow_mul_eq_add_pow (-1 : ℝ) 1 (S \ R)
      _ = _ := by
        by_cases h : R = S
        · subst R
          simp
        · have hs : (S \ R).Nonempty :=
            Finset.sdiff_nonempty.mpr (fun hS => h (Finset.Subset.antisymm hR hS))
          simp [h, Nat.ne_of_gt (Finset.card_pos.mpr hs)]
  · intro A hA B hB he
    simpa only [Finset.union_sdiff_cancel_left (disjoint_of_mem A hA),
      Finset.union_sdiff_cancel_left (disjoint_of_mem B hB)] using
        congrArg (fun T => T \ R) he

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

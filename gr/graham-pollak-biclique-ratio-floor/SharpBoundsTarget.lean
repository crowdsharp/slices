/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.GrahamPollakBicliqueRatioFloor (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : GrahamPollakBicliqueRatioFloor (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/gr/graham-pollak-biclique-ratio-floor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Algebra.Module.Submodule.Ker

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Graham–Pollak Biclique Partition Minimum Ratio (bp(K_n) / (n − 1) ≥ C for All n ≥ 2) (`graham-pollak-biclique-ratio-floor`):
    Largest universal constant C ≤ 1 such that any edge partition of K_n (n ≥ 2) into m bicliques satisfies m ≥ C · (n − 1). -/
def GrahamPollakBicliqueRatioFloor (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n m : ℕ), 2 ≤ n →
    ∀ (A B : Fin m → Finset (Fin n)),
      (∀ r : Fin m, Disjoint (A r) (B r)) →
      (∀ u v : Fin n, u < v →
        (Finset.univ.filter (fun r : Fin m =>
          (u ∈ A r ∧ v ∈ B r) ∨ (v ∈ A r ∧ u ∈ B r))).card = 1) →
      C * ((n - 1 : ℕ) : ℝ) ≤ (m : ℝ)

private theorem sum_indicator {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : Finset ι) (f : ι → ℝ) :
    (∑ a : ι, if a ∈ s then f a else 0) = ∑ a ∈ s, f a := by
  rw [← Finset.sum_filter]
  congr 1
  ext a
  simp

private theorem cross_sum {n : ℕ} (a b : Finset (Fin n)) (x : Fin n → ℝ) :
    (∑ u : Fin n, ∑ v : Fin n, if u∈a ∧ v∈b then x u*x v else 0) =
      (∑ u ∈ a, x u)*(∑ v ∈ b, x v) := by
  calc
    _ = ∑ u : Fin n, if u∈a then x u*(∑ v ∈ b, x v) else 0 := by
      apply Finset.sum_congr rfl
      intro u _
      by_cases hu : u∈a
      · simp only [hu,true_and,ite_true]
        rw [Finset.mul_sum]
        exact sum_indicator b (fun v => x u*x v)
      · simp [hu]
    _ = _ := by rw [sum_indicator,Finset.sum_mul]

private theorem biclique_identity (n m : ℕ) (A B : Fin m → Finset (Fin n))
    (hD : ∀ r : Fin m, Disjoint (A r) (B r))
    (hP : ∀ u v : Fin n, u<v →
      (Finset.univ.filter (fun r : Fin m =>
        (u∈A r ∧ v∈B r) ∨ (v∈A r ∧ u∈B r))).card=1)
    (x : Fin n → ℝ) :
    (∑ i : Fin n, x i)^2 - (∑ i : Fin n, (x i)^2) =
      2 * ∑ r : Fin m, (∑ i ∈ A r, x i)*(∑ j ∈ B r, x j) := by
  classical
  let E (r : Fin m) (u v : Fin n) : Prop :=
    (u∈A r ∧ v∈B r) ∨ (v∈A r ∧ u∈B r)
  let w (r : Fin m) (u v : Fin n) : ℝ := if E r u v then x u*x v else 0
  have number (u v : Fin n) :
      (Finset.univ.filter (fun r : Fin m => E r u v)).card = if u=v then 0 else 1 := by
    rcases lt_trichotomy u v with h|rfl|h
    · simpa only [ite_eq_right h.ne] using hP u v h
    · have he (r : Fin m) : ¬ E r u u := by
        intro h
        rcases h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> exact Finset.disjoint_left.mp (hD r) ha hb
      simp [he]
    · have he : (Finset.univ.filter (fun r : Fin m => E r u v)) =
          Finset.univ.filter (fun r : Fin m => E r v u) := by
        ext r
        simp only [Finset.mem_filter,Finset.mem_univ,true_and,E,or_comm]
      rw [he]
      simpa only [ite_eq_right h.ne.symm] using hP v u h
  have by_edge (u v : Fin n) :
      (∑ r : Fin m, w r u v) = if u=v then 0 else x u*x v := by
    unfold w
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,number]
    split <;> norm_num
  have by_parts (r : Fin m) :
      (∑ u : Fin n, ∑ v : Fin n, w r u v) =
        2*(∑ u ∈ A r, x u)*(∑ v ∈ B r, x v) := by
    have he (u v : Fin n) :
        w r u v = (if u∈A r ∧ v∈B r then x u*x v else 0) +
          (if u∈B r ∧ v∈A r then x u*x v else 0) := by
      by_cases hp : u∈A r ∧ v∈B r
      · have hn : ¬ (u∈B r ∧ v∈A r) :=
          fun hh => Finset.disjoint_left.mp (hD r) hp.1 hh.1
        have hE : E r u v := Or.inl hp
        simp [w,hE,hp,hn]
      · by_cases hq : u∈B r ∧ v∈A r
        · have hE : E r u v := Or.inr ⟨hq.2,hq.1⟩
          simp [w,hE,hp,hq]
        · have hE : ¬ E r u v := by
            rintro (h|h)
            · exact hp h
            · exact hq ⟨h.2,h.1⟩
          simp [w,hE,hp,hq]
    simp_rw [he,Finset.sum_add_distrib,cross_sum]
    ring
  have hd (u : Fin n) :
      (∑ v : Fin n, if u=v then 0 else x u*x v) =
         (∑ v : Fin n, x u*x v) - (x u)^2 := by
    have he (v : Fin n) :
        (if u=v then 0 else x u*x v) = x u*x v - if u=v then (x u)^2 else 0 := by
      by_cases h : u=v
      · subst v
        simp [pow_two]
      · simp [h]
    simp [he,Finset.sum_sub_distrib]
  calc
    _ = ∑ u : Fin n, ∑ v : Fin n, if u=v then 0 else x u*x v := by
      simp_rw [hd,Finset.sum_sub_distrib]
      rw [pow_two,Finset.sum_mul_sum]
    _ = ∑ u : Fin n, ∑ v : Fin n, ∑ r : Fin m, w r u v := by simp_rw [by_edge]
    _ = ∑ r : Fin m, ∑ u : Fin n, ∑ v : Fin n, w r u v := by
      calc
        _ = ∑ u : Fin n, ∑ r : Fin m, ∑ v : Fin n, w r u v :=
          Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = _ := Finset.sum_comm
    _ = _ := by simp_rw [by_parts,mul_assoc,← Finset.mul_sum]

private theorem dimension_bound (n m : ℕ) (A B : Fin m → Finset (Fin n))
    (hD : ∀ r : Fin m, Disjoint (A r) (B r))
    (hP : ∀ u v : Fin n, u<v →
      (Finset.univ.filter (fun r : Fin m =>
        (u∈A r ∧ v∈B r) ∨ (v∈A r ∧ u∈B r))).card=1) :
    n-1 ≤ m := by
  let F : (Fin n → ℝ) →ₗ[ℝ] (Option (Fin m) → ℝ) :=
    { toFun := fun x i => match i with
        | none => ∑ j : Fin n, x j
        | some r => ∑ j ∈ A r, x j
      map_add' := by
        intro x y
        funext i
        cases i <;> simp [Finset.sum_add_distrib]
      map_smul' := by
        intro t x
        funext i
        cases i <;> simp [Finset.mul_sum] }
  have hi : Function.Injective F := by
    apply (injective_iff_map_eq_zero F).mpr
    intro x hx
    have h₀ : (∑ i : Fin n, x i) = 0 := congrFun hx none
    have hA (r : Fin m) : (∑ i ∈ A r, x i) = 0 := congrFun hx (some r)
    have h := biclique_identity n m A B hD hP x
    simp only [h₀,hA,zero_pow (by decide : (2:ℕ)≠0),zero_sub,zero_mul,Finset.sum_const_zero,mul_zero,
      neg_eq_zero] at h
    funext i
    have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (x j))).mp h i (Finset.mem_univ _)
    simpa [pow_two,mul_eq_zero] using hi
  have h := LinearMap.finrank_le_finrank_of_injective hi
  simp only [Module.finrank_fintype_fun_eq_card,Fintype.card_fin,Fintype.card_option] at h
  omega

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

theorem target_bound : GrahamPollakBicliqueRatioFloor 1 := by
  refine ⟨by norm_num,?_⟩
  intro n m hn A B hD hP
  have hh := dimension_bound n m A B hD hP
  simpa only [one_mul] using (show ((n-1:ℕ):ℝ) ≤ (m:ℝ) by exact_mod_cast hh)

theorem coefficient_ceiling (C : ℝ) (h : GrahamPollakBicliqueRatioFloor C) : C ≤ 1 := by
  obtain ⟨A,B,hD,hP⟩ := stars 2 (by decide)
  have h' := h.2 2 (2-1) (by decide) A B hD hP
  norm_num at h' ⊢
  exact h'

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds

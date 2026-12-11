/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_tverberg_biclique_quadratic_form_identity/ -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Tverberg's Biclique Quadratic-Form Identity ((∑ x_i)² − ∑ x_i² = 2 ∑_{r=1}^m (∑_{i ∈ A_r} x_i)(∑_{j ∈ B_r} x_j)) (`lemma-tverberg-biclique-quadratic-form-identity`): Proves Tverberg's (1982) algebraic identity: across any exact edge partition of K_n into m disjoint bicliques (A_r, B_r), the off-diagonal sum 2 ∑_{u < v} x_u x_v equals 2 ∑_r (∑_{A_r} x_i)(∑_{B_r} x_j), so vanishing of ∑ x_i and every ∑_{A_r} x_i forces ∑ x_i² = 0. -/
def lemma_tverberg_biclique_quadratic_form_identity_spec : Prop :=
  ∀ (n m : ℕ) (A B : Fin m → Finset (Fin n)),
    (∀ r : Fin m, Disjoint (A r) (B r)) →
    (∀ u v : Fin n, u < v →
      (Finset.univ.filter (fun r : Fin m =>
        (u ∈ A r ∧ v ∈ B r) ∨ (v ∈ A r ∧ u ∈ B r))).card = 1) →
    ∀ x : Fin n → ℝ,
      (∑ i : Fin n, x i) ^ 2 - (∑ i : Fin n, (x i) ^ 2) =
        2 * ∑ r : Fin m, (∑ i ∈ A r, x i) * (∑ j ∈ B r, x j)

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

theorem target_lemma : lemma_tverberg_biclique_quadratic_form_identity_spec := biclique_identity

#print axioms target_lemma

end CrowdSharp.Lemmas

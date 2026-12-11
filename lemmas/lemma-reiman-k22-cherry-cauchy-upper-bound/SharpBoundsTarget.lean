import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Prod

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_reiman_k22_cherry_cauchy_upper_bound/ -/



open scoped Classical

namespace CrowdSharp.Lemmas

/-- Reiman's Exact K_{2,2}-Free Bipartite Upper Bound (2 |E| (|E| − n) ≤ n² (n − 1) ⇒ |E| ≤ (n/2)(1 + √(4n − 3))) (`lemma-reiman-k22-cherry-cauchy-upper-bound`): In a K_{2,2}-free n × n bipartite graph, each pair of right vertices has at most 1 common left neighbor, so ∑_u deg(u)(deg(u) − 1) ≤ n(n − 1); Cauchy–Schwarz (∑ deg(u))² ≤ n ∑ deg(u)² proves |E|² − n|E| ≤ n²(n − 1)/2! -/
def lemma_reiman_k22_cherry_cauchy_upper_bound_spec : Prop :=
  ∀ (n : ℕ) (M : Fin n → Fin n → Bool),
    1 ≤ n →
    (¬ ∃ (u₁ u₂ v₁ v₂ : Fin n),
        u₁ ≠ u₂ ∧ v₁ ≠ v₂ ∧
        M u₁ v₁ = true ∧ M u₁ v₂ = true ∧ M u₂ v₁ = true ∧ M u₂ v₂ = true) →
    let E := (Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = true)).card
    E * (E - n) ≤ (n ^ 2) * (n - 1)

theorem target_lemma : lemma_reiman_k22_cherry_cauchy_upper_bound_spec := by
  intro n M hn hK
  classical
  dsimp only
  let E := (Finset.univ.filter (fun p : Fin n × Fin n => M p.1 p.2 = true)).card
  let S (u : Fin n) := Finset.univ.filter (fun v => M u v = true)
  let d (u : Fin n) := (S u).card
  let T (v : Fin n) := Finset.univ.filter (fun u => M u v = true)
  have hrow : ∑ u, d u = E := by
    calc
      _ = ∑ u : Fin n, ∑ v : Fin n, (if M u v = true then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_boole]
        rfl
      _ = ∑ p : Fin n × Fin n, (if M p.1 p.2 = true then 1 else 0 : ℕ) :=
        (Fintype.sum_prod_type (fun p : Fin n × Fin n => (if M p.1 p.2 = true then 1 else 0 : ℕ))).symm
      _ = E := by rw [Finset.sum_boole]; rfl
  have hcol : ∑ v, (T v).card = E := by
    calc
      _ = ∑ v : Fin n, ∑ u : Fin n, (if M u v = true then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [Finset.sum_boole]
        rfl
      _ = ∑ u : Fin n, ∑ v : Fin n, (if M u v = true then 1 else 0 : ℕ) := Finset.sum_comm
      _ = ∑ u, d u := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_boole]
        rfl
      _ = E := hrow
  have hpair (v w : Fin n) (hv : v ≠ w) :
      (Finset.univ.filter (fun u => M u v = true ∧ M u w = true)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    by_contra he
    have ha' := (Finset.mem_filter.mp ha).2
    have hb' := (Finset.mem_filter.mp hb).2
    exact hK ⟨a,b,v,w,he,hv,ha'.1,ha'.2,hb'.1,hb'.2⟩
  have hsq : (∑ u, (d u)^2) ≤ E + n*(n-1) := by
    calc
      _ = ∑ u : Fin n, ∑ p : Fin n × Fin n, (if M u p.1 = true ∧ M u p.2 = true then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_boole]
        have he : Finset.univ.filter (fun p : Fin n × Fin n => M u p.1 = true ∧ M u p.2 = true) =
            (S u).product (S u) := by
          ext p
          exact (by
            change p ∈ Finset.univ.filter _ ↔ p ∈ ((S u) ×ˢ (S u))
            rw [Finset.mem_filter,Finset.mem_product (p := p)]
            simp only [S,Finset.mem_filter,Finset.mem_univ,true_and])
        rw [he,pow_two]
        exact (Finset.card_product _ _).symm
      _ = ∑ p : Fin n × Fin n, ∑ u : Fin n, (if M u p.1 = true ∧ M u p.2 = true then 1 else 0 : ℕ) :=
        Finset.sum_comm
      _ ≤ ∑ p : Fin n × Fin n, (if p.1=p.2 then (T p.1).card else 1) := by
        apply Finset.sum_le_sum
        rintro ⟨v,w⟩ _
        rw [Finset.sum_boole]
        by_cases hv : v=w
        · subst w
          simp only [T, and_self, ite_true]
          exact le_rfl
        · rw [ite_eq_right hv]
          exact hpair v w hv
      _ = ∑ v : Fin n, ∑ w : Fin n, (if v=w then (T v).card else 1) := Fintype.sum_prod_type _
      _ = ∑ v : Fin n, ((T v).card + (n-1)) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v), ite_eq_left rfl]
        have he : (∑ w ∈ (Finset.univ.erase v), (if v=w then (T v).card else 1)) = n-1 := by
          calc
            _ = ∑ _w ∈ (Finset.univ.erase v), (1:ℕ) :=
              Finset.sum_congr rfl fun w hw => ite_eq_right (Ne.symm (Finset.ne_of_mem_erase hw))
            _ = _ := by simp [Finset.card_erase_of_mem (Finset.mem_univ v)]
        rw [he,Nat.add_comm]
      _ = _ := by simp only [Finset.sum_add_distrib,hcol,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]; rfl
  have hcauchy : E^2 ≤ n*(∑ u, (d u)^2) := by
    have hs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := d)
    rw [hrow,Finset.card_univ,Fintype.card_fin] at hs
    exact hs
  have hl := hcauchy.trans (Nat.mul_le_mul_left n hsq)
  change E*(E-n) ≤ n^2*(n-1)
  rw [Nat.mul_sub]
  rw [Nat.mul_add, ← Nat.mul_assoc, ← pow_two] at hl
  rw [pow_two] at hl
  rw [Nat.mul_comm E n]
  omega

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

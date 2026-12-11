import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Color-Critical Minimum-Degree Edge Floor (Every r-Critical Graph on n ≥ r Vertices Has 2|E| ≥ n(r − 1)) (`lemma-critical-chromatic-min-degree-edges`): Every minimal r-chromatic graph has minimum degree δ(G) ≥ r − 1 (otherwise greedy recoloring colors G in r − 1 colors), forcing |E| ≥ n(r − 1)/2. -/
def lemma_critical_chromatic_min_degree_edges_spec : Prop :=
  ∀ (n r : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ r →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, r - 1 ≤ (Finset.univ.filter (fun v : Fin n => adj u v = true)).card) →
    n * (r - 1) ≤ 2 * (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true)).card

private theorem edge_bound {n k : ℕ} (adj : Fin n → Fin n → Bool)
    (loop : ∀ i, adj i i=false) (sym : ∀ i j,adj i j=adj j i)
    (deg : ∀ i,k≤(Finset.univ.filter (fun j => adj i j=true)).card) :
    n*k ≤ 2*(Finset.univ.filter (fun p : Fin n × Fin n => p.1<p.2 ∧ adj p.1 p.2=true)).card := by
  let upper (i j : Fin n) : ℕ := if i<j ∧ adj i j=true then 1 else 0
  have elt (i j : Fin n) : (if adj i j=true then 1 else 0) = upper i j+upper j i := by
    rcases lt_trichotomy i j with ha|rfl|ha
    · simp [upper,ha,ha.not_gt]
    · simp [upper,loop]
    · simp [upper,ha,ha.not_gt,←sym i j]
  have h (i : Fin n) : k ≤ ∑ j,(upper i j+upper j i) := by
    simpa [←elt] using deg i
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Finset.sum_add_distrib] at hs
  have hc : (∑ i,∑ j,upper j i) = ∑ i,∑ j,upper i j := Finset.sum_comm
  rw [hc,←two_mul] at hs
  have ee : (∑ i,∑ j,upper i j) = (Finset.univ.filter (fun p : Fin n × Fin n => p.1<p.2 ∧ adj p.1 p.2=true)).card := by
    have hprod := Fintype.sum_prod_type (fun p : Fin n × Fin n => upper p.1 p.2)
    simpa [upper] using hprod.symm
  rwa [ee] at hs

theorem target_lemma : lemma_critical_chromatic_min_degree_edges_spec := by
  intro n r adj hr loop sym deg
  exact edge_bound adj loop sym deg

end CrowdSharp.Lemmas

#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Euler Planar Crossing Floor for r-Critical Graphs (r ≥ 7 ⟹ |E| − (3n − 6) ≥ C · n) (`euler-planar-defect-r-critical-floor`):
    Linear crossing-excess constant C = 1 in |E| - (3n - 6) >= C * n for minimum-degree >= 8 simple graphs. -/
def EulerPlanarDefectRCriticalFloorBound (C : ℝ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    9 ≤ n →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (∀ u : Fin n, 8 ≤ (Finset.univ.filter (fun v : Fin n => adj u v = true)).card) →
    C * (n : ℝ) ≤
      (((Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ adj p.1 p.2 = true)).card : ℕ) : ℝ) - (3 * (n : ℝ) - 6)

end SharpBounds

namespace SharpBounds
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

theorem target_bound : EulerPlanarDefectRCriticalFloorBound (1) := by
  intro n adj hn loop sym deg
  have hh := edge_bound adj loop sym deg
  have he : (n:ℝ)*8 ≤ 2*((Finset.univ.filter (fun p : Fin n × Fin n => p.1<p.2 ∧ adj p.1 p.2=true)).card : ℝ) := by exact_mod_cast hh
  linarith
end SharpBounds

#print axioms SharpBounds.target_bound

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-birkhoff-von-neumann-doubly-stochastic`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-birkhoff-von-neumann-doubly-stochastic/ (exclude .lake/) -/

import Mathlib.Analysis.Convex.Birkhoff
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Tactic.Linarith

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Birkhoff–von Neumann Doubly Stochastic Permutation Convex-Hull Decomposition Theorem (`summit-birkhoff-von-neumann-doubly-stochastic`):
    Every n × n doubly stochastic matrix M (M_{ij} ≥ 0, all row and column sums equal to 1) is a convex combination of at most n² − 2n + 2 permutation matrices.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-birkhoff-von-neumann-doubly-stochastic/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (M : Fin n → Fin n → ℝ),
    1 ≤ n →
    (∀ i j : Fin n, 0 ≤ M i j) →
    (∀ i : Fin n, ∑ j : Fin n, M i j = 1) →
    (∀ j : Fin n, ∑ i : Fin n, M i j = 1) →
    ∃ (K : ℕ) (w : Fin K → ℝ) (σ : Fin K → Equiv.Perm (Fin n)),
      K ≤ (n - 1) ^ 2 + 1 ∧
      (∀ r : Fin K, 0 ≤ w r) ∧
      (∑ r : Fin K, w r = 1) ∧
      (∀ i j : Fin n, M i j = ∑ r : Fin K, w r * (if σ r i = j then 1 else 0))

private theorem stochastic_block_inj {m : ℕ} (P Q : Matrix (Fin (m+1)) (Fin (m+1)) ℝ)
    (hPr : ∀ i, ∑ j, P i j=1) (hPc : ∀ j, ∑ i, P i j=1)
    (hQr : ∀ i, ∑ j, Q i j=1) (hQc : ∀ j, ∑ i, Q i j=1)
    (h : ∀ i j : Fin m, P i.castSucc j.castSucc=Q i.castSucc j.castSucc) : P=Q := by
  have hR (i : Fin m) : P i.castSucc (Fin.last m) = Q i.castSucc (Fin.last m) := by
    have hp := hPr i.castSucc
    have hq := hQr i.castSucc
    rw [Fin.sum_univ_castSucc] at hp hq
    simp only [h] at hp
    linarith
  have hC (j : Fin m) : P (Fin.last m) j.castSucc = Q (Fin.last m) j.castSucc := by
    have hp := hPc j.castSucc
    have hq := hQc j.castSucc
    rw [Fin.sum_univ_castSucc] at hp hq
    simp only [h] at hp
    linarith
  have hD : P (Fin.last m) (Fin.last m) = Q (Fin.last m) (Fin.last m) := by
    have hp := hPr (Fin.last m)
    have hq := hQr (Fin.last m)
    rw [Fin.sum_univ_castSucc] at hp hq
    simp only [hC] at hp
    linarith
  ext i j
  refine Fin.lastCases ?_ (fun a => ?_) i
  · exact Fin.lastCases hD hC j
  · exact Fin.lastCases (hR a) (h a) j

private theorem matrix_weighted_entry {m : ℕ} {ι : Type} [Fintype ι]
    (w : ι → ℝ) (Q : ι → Matrix (Fin m) (Fin m) ℝ) (i j : Fin m) :
    (∑ r, w r • Q r) i j = ∑ r, w r * Q r i j := by
  classical
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty => simp
  | insert t s ht ih =>
    simp [Finset.sum_insert, ht, Matrix.smul_apply, smul_eq_mul]

theorem target_theorem : target_conjecture := by
  intro n M hn hM hMr hMc
  classical
  cases n with
  | zero => omega
  | succ m =>
    let P : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := M
    have hp : P ∈ doublyStochastic ℝ (Fin (m+1)) :=
      mem_doublyStochastic_iff_sum.mpr ⟨hM,hMr,hMc⟩
    let ec : Fin m × Fin m ≃ Fin (m*m) := finProdFinEquiv
    let π := fun (A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ) (k : Fin (m*m)) =>
      A (ec.symm k).1.castSucc (ec.symm k).2.castSucc
    let Q := fun σ : Equiv.Perm (Fin (m+1)) => σ.permMatrix ℝ
    have hq (σ : Equiv.Perm (Fin (m+1))) : Q σ ∈ doublyStochastic ℝ (Fin (m+1)) :=
      permMatrix_mem_doublyStochastic
    obtain ⟨u,hu,hus,hup⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hp
    have hh : π P ∈ convexHull ℝ (Set.range (fun σ => π (Q σ))) := by
      refine mem_convexHull_of_exists_fintype (s := Set.range (fun σ => π (Q σ))) u (fun σ => π (Q σ)) hu hus (fun i => Set.mem_range_self _) ?_
      funext k
      have H := congrFun (congrFun hup (ec.symm k).1.castSucc) (ec.symm k).2.castSucc
      simpa only [π, Q, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, matrix_weighted_entry] using H
    obtain ⟨ι,hi,z,w,hz,hind,hw,hws,hs⟩ := eq_pos_convex_span_of_mem_convexHull hh
    let _ : Fintype ι := hi
    choose σ hσ using fun i => Set.mem_range.mp (hz (Set.mem_range_self i))
    let K := Fintype.card ι
    let e : Fin K ≃ ι := (Fintype.equivFin ι).symm
    let A : Matrix (Fin (m+1)) (Fin (m+1)) ℝ := ∑ i, w i • Q (σ i)
    have hentry (i j) : A i j = ∑ r, w r * Q (σ r) i j :=
      matrix_weighted_entry w (fun r => Q (σ r)) i j
    have hbound : K ≤ (m+1-1)^2+1 := by
      have h := hind.card_le_finrank_succ
      have hv : Module.finrank ℝ (vectorSpan ℝ (Set.range z)) ≤
          Module.finrank ℝ (Fin (m*m) → ℝ) := Submodule.finrank_le _
      have hc := h.trans (Nat.add_le_add_right hv 1)
      simpa [K, Module.finrank_pi, pow_two] using hc
    have hAr (i : Fin (m+1)) : ∑ j, A i j = 1 := by
      simp only [hentry]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,sum_row_of_mem_doublyStochastic (hq _),mul_one,hws]
    have hAc (j : Fin (m+1)) : ∑ i, A i j = 1 := by
      simp only [hentry]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum,sum_col_of_mem_doublyStochastic (hq _),mul_one,hws]
    have heq : A=P := by
      apply stochastic_block_inj A P hAr hAc hMr hMc
      intro i j
      have h := congrFun hs (ec (i,j))
      simp only [← hσ, π, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Equiv.symm_apply_apply] at h
      rw [hentry]
      exact h
    refine ⟨K,w ∘ e,σ ∘ e,hbound,fun i => (hw _).le,?_,?_⟩
    · exact (Fintype.sum_equiv e _ _ fun _ => rfl).trans hws
    · intro i j
      change P i j = _
      rw [← heq, hentry]
      symm
      apply Fintype.sum_equiv e
      intro r
      simp [Q,Equiv.toPEquiv_apply]

#print axioms target_theorem

end SharpBounds

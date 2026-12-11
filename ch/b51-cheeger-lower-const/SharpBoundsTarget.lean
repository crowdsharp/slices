/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ch/b51-cheeger-lower-const/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Discrete Cheeger Lower Bound (`h(G) ≥ C · λ_2(L)`):
    for any graph with Laplacian gap `λ` and subset `S` (`1 ≤ |S| ≤ n/2`), `|∂S| / |S| ≥ C · λ` (sharp `C = 1/2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (adj : Fin n → Fin n → Bool) (lam : ℝ) (S : Finset (Fin n)),
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    0 ≤ lam → 1 ≤ S.card → 2 * S.card ≤ n →
    (∀ x : Fin n → ℝ, (∑ u : Fin n, x u) = 0 →
      lam * (∑ u : Fin n, (x u) ^ 2) ≤
        (1 / 2 : ℝ) * ∑ u : Fin n, ∑ v : Fin n, if adj u v = true then (x u - x v) ^ 2 else 0) →
    C * lam * (S.card : ℝ) ≤
      ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2 = true)).card : ℝ)

private theorem cut_identity (n : ℕ) (adj : Fin n → Fin n → Bool) (S : Finset (Fin n))
    (hsym : ∀ u v, adj u v = adj v u) :
    (∑ u : Fin n, ∑ v : Fin n, if adj u v = true then
      ((if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0)) ^ 2 else 0) =
      2 * ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2 = true)).card : ℝ) := by
  classical
  let F : Fin n × Fin n → ℝ := fun p =>
    if p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2 = true then 1 else 0
  have hterm (u v : Fin n) :
    (if adj u v = true then ((if u ∈ S then (1 : ℝ) else 0) -
      (if v ∈ S then 1 else 0)) ^ 2 else 0) = F (u,v) + F (v,u) := by
    have hE := hsym v u
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases h : adj u v = true <;>
      simp [F, hu, hv, h, hE, sq]
  have hcount : (∑ u : Fin n, ∑ v : Fin n, F (u,v)) =
      ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2 = true)).card : ℝ) := by
    rw [Finset.natCast_card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  have hswap : (∑ u : Fin n, ∑ v : Fin n, F (v,u)) = ∑ u, ∑ v, F (u,v) := Finset.sum_comm
  simp only [hterm, Finset.sum_add_distrib, hswap, hcount]
  ring

theorem target_bound : target_pred (1/2) := by
  classical
  intro n adj l S _ hsym hl hS hn hR
  let s : ℝ := S.card
  let c : ℝ := s / n
  let f : Fin n → ℝ := fun u => if u ∈ S then 1 else 0
  let x : Fin n → ℝ := fun u => f u - c
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hs : 0 ≤ s := Nat.cast_nonneg _
  have hnS : (2 : ℝ) * (S.card : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  change (2 : ℝ) * s ≤ (n : ℝ) at hnS
  have hc : c ≤ 1 / 2 := (div_le_iff₀ hn').2 (by linarith)
  have hcn : c * (n : ℝ) = s := div_mul_cancel₀ _ hn'.ne'
  have hf : ∑ u, f u = s := by simp [f, s]
  have hx : ∑ u, x u = 0 := by
    simp only [x, Finset.sum_sub_distrib, hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [hcn]
  have hf2 (u : Fin n) : f u ^ 2 = f u := by by_cases hu : u ∈ S <;> simp [f, hu]
  have hnorm : ∑ u, x u ^ 2 = s - c * s := by
    have he (u : Fin n) : x u ^ 2 = f u ^ 2 - (2 * c) * f u + c ^ 2 := by dsimp [x]; ring
    simp only [he, hf2, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith only [congrArg (fun t : ℝ => c * t) hcn]
  have hdiff (u v : Fin n) : x u - x v =
      (if u ∈ S then (1 : ℝ) else 0) - (if v ∈ S then 1 else 0) := by dsimp [x, f]; ring
  have H := hR x hx
  rw [hnorm] at H
  simp only [hdiff, cut_identity n adj S hsym] at H
  have hh : s/2 ≤ s - c * s := by linarith only [mul_le_mul_of_nonneg_right hc hs]
  have hlow := mul_le_mul_of_nonneg_left hh hl
  change (1 / 2 : ℝ) * l * s ≤ _
  linarith only [hlow, H]

#print axioms target_bound

end SharpBounds

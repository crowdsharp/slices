/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ho/b51-hoffman-chromatic-lower/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Hoffman's Chromatic Number Bound on `srg(10, 3, 0, 1)` (Petersen):
    no `k`-coloring with `k < C` properly colors any `srg(10, 3, 0, 1)` (exact `C = 3`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ adj : Fin 10 → Fin 10 → Bool,
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    (∀ u, (Finset.univ.filter (fun v : Fin 10 => adj u v = true)).card = 3) →
    (∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w : Fin 10 => adj u w = true ∧ adj v w = true)).card = 0) →
    (∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w : Fin 10 => adj u w = true ∧ adj v w = true)).card = 1) →
    ∀ (k : ℕ), (k : ℝ) < C → ∀ col : Fin 10 → Fin k, ∃ u v : Fin 10, adj u v = true ∧ col u = col v

private theorem hoffman_ratio (n d : ℕ) (adj : Fin n → Fin n → Bool) (l : ℝ) (S : Finset (Fin n))
    (hn : 1 ≤ n) (hl : l < 0)
    (_ : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hreg : ∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d)
    (hRay : ∀ x : Fin n → ℝ, (∑ u : Fin n, x u) = 0 →
      l * (∑ u : Fin n, (x u)^2) ≤ ∑ u : Fin n, ∑ v : Fin n, if adj u v = true then x u * x v else 0)
    (hS : ∀ u ∈ S, ∀ v ∈ S, adj u v = false) : (S.card : ℝ) * ((d : ℝ) - l) ≤ (n : ℝ) * (-l) := by
  classical
  let s : ℝ := S.card
  let c : ℝ := s / n
  let f : Fin n → ℝ := fun u => if u ∈ S then 1 else 0
  let w : Fin n → ℝ := fun u => f u - c
  let A : Fin n → Fin n → ℝ := fun u v => if adj u v = true then 1 else 0
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hcn : c * (n : ℝ) = s := div_mul_cancel₀ _ hn'.ne'
  have hsum : ∑ u : Fin n, f u = s := by simp [f, s]
  have hw : ∑ u : Fin n, w u = 0 := by
    simp only [w, Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    linarith only [hcn]
  have hsq_f (u : Fin n) : f u ^ 2 = f u := by
    by_cases hu : u ∈ S <;> simp [f, hu]
  have hsq : ∑ u : Fin n, w u ^ 2 = s - c * s := by
    have he (u : Fin n) : w u ^ 2 = f u ^ 2 - (2 * c) * f u + c ^ 2 := by dsimp [w]; ring
    simp only [he, hsq_f, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith only [congrArg (fun t : ℝ => c * t) hcn]
  have hrow (u : Fin n) : ∑ v : Fin n, A u v = d := by
    simp only [A, Finset.sum_boole, hreg]
  have hcol (v : Fin n) : ∑ u : Fin n, A u v = d := by
    simpa only [A, hsym v] using hrow v
  have hzero (u v : Fin n) : A u v * f u * f v = 0 := by
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> simp [A, f, hu, hv, hS]
  have he (u v : Fin n) : (if adj u v = true then w u * w v else 0) =
      A u v * f u * f v - (f u * c) * A u v - (f v * c) * A u v + c ^ 2 * A u v := by
    by_cases h : adj u v = true
    · simp [A, h, w]
      ring
    · simp [A, h]
  have h01 : (∑ u : Fin n, ∑ v : Fin n, (f u * c) * A u v) = s * c * d := by
    simp_rw [← Finset.mul_sum, hrow, ← Finset.sum_mul, hsum]
  have h10 : (∑ u : Fin n, ∑ v : Fin n, (f v * c) * A u v) = s * c * d := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hcol, ← Finset.sum_mul, hsum]
  have h11 : (∑ u : Fin n, ∑ v : Fin n, c ^ 2 * A u v) = c ^ 2 * d * n := by
    simp_rw [← Finset.mul_sum, hrow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hquad : (∑ u : Fin n, ∑ v : Fin n, if adj u v = true then w u * w v else 0) =
      -(d : ℝ) * c * s := by
    simp only [he, hzero, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const_zero,
      h01, h10, h11]
    nlinarith only [congrArg (fun t : ℝ => c * d * t) hcn]
  have hr := hRay w hw
  rw [hsq, hquad] at hr
  have hr' := mul_le_mul_of_nonneg_right hr hn'.le
  have hs : 0 ≤ s := Nat.cast_nonneg _
  by_cases hs0 : s = 0
  · change s * ((d : ℝ) - l) ≤ (n : ℝ) * (-l)
    rw [hs0, zero_mul]
    exact mul_nonneg hn'.le (neg_nonneg.mpr hl.le)
  · have hspos := lt_of_le_of_ne hs (Ne.symm hs0)
    change s * ((d : ℝ) - l) ≤ (n : ℝ) * (-l)
    apply le_of_mul_le_mul_right _ hspos
    nlinarith only [hr', congrArg (fun t : ℝ => (d : ℝ) * s * t) hcn,
      congrArg (fun t : ℝ => l * s * t) hcn]

private theorem srg_rayleigh (n d : ℕ) (adj : Fin n → Fin n → Bool) (r : ℝ)
    (hr : 0 ≤ r) (hdegree : (d : ℝ) - 1 = r * (r + 1))
    (hloop : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hreg : ∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d)
    (hadj : ∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ adj v w = true)).card = 0)
    (hnadj : ∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w : Fin n => adj u w = true ∧ adj v w = true)).card = 1)
    (x : Fin n → ℝ) (hx : ∑ u, x u = 0) :
    (-(r+1)) * (∑ u, x u ^ 2) ≤
      ∑ u, ∑ v, if adj u v = true then x u * x v else 0 := by
  classical
  let A : Fin n → Fin n → ℝ := fun u v => if adj u v = true then 1 else 0
  let Ax : Fin n → ℝ := fun v => ∑ u, A v u * x u
  let Q : ℝ := ∑ u, ∑ v, if adj u v = true then x u * x v else 0
  let N : ℝ := ∑ u, x u ^ 2
  have hAsym (u v : Fin n) : A u v = A v u := by simp only [A, hsym u v]
  have hrow (u : Fin n) : ∑ v, A u v = d := by simp only [A, Finset.sum_boole, hreg]
  have hprod (u v w : Fin n) : A u v * A v w =
      if adj u v = true ∧ adj w v = true then 1 else 0 := by
    rw [hAsym v w]
    by_cases h1 : adj u v = true <;> by_cases h2 : adj w v = true <;> simp [A, h1, h2]
  have hA2 (u w : Fin n) : (∑ v, A u v * A v w) =
      (if u = w then (d : ℝ) - 1 else 0) + 1 - A u w := by
    by_cases huw : u = w
    · subst w
      simp only [hprod, and_self, A, Finset.sum_boole, hreg, hloop, Bool.false_eq_true,
        ite_false, ite_true, sub_zero]
      ring
    · rw [ite_eq_right huw]
      cases h : adj u w with
      | false => simp [hprod, Finset.sum_boole, A, h, hnadj _ _ huw h]
      | true => simp [hprod, Finset.sum_boole, A, h, hadj _ _ huw h]
  have hQ : (∑ u, ∑ v, A u v * x u * x v) = Q := by
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases h : adj u v = true <;> simp [A, h]
  have hcross : (∑ u, x u * Ax u) = Q := by
    rw [← hQ]
    apply Finset.sum_congr rfl
    intro u _
    simp only [Ax, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hdiagonal (u : Fin n) :
      (∑ w : Fin n, (if u = w then (d : ℝ) - 1 else 0) * x u * x w) =
        ((d : ℝ) - 1) * x u ^ 2 := by
    simp_rw [ite_mul, zero_mul]
    simp [pow_two, mul_assoc]
  have hsq : (∑ v, Ax v ^ 2) = ((d : ℝ) - 1) * N - Q := by
    calc
      (∑ v, Ax v ^ 2) = ∑ v, ∑ u, ∑ w, (A u v * A v w) * x u * x w := by
        apply Finset.sum_congr rfl
        intro v _
        simp only [Ax, pow_two, Finset.sum_mul, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro u _
        apply Finset.sum_congr rfl
        intro w _
        rw [hAsym v u]
        ring
      _ = ∑ u, ∑ w, ∑ v, (A u v * A v w) * x u * x w := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro u _
        rw [Finset.sum_comm]
      _ = ∑ u, ∑ w, ((if u = w then (d : ℝ) - 1 else 0) + 1 - A u w) * x u * x w := by
        simp_rw [← Finset.sum_mul, hA2]
      _ = ((d : ℝ) - 1) * N - Q := by
        simp only [sub_mul, add_mul, one_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib,
          hdiagonal, ← Finset.mul_sum, hx, mul_zero, add_zero, hQ, N]
  have hpos : 0 ≤ ∑ u, (Ax u + (r + 1) * x u) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he (u : Fin n) : (Ax u + (r + 1) * x u) ^ 2 =
      Ax u ^ 2 + (2*(r+1)) * (x u * Ax u) + (r+1)^2 * x u^2 := by ring
  have hN : (∑ u, x u ^ 2) = N := rfl
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hsq, hcross, hN] at hpos
  rw [hdegree] at hpos
  change -(r + 1) * N ≤ Q
  have hp : 0 < 2 * r + 1 := by linarith
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [hpos]

private theorem alpha_bound (adj : Fin 10 → Fin 10 → Bool)
    (hloop : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hreg : ∀ u, (Finset.univ.filter (fun v : Fin 10 => adj u v = true)).card = 3)
    (hadj : ∀ u v, u ≠ v → adj u v = true →
      (Finset.univ.filter (fun w : Fin 10 => adj u w = true ∧ adj v w = true)).card = 0)
    (hnadj : ∀ u v, u ≠ v → adj u v = false →
      (Finset.univ.filter (fun w : Fin 10 => adj u w = true ∧ adj v w = true)).card = 1)
    (S : Finset (Fin 10)) (hS : ∀ u ∈ S, ∀ v ∈ S, adj u v = false) :
    (S.card : ℝ) ≤ 4 := by
  have h := hoffman_ratio 10 3 adj (-(1 + 1)) S (by decide) (by norm_num) hloop hsym hreg
    (srg_rayleigh 10 3 adj 1 (by norm_num) (by norm_num) hloop hsym hreg hadj hnadj) hS
  norm_num at h
  linarith

theorem target_bound : target_pred 3 := by
  intro adj hloop hsym hreg hadj hnadj k hk col
  have hk' : k ≤ 2 := by
    have hlt : k < 3 := by exact_mod_cast hk
    omega
  by_contra! hbad
  let C : Fin k → Finset (Fin 10) := fun i => Finset.univ.filter (fun u => col u = i)
  have hc (i : Fin k) : (C i).card ≤ 4 := by
    have h := alpha_bound adj hloop hsym hreg hadj hnadj (C i) (by
      intro u hu v hv
      have he : col u = col v := ((Finset.mem_filter.mp hu).2).trans ((Finset.mem_filter.mp hv).2).symm
      cases huv : adj u v
      · rfl
      · exact (hbad u v huv he).elim)
    exact_mod_cast h
  have hd : (↑(Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint C := by
    intro i _ j _ h
    exact Finset.disjoint_left.mpr (fun u hi hj => h (((Finset.mem_filter.mp hi).2).symm.trans ((Finset.mem_filter.mp hj).2)))
  have hu : (Finset.univ : Finset (Fin k)).biUnion C = (Finset.univ : Finset (Fin 10)) := by
    ext u
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    exact ⟨col u, by simp [C]⟩
  have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin k))) (fun i _ => hc i)
  rw [← Finset.card_biUnion hd, hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id] at hsum
  omega

#print axioms target_bound

end SharpBounds

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tu/b48-turan-c4-reiman-upper/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for Reiman's asymptotic `ex(n, C_4) ≤ C · n^(3/2) + n`
    for all `n ≥ 1`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (adj : Fin n → Fin n → Bool),
    1 ≤ n →
    (∀ u : Fin n, adj u u = false) →
    (∀ u v : Fin n, adj u v = adj v u) →
    (¬ ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true) →
    ((Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).card : ℝ) ≤
      2 * (C * (n : ℝ) * Real.sqrt (n : ℝ) + (n : ℝ))

open scoped BigOperators

private theorem cherry_count {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (N : α → Finset β) (unique : ∀ {u v : α} {x y : β}, x ≠ y →
      x ∈ N u → y ∈ N u → x ∈ N v → y ∈ N v → u = v) :
    (∑ u, (N u).card * ((N u).card - 1)) ≤ Fintype.card β * (Fintype.card β - 1) := by
  have card_offDiag (s : Finset β) : s.offDiag.card = s.card * (s.card - 1) := by
    rw [Finset.offDiag_card, Nat.mul_sub_left_distrib, mul_one]
  let S := Finset.univ.sigma fun u => (N u).offDiag
  let T := (Finset.univ : Finset β).offDiag
  have h : S.card ≤ T.card := by
    refine Finset.card_le_card_of_injOn (fun p : Sigma (fun _ : α => β × β) => p.2) ?_ ?_
    · rintro ⟨u, x, y⟩ hu
      change ⟨u, (x, y)⟩ ∈ S at hu
      have hxy := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hu).2
      exact Finset.mem_offDiag.mpr ⟨Finset.mem_univ _, Finset.mem_univ _, hxy.2.2⟩
    · rintro ⟨u, x, y⟩ hu ⟨v, z, w⟩ hv he
      change ⟨u, (x, y)⟩ ∈ S at hu
      change ⟨v, (z, w)⟩ ∈ S at hv
      change (x, y) = (z, w) at he
      cases he
      have hu' := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hu).2
      have hv' := Finset.mem_offDiag.mp (Finset.mem_sigma.mp hv).2
      have huv := unique hu'.2.2 hu'.1 hu'.2.1 hv'.1 hv'.2.1
      cases huv
      rfl
  simpa only [S, T, Finset.card_sigma, card_offDiag, Finset.card_univ] using h

private theorem ordered_cherries (n : ℕ) (adj : Fin n → Fin n → Bool)
    (loop : ∀ u, adj u u = false) (symm : ∀ u v, adj u v = adj v u)
    (hfree : ¬ ∃ a b c d : Fin n, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      adj a b = true ∧ adj b c = true ∧ adj c d = true ∧ adj d a = true) :
    (∑ u : Fin n, let d := (Finset.univ.filter (fun v : Fin n => adj u v = true)).card
      d * (d - 1)) ≤ n * (n - 1) := by
  let N (u : Fin n) := Finset.univ.filter (fun v : Fin n => adj u v = true)
  have unique : ∀ {u v x y : Fin n}, x ≠ y →
      x ∈ N u → y ∈ N u → x ∈ N v → y ∈ N v → u = v := by
    intro u v x y hxy hux huy hvx hvy
    have ux := (Finset.mem_filter.mp hux).2
    have uy := (Finset.mem_filter.mp huy).2
    have vx := (Finset.mem_filter.mp hvx).2
    have vy := (Finset.mem_filter.mp hvy).2
    have ne_of_adj {a b : Fin n} (h : adj a b = true) : a ≠ b := by
      rintro rfl
      rw [loop] at h
      contradiction
    by_contra huv
    exact hfree ⟨u, x, v, y, ne_of_adj ux, huv, ne_of_adj uy, (ne_of_adj vx).symm,
      hxy, ne_of_adj vy, ux, (symm x v).trans vx, vy, (symm y u).trans uy⟩
  simpa only [Fintype.card_fin, N] using cherry_count N unique

theorem target_bound : target_pred (1 / 2) := by
  refine ⟨by norm_num, ?_⟩
  intro n adj hn loop symm hfree
  let d (u : Fin n) := (Finset.univ.filter (fun v : Fin n => adj u v = true)).card
  let s : ℝ := ∑ u : Fin n, (d u : ℝ)
  let t : ℝ := ∑ u : Fin n, (d u : ℝ) ^ 2
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsum : (Finset.univ.filter (fun p : Fin n × Fin n => adj p.1 p.2 = true)).card = ∑ u, d u := by
    rw [← Finset.univ_product_univ, Finset.card_filter, Finset.sum_product]
    exact Finset.sum_congr rfl (fun u _ => by rw [← Finset.card_filter])
  have hterm (k : ℕ) : (k : ℝ) ^ 2 - (k : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
    cases k with
    | zero => norm_num
    | succ k => simp; ring
  have hcherry : t - s ≤ (n : ℝ) * ((n : ℝ) - 1) := by
    change (∑ u : Fin n, (d u : ℝ) ^ 2) - (∑ u : Fin n, (d u : ℝ)) ≤ _
    rw [← Finset.sum_sub_distrib]
    simp_rw [hterm]
    have hnat : (∑ u, d u * (d u - 1)) ≤ n * (n - 1) :=
      ordered_cherries n adj loop symm hfree
    exact_mod_cast hnat
  have hcs : s ^ 2 ≤ (n : ℝ) * t := by
    have h := sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun u : Fin n => (d u : ℝ))
    simpa only [Finset.card_univ, Fintype.card_fin, s, t] using h
  have hb : s ^ 2 - (n : ℝ) * s ≤ (n : ℝ) ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hcherry hn0
    nlinarith [sq_nonneg (n : ℝ)]
  have hsqrt : 0 ≤ (n : ℝ) * Real.sqrt n := mul_nonneg hn0 (Real.sqrt_nonneg _)
  have hsq : ((n : ℝ) * Real.sqrt n) ^ 2 = (n : ℝ) ^ 3 := by
    rw [mul_pow, Real.sq_sqrt hn0]
    ring
  have hfinal : s ≤ (n : ℝ) * Real.sqrt n + n := by
    by_cases h : s ≤ n
    · linarith
    · have hd : (0 : ℝ) ≤ s - n := by linarith
      have hd2 : (s - n) ^ 2 ≤ ((n : ℝ) * Real.sqrt n) ^ 2 := by
        rw [hsq]
        have hmul := mul_nonneg hn0 hd
        nlinarith
      have hroot := (sq_le_sq₀ hd hsqrt).mp hd2
      linarith
  rw [hsum, Nat.cast_sum]
  change s ≤ _
  linarith

#print axioms target_bound

end SharpBounds

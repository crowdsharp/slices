import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Locked CrowdSharp Wave 12 (50k Milestone) Constant Specification (`w12-skewed-chi2-triangular-floor-23-12` — Information Theory · Joint Range of f-Divergences):
    Skewed Pearson–Neyman χ² vs. Triangular-Discrimination Dominance Constant for Weights (23², 12²).
    Exact sharp dominance multiplier (u+v)² = 1225 bounding 529·χ²(P‖Q) + 144·χ²(Q‖P) below by C·Δ(P, Q), strictly exceeding the uncoupled sum u² + v² = 673 by 2uv = 552. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (n : ℕ) (p q : Fin n → ℝ),
    (∀ i : Fin n, 0 < p i ∧ 0 < q i) →
    (∑ i : Fin n, p i) = 1 → (∑ i : Fin n, q i) = 1 →
    C * (∑ i : Fin n, (p i - q i) ^ 2 / (p i + q i)) ≤
      (529 : ℝ) * (∑ i : Fin n, (p i - q i) ^ 2 / q i) +
      (144 : ℝ) * (∑ i : Fin n, (p i - q i) ^ 2 / p i)

end SharpBounds

namespace SharpBounds
private theorem weighted_triangular_term (a b p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    (a+b)^2 * ((p-q)^2 / (p+q)) ≤ a^2 * ((p-q)^2 / q) + b^2 * ((p-q)^2 / p) := by
  have hden : 0 < p+q := add_pos hp hq
  have comparison :
      a^2 * ((p-q)^2 / q) + b^2 * ((p-q)^2 / p) - (a+b)^2 * ((p-q)^2 / (p+q)) =
        ((p-q)^2 * (a*p-b*q)^2) / (p*q*(p+q)) := by
    field_simp [hp.ne', hq.ne', hden.ne']
    ring
  apply sub_nonneg.mp
  rw [comparison]
  positivity
private theorem skewed_probability_upper (a b C : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a ≠ b) (hC : 0 < C)
    (h : ∀ (n : ℕ) (p q : Fin n → ℝ),
      (∀ i, 0 < p i ∧ 0 < q i) → (∑ i, p i) = 1 → (∑ i, q i) = 1 →
      C * (∑ i, (p i - q i)^2 / (p i + q i)) ≤
        a^2 * (∑ i, (p i - q i)^2 / q i) + b^2 * (∑ i, (p i - q i)^2 / p i)) :
    C ≤ (a + b)^2 := by
  by_contra! hg
  have hsum : 0 < a + b := add_pos ha hb
  have hweights : 0 < a^2 + b^2 := by positivity
  have hgap : 0 < C / (a+b) - (a+b) := by
    apply sub_pos.mpr
    apply (lt_div_iff₀ hsum).2
    simpa only [pow_two] using hg
  let t := min (1/(2*(a+b))) ((C/(a+b)-(a+b))/(4*(a^2+b^2)))
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have htb : t * (2*(a+b)) ≤ 1 :=
    (le_div_iff₀ (show 0 < 2*(a+b) by positivity)).1 (min_le_left _ _)
  have hta : t * (4*(a^2+b^2)) ≤ C/(a+b)-(a+b) :=
    (le_div_iff₀ (show 0 < 4*(a^2+b^2) by positivity)).1 (min_le_right _ _)
  have haHalf : (1/2 : ℝ) ≤ 1-a*t := by nlinarith only [htb, mul_nonneg hb.le ht.le]
  have hbHalf : (1/2 : ℝ) ≤ 1-b*t := by nlinarith only [htb, mul_nonneg ha.le ht.le]
  have haTail : 0 < 1-a*t := lt_of_lt_of_le (by norm_num) haHalf
  have hbTail : 0 < 1-b*t := lt_of_lt_of_le (by norm_num) hbHalf
  have htailA : t/(1-a*t) ≤ 2*t := by
    apply (div_le_iff₀ haTail).2
    nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr haHalf)]
  have htailB : t/(1-b*t) ≤ 2*t := by
    apply (div_le_iff₀ hbTail).2
    nlinarith only [mul_nonneg ht.le (sub_nonneg.mpr hbHalf)]
  let p : Fin 2 → ℝ := ![b*t, 1-b*t]
  let q : Fin 2 → ℝ := ![a*t, 1-a*t]
  have hh := h 2 p q (by
    intro i
    fin_cases i
    · exact ⟨mul_pos hb ht, mul_pos ha ht⟩
    · exact ⟨hbTail, haTail⟩)
    (by simp [p, Fin.sum_univ_two]) (by simp [q, Fin.sum_univ_two])
  simp only [p,q,Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one] at hh
  let D := (a-b)^2*t
  have hD : 0 < D := mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hab)) ht
  have htri : (b*t-a*t)^2 / (b*t+a*t) = D/(a+b) := by
    have hd : 0 < b*t+a*t := add_pos (mul_pos hb ht) (mul_pos ha ht)
    dsimp only [D]
    field_simp [hd.ne', hsum.ne']
    ring
  have hdivA : (b*t-a*t)^2 / (a*t) = D/a := by
    dsimp only [D]
    field_simp [ha.ne', ht.ne']
    ring
  have hdivB : (b*t-a*t)^2 / (b*t) = D/b := by
    dsimp only [D]
    field_simp [hb.ne', ht.ne']
    ring
  have hremA : (1-b*t-(1-a*t))^2 / (1-a*t) = D*(t/(1-a*t)) := by
    dsimp only [D]
    field_simp [haTail.ne']
    ring
  have hremB : (1-b*t-(1-a*t))^2 / (1-b*t) = D*(t/(1-b*t)) := by
    dsimp only [D]
    field_simp [hbTail.ne']
    ring
  rw [htri, hdivA, hdivB, hremA, hremB] at hh
  have hrem : 0 ≤ (1-b*t-(1-a*t))^2 / ((1-b*t)+(1-a*t)) := by positivity
  have hL := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (a := D/(a+b)) hrem) hC.le
  have hRA := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (D/a)) (mul_le_mul_of_nonneg_left htailA hD.le)) (sq_nonneg a)
  have hRB := mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (D/b)) (mul_le_mul_of_nonneg_left htailB hD.le)) (sq_nonneg b)
  have hbalance : D*(C/(a+b)) ≤ D*((a+b) + 2*(a^2+b^2)*t) := by
    calc
      _ = C*(D/(a+b)) := by ring
      _ ≤ a^2*(D/a + D*(2*t)) + b^2*(D/b + D*(2*t)) := (hL.trans hh).trans (add_le_add hRA hRB)
      _ = _ := by field_simp [ha.ne', hb.ne']; ring
  have hc : C/(a+b) ≤ (a+b) + 2*(a^2+b^2)*t := le_of_mul_le_mul_left hbalance hD
  nlinarith only [hc, hta, hgap]

theorem target_bound : target_pred (1225) := by
  refine ⟨by norm_num, ?_⟩
  intro n p q h _ _
  have hw (i : Fin n) := weighted_triangular_term 23 12 (p i) (q i) (h i).1 (h i).2
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => hw i
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hs
  norm_num at hs ⊢
  exact hs

theorem upper_bound_for_any_valid_constant (C : ℝ) (h : target_pred C) : C ≤ 1225 := by
  have hh := skewed_probability_upper 23 12 C (by norm_num) (by norm_num) (by norm_num) h.1 (by
    intro n p q hp hmassp hmassq
    have hi := h.2 n p q hp hmassp hmassq
    norm_num at hi ⊢
    exact hi)
  norm_num at hh
  exact hh

end SharpBounds

#print axioms SharpBounds.target_bound
#print axioms SharpBounds.upper_bound_for_any_valid_constant

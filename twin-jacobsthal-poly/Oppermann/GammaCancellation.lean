import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
Revised Lemma 3.5. The published sieve closed forms and Mertens bounds are
explicit hypotheses. The cancellation and piecewise error comparison are
proved here. The result holds for any real `γ`, in particular Euler's constant.
-/
namespace Oppermann

noncomputable def sieveH (s : ℝ) : ℝ :=
  if s ≤ 1 then Real.exp (-2) / s
  else if s ≤ 2 then Real.exp (-2)
  else if s ≤ 3 then Real.exp (-s)
  else 3 * Real.exp (-s) / s

theorem sieveH_pos {s : ℝ} (hs : 0 < s) : 0 < sieveH s := by
  unfold sieveH
  split_ifs <;> positivity

theorem sieveH_le_three_exp_div {s : ℝ} (hs : 2 ≤ s) :
    sieveH s ≤ 3 * Real.exp (-s) / s := by
  have hspos : 0 < s := by linarith
  unfold sieveH
  rw [if_neg (by linarith : ¬s ≤ 1)]
  split_ifs with hs2 hs3
  · have he : s = 2 := le_antisymm hs2 hs
    subst s
    have := Real.exp_pos (-2)
    linarith
  · apply (le_div_iff₀ hspos).2
    nlinarith [Real.exp_pos (-s)]
  · exact le_rfl

theorem scaled_sieveH_bound {s : ℝ} (hs : 2 ≤ s) :
    Real.exp 2 * sieveH s ≤ 3 * Real.exp (2 - s) / s := by
  calc
    Real.exp 2 * sieveH s ≤ Real.exp 2 * (3 * Real.exp (-s) / s) :=
      mul_le_mul_of_nonneg_left (sieveH_le_three_exp_div hs) (Real.exp_pos 2).le
    _ = 3 * Real.exp (2 - s) / s := by
      rw [sub_eq_add_neg, Real.exp_add]
      ring

theorem exp_gamma_cancellation (γ s e : ℝ) :
    Real.exp (-γ) * (2 * Real.exp γ / s + e) =
      2 / s + Real.exp (-γ) * e := by
  rw [Real.exp_neg]
  field_simp

theorem exp_gamma_cancellation_product (γ L s a b : ℝ) :
    (Real.exp (-γ) / L * a) * (Real.exp γ / s * b) =
      1 / L * a * (b / s) := by
  calc
    _ = (Real.exp (-γ) * Real.exp γ) * (1 / L * a * (b / s)) := by ring
    _ = _ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- Lemma 3.5, upper bound, given the cited upper closed form and Mertens estimate. -/
theorem gamma_cancellation_upper {γ ε C s z V F : ℝ}
    (hs : 0 < s) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hF : F = 2 * Real.exp γ / s)
    (hV : V < Real.exp (-γ) / Real.log z * (1 + 1 / (2 * (Real.log z)^2))) :
    V * (F + ε * C * Real.exp 2 * sieveH s) <
      1 / Real.log z * (1 + 1 / (2 * (Real.log z)^2)) *
        (2 / s + Real.exp (-γ) * ε * C * Real.exp 2 * sieveH s) := by
  rw [hF]
  have hbracket : 0 < 2 * Real.exp γ / s + ε * C * Real.exp 2 * sieveH s := by
    have hh := sieveH_pos hs
    positivity
  calc
    _ < (Real.exp (-γ) / Real.log z * (1 + 1 / (2 * (Real.log z)^2))) *
        (2 * Real.exp γ / s + ε * C * Real.exp 2 * sieveH s) :=
      mul_lt_mul_of_pos_right hV hbracket
    _ = _ := by
      have hc := exp_gamma_cancellation γ s (ε * C * Real.exp 2 * sieveH s)
      calc
        _ = (1 / Real.log z * (1 + 1 / (2 * (Real.log z)^2))) *
            (Real.exp (-γ) * (2 * Real.exp γ / s + ε * C * Real.exp 2 * sieveH s)) := by ring
        _ = _ := by rw [hc]; ring

theorem lower_closed_form_error_bound {γ ε C s f : ℝ}
    (hs : 2 ≤ s) (hε : 0 ≤ ε) (hC : 0 ≤ C)
    (hf : f = 2 * Real.exp γ * Real.log (s - 1) / s) :
    Real.exp γ / s *
        (2 * Real.log (s - 1) - 3 * Real.exp (-γ) * ε * C * Real.exp (2 - s)) ≤
      f - ε * C * Real.exp 2 * sieveH s := by
  have herr := mul_le_mul_of_nonneg_left (scaled_sieveH_bound hs) (mul_nonneg hε hC)
  rw [hf]
  have heq : Real.exp γ / s *
      (2 * Real.log (s - 1) - 3 * Real.exp (-γ) * ε * C * Real.exp (2 - s)) =
      2 * Real.exp γ * Real.log (s - 1) / s - ε * C * (3 * Real.exp (2 - s) / s) := by
    rw [Real.exp_neg]
    field_simp [(Real.exp_pos γ).ne']; ring
  rw [heq]
  nlinarith

/-- Lemma 3.5, lower bound; includes `2 ≤ s < 3` using the proved error majorant. -/
theorem gamma_cancellation_lower {γ ε C s z V f : ℝ}
    (hs : 2 ≤ s) (hε : 0 ≤ ε) (hC : 0 ≤ C) (hVnonneg : 0 ≤ V)
    (hf : f = 2 * Real.exp γ * Real.log (s - 1) / s)
    (hV : Real.exp (-γ) / Real.log z * (1 - 1 / (2 * (Real.log z)^2)) < V)
    (hbracket : 0 < 2 * Real.log (s - 1) -
      3 * Real.exp (-γ) * ε * C * Real.exp (2 - s)) :
    1 / Real.log z * (1 - 1 / (2 * (Real.log z)^2)) *
        ((2 * Real.log (s - 1) - 3 * Real.exp (-γ) * ε * C * Real.exp (2 - s)) / s) <
      V * (f - ε * C * Real.exp 2 * sieveH s) := by
  have hspos : 0 < s := by linarith
  have hpos : 0 < Real.exp γ / s *
      (2 * Real.log (s - 1) - 3 * Real.exp (-γ) * ε * C * Real.exp (2 - s)) :=
    mul_pos (div_pos (Real.exp_pos γ) hspos) hbracket
  calc
    _ = (Real.exp (-γ) / Real.log z * (1 - 1 / (2 * (Real.log z)^2))) *
        (Real.exp γ / s * (2 * Real.log (s - 1) -
          3 * Real.exp (-γ) * ε * C * Real.exp (2 - s))) := by
      exact (exp_gamma_cancellation_product γ (Real.log z) s
        (1 - 1 / (2 * (Real.log z)^2))
        (2 * Real.log (s - 1) - 3 * Real.exp (-γ) * ε * C * Real.exp (2 - s))).symm
    _ < V * (Real.exp γ / s * (2 * Real.log (s - 1) -
        3 * Real.exp (-γ) * ε * C * Real.exp (2 - s))) :=
      mul_lt_mul_of_pos_right hV hpos
    _ ≤ _ := mul_le_mul_of_nonneg_left (lower_closed_form_error_bound hs hε hC hf) hVnonneg

end Oppermann

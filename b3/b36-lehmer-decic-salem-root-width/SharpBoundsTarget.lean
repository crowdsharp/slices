import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Certified Rational Enclosure Width for Lehmer's Decic Salem Root λ₁₀ ≈ 1.1762808 (`exists (lo hi : Q), 1 < lo <= lambda_10 <= hi and hi - lo <= C  (lambda_10 = 1.176280818...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ lo hi : ℚ, (1 : ℝ) < (lo : ℝ) ∧ (lo : ℝ) ≤ (hi : ℝ) ∧ ((hi : ℝ) - (lo : ℝ)) ≤ C ∧ ∀ x : ℝ, (1 : ℝ) < x ∧ x ^ 10 + x ^ 9 - x ^ 7 - x ^ 6 - x ^ 5 - x ^ 4 - x ^ 3 + x + 1 = 0 → (lo : ℝ) ≤ x ∧ x ≤ (hi : ℝ)

end SharpBounds

namespace SharpBounds
theorem target_bound : target_pred (1/1000000000000000000000000000000) := by
  refine ⟨588140409129958753272035169237/500000000000000000000000000000,47051232730396700261762813539/40000000000000000000000000000,by norm_num,by norm_num,by norm_num,?_⟩
  intro x ⟨hx,he⟩
  have sub_strict {a b c d : ℝ} (h₁ : a ≤ b) (h₂ : d<c) : a-c < b-d := by linarith
  let g : ℝ → ℝ := fun x => (x^9 + 11*x^8 + 54*x^7 + 155*x^6 + 286*x^5 + 350*x^4 + 280*x^3 + 134*x^2 + 26*x - 5)-1/x
  have mon : StrictMonoOn g (Set.Ioi 0) := by
    intro a ha b hb hab
    change 0<a at ha
    change 0<b at hb
    dsimp only [g]
    apply sub_strict _ (one_div_lt_one_div_of_lt ha hab)
    gcongr <;> linarith
  have hn : x-1 ≠ 0 := sub_ne_zero.mpr hx.ne'
  have hg : g (x-1)=0 := by
    apply (mul_left_cancel₀ (a:=x-1) hn)
    rw [mul_zero]
    dsimp only [g]
    field_simp [hn]
    nlinarith only [he]
  have hl : g ((588140409129958753272035169237/500000000000000000000000000000:ℝ)-1) < 0 := by norm_num [g]
  have hh : 0 < g ((47051232730396700261762813539/40000000000000000000000000000:ℝ)-1) := by norm_num [g]
  push_cast
  constructor
  · by_contra! hbad
    have ht := mon (show x-1 ∈ Set.Ioi 0 from sub_pos.mpr hx) (show (588140409129958753272035169237/500000000000000000000000000000:ℝ)-1 ∈ Set.Ioi 0 by norm_num) (sub_lt_sub_right hbad 1)
    linarith
  · by_contra! hbad
    have ht := mon (show (47051232730396700261762813539/40000000000000000000000000000:ℝ)-1 ∈ Set.Ioi 0 by norm_num) (show x-1 ∈ Set.Ioi 0 from sub_pos.mpr hx) (sub_lt_sub_right hbad 1)
    linarith
end SharpBounds

#print axioms SharpBounds.target_bound

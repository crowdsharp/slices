import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Positivity.Basic
import Mathlib.Tactic.Ring.RingNF

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24CongruentNumberEllipticEquivBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24CongruentNumberEllipticEquivBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under co/b24-congruent-number-elliptic-equiv/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec: positive integer `n` is a congruent number iff the elliptic curve
    `y² = x³ - n² x` has a rational point `(x, y)` with `y ≠ 0` (`C = 1` exact equivalence). -/
def B24CongruentNumberEllipticEquivBound (C : ℝ) : Prop :=
  C = 1 ∧ ∀ n : ℕ, 0 < n →
    ((∃ a b c : ℚ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ a * b = 2 * (n : ℚ)) ↔
     (∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x))

theorem target_bound : B24CongruentNumberEllipticEquivBound (1) := by
  refine ⟨rfl, ?_⟩
  intro n hn
  let q : ℚ := n
  have hq : 0 < q := by
    dsimp only [q]
    exact_mod_cast hn
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,htri,hab⟩
    change a * b = 2 * q at hab
    let s := (a + c) / b
    let x := q * s
    let y := 2 * q * x / b
    have hs : 0 < s := div_pos (add_pos ha hc) hb
    have hx : 0 < x := mul_pos hq hs
    have hy : 0 < y := div_pos (mul_pos (mul_pos (by norm_num) hq) hx) hb
    refine ⟨x, y, hy.ne', ?_⟩
    change y ^ 2 = x ^ 3 - q ^ 2 * x
    have hsb : s * b = a + c := div_mul_cancel₀ _ hb.ne'
    have hyb : y * b = 2 * q * x := div_mul_cancel₀ _ hb.ne'
    have hproduct : b ^ 2 * (s ^ 2 - 1) = 2 * a * s * b := calc
      _ = (s * b)^2 - b^2 := by ring
      _ = (a + c)^2 - b^2 := by rw [hsb]
      _ = _ := by
        rw [show 2*a*s*b = 2*a*(s*b) by ring, hsb]
        linear_combination -htri
    apply mul_right_cancel₀ (pow_ne_zero 2 hb.ne')
    calc
      y^2 * b^2 = (y*b)^2 := by ring
      _ = (2*q*x)^2 := by rw [hyb]
      _ = _ := by
        dsimp only [x]
        linear_combination -(q^3*s)*hproduct - (2*q^3*s^2)*hab
  · rintro ⟨x, y, hy, he⟩
    change y ^ 2 = x ^ 3 - q ^ 2 * x at he
    let a := (x^2-q^2)/y
    let b := (2*q*x)/y
    let c := (x^2+q^2)/y
    have hab : a*b = 2*q := by
      dsimp only [a,b]
      field_simp [hy]
      linear_combination -he
    have hne : a*b ≠ 0 := hab ▸ (mul_pos (by norm_num) hq).ne'
    have hc : c ≠ 0 := div_ne_zero ((add_pos_of_nonneg_of_pos (sq_nonneg x)
      (sq_pos_of_pos hq)).ne') hy
    refine ⟨|a|, |b|, |c|, abs_pos.mpr (left_ne_zero_of_mul hne),
      abs_pos.mpr (right_ne_zero_of_mul hne), abs_pos.mpr hc, ?_, ?_⟩
    · simp only [sq_abs]
      dsimp only [a,b,c]
      field_simp [hy]
      ring
    · rw [← abs_mul, hab, abs_of_nonneg (mul_nonneg (by norm_num) hq.le)]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

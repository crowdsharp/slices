import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.NumberTheory.Real.GoldenRatio

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under li/b53-liouville-phi-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Effective Liouville Irrationality Bound of `φ`:
    for all `p : ℤ` and `q ≥ 1`, `C / q^2 ≤ |((1 + Real.sqrt 5) / 2) - p / q|`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
    C / ((q : ℝ) ^ 2) ≤ |((1 + Real.sqrt 5) / 2) - (p : ℝ) / (q : ℝ)|

private theorem distanceToInteger {x c : ℝ} (hl : 1+c ≤ x) (hu : x+c ≤ 2)
    (p : ℤ) : c ≤ |x-p| := by
  by_cases hp : p ≤ 1
  · have hpR : (p : ℝ) ≤ 1 := by exact_mod_cast hp
    exact (by linarith only [hl, hpR] : c ≤ x-p).trans (le_abs_self _)
  · have hpR : (2 : ℝ) ≤ p := by exact_mod_cast (show 2 ≤ p by omega)
    exact (by linarith only [hu, hpR] : c ≤ -(x-p)).trans (neg_le_abs _)

private theorem boundFromInteger {u v c Q : ℝ} {w : ℤ}
    (hc : 0 < c) (hQ : 0 < Q) (hv : 0 < v) (hcv : c*v ≤ 1)
    (hw : w ≠ 0) (he : (w : ℝ)/Q = u*v) :
    c/Q ≤ |u| := by
  have h1 : (1 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast Int.one_le_abs hw
  have h2 : 1/Q ≤ |(w:ℝ)/Q| := by
    rw [abs_div, abs_of_pos hQ]
    exact div_le_div_of_nonneg_right h1 hQ.le
  rw [he, abs_mul, abs_of_pos hv] at h2
  calc
    c/Q = c*(1/Q) := by ring
    _ ≤ c*(|u| *v) := mul_le_mul_of_nonneg_left h2 hc.le
    _ = |u| *(c*v) := by ring
    _ ≤ |u| *1 := mul_le_mul_of_nonneg_left hcv (abs_nonneg _)
    _ = |u| := mul_one _

private theorem quadraticBound {x c : ℝ} (b d : ℤ)
    (hroot : x^2 = (b:ℝ)*x + (d:ℝ)) (hx : Irrational x)
    (hc : 0 < c) (hl : 1+c ≤ x) (hu : x+c ≤ 2)
    (hv : 0 < 2*x-b-c/4) (hcV : c*(2*x-b+c/4) ≤ 1)
    (p : ℤ) (q : ℕ) (hq : 1 ≤ q) :
    c/(q:ℝ)^2 ≤ |x-(p:ℝ)/q| := by
  rcases eq_or_lt_of_le hq with hq1 | hq2
  · subst q
    simpa only [Nat.cast_one, one_pow, div_one] using distanceToInteger hl hu p
  let y : ℝ := (p:ℝ)/q
  have hqR : (2 : ℝ) ≤ (q:ℝ) := by exact_mod_cast (show 2 ≤ q by omega)
  have hqPos : 0 < (q:ℝ) := by linarith only [hqR]
  change c/(q:ℝ)^2 ≤ |x-y|
  by_contra! hlt
  have hsmall : |x-y| ≤ c/4 := hlt.le.trans (div_le_div_of_nonneg_left hc.le
    (by norm_num) (by nlinarith only [hqR, sq_nonneg ((q:ℝ)-2)]))
  have hclose := abs_le.mp hsmall
  have hvp : 0 < y+x-b := by linarith only [hv, hclose.2]
  have hvc : c*(y+x-b) ≤ 1 := (mul_le_mul_of_nonneg_left
    (by linarith only [hclose.1] : y+x-b ≤ 2*x-b+c/4) hc.le).trans hcV
  let w : ℤ := p^2-b*p*(q:ℤ)-d*(q:ℤ)^2
  have he : (w:ℝ)/(q:ℝ)^2 = (y-x)*(y+x-b) := by
    calc
      _ = y^2 - (b:ℝ)*y - (d:ℝ) := by
        dsimp [w, y]
        push_cast
        field_simp [hqPos.ne']
        <;> ring
      _ = _ := by linear_combination hroot
  have hy : y ≠ x := by
    have h := hx.ne_rational p (q:ℤ)
    simpa only [y, Int.cast_natCast] using h.symm
  have hw : w ≠ 0 := by
    intro hw
    have hh := he
    rw [hw, Int.cast_zero, zero_div] at hh
    exact (mul_ne_zero (sub_ne_zero.mpr hy) hvp.ne') hh.symm
  have h := boundFromInteger hc (pow_pos hqPos 2) hvp hvc hw he
  rw [abs_sub_comm] at h
  exact hlt.not_ge h

theorem target_bound : target_pred (381966/1000000) := by
  refine ⟨by norm_num, ?_⟩
  intro p q hq
  have hlo : (1618033/1000000 : ℝ) ≤ Real.goldenRatio := by
    have h : (2236066/1000000 : ℝ) ≤ Real.sqrt 5 := Real.le_sqrt_of_sq_le (by norm_num)
    unfold Real.goldenRatio
    linarith only [h]
  have hhi : Real.goldenRatio ≤ (1618034/1000000 : ℝ) := by
    have h : Real.sqrt 5 ≤ (2236068/1000000 : ℝ) := Real.sqrt_le_iff.mpr (by norm_num)
    unfold Real.goldenRatio
    linarith only [h]
  refine quadraticBound (x := Real.goldenRatio) (c := (381966/1000000 : ℝ)) 1 1
    ?_ Real.goldenRatio_irrational (by norm_num) ?_ ?_ ?_ ?_ p q hq
  · simpa only [Int.cast_one, one_mul] using Real.goldenRatio_sq
  · linarith only [hlo]
  · linarith only [hhi]
  · norm_num
    linarith only [hlo]
  · norm_num
    linarith only [hhi]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Complex.Norm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.SmaleCubicD3SharpFactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : SmaleCubicD3SharpFactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/sm/smale-cubic-d3-sharp-factor/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Degree d = 3 Smale Mean-Value Constant (∀ Monic Cubic P(z) = z³ + a z² + b z, min_{P'(ζ)=0} |P(ζ)/ζ| ≤ C · |b|, Sharp C = 2/3!) (`smale-cubic-d3-sharp-factor`):
    Sharp Smale Mean-Value constant C = 2/3 for all monic complex cubic polynomials. -/
def SmaleCubicD3SharpFactorBound (C : ℝ) : Prop :=
  (2 / 3 : ℝ) ≤ C ∧
  ∀ a b : ℂ, b ≠ 0 →
    ∃ ζ : ℂ, 3 * (ζ ^ 2) + 2 * a * ζ + b = 0 ∧ ζ ≠ 0 ∧
      ‖(ζ ^ 2) + a * ζ + b‖ ≤ C * ‖b‖

theorem target_bound : SmaleCubicD3SharpFactorBound (2/3) := by
  refine ⟨le_rfl, ?_⟩
  intro a b hb
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (a^2-3*b) (n := 2) (by decide)
  let u := (-a+s)/3
  let v := (-a-s)/3
  have hsum : u+v = -(2/3:ℂ)*a := by dsimp only [u,v]; ring
  have hprod : u*v = b/3 := by
    dsimp only [u,v]
    linear_combination -hs/9
  have huv : u*v ≠ 0 := by rw [hprod]; exact div_ne_zero hb (by norm_num)
  have hu : u ≠ 0 := fun h => huv (by rw [h,zero_mul])
  have hv : v ≠ 0 := fun h => huv (by rw [h,mul_zero])
  have hchoose (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) (hnorm : ‖x‖ ≤ ‖y‖)
      (hxys : x+y = -(2/3:ℂ)*a) (hxyp : x*y = b/3) :
      ∃ ζ : ℂ, 3*ζ^2 + 2*a*ζ + b = 0 ∧ ζ ≠ 0 ∧
        ‖ζ^2+a*ζ+b‖ ≤ (2/3:ℝ) * ‖b‖ := by
    refine ⟨x, ?_, hx, ?_⟩
    · linear_combination 3*x*hxys - 3*hxyp
    · have hid : x^2+a*x+b = (b/6) * (3-x/y) := by
        have ha : a = -(3/2:ℂ)*(x+y) := by linear_combination (3/2:ℂ)*hxys
        have hb : b = 3*x*y := by linear_combination -3*hxyp
        rw [ha,hb]
        field_simp [hy]
        ring
      have hratio : ‖x/y‖ ≤ 1 := by
        rw [norm_div, div_le_iff₀ (norm_pos_iff.mpr hy), one_mul]
        exact hnorm
      have hbnd : ‖(3:ℂ)-x/y‖ ≤ 4 := by
        have h := norm_sub_le (3:ℂ) (x/y)
        rw [Complex.norm_ofNat] at h
        linarith
      rw [hid, norm_mul, norm_div, Complex.norm_ofNat]
      calc
        _ ≤ (‖b‖/6)*4 := mul_le_mul_of_nonneg_left hbnd (div_nonneg (norm_nonneg _) (by norm_num))
        _ = _ := by ring
  rcases le_total ‖u‖ ‖v‖ with h | h
  · exact hchoose u v hu hv h hsum hprod
  · exact hchoose v u hv hu h (by rw [add_comm]; exact hsum) (by rw [mul_comm]; exact hprod)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

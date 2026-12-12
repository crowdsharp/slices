import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under li/b53-liouville-cbrt2-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Effective Liouville Irrationality Bound of `∛2`:
    for all `p : ℤ` and `q ≥ 1`, `C / q^3 ≤ |((2 : ℝ) ^ ((1 : ℝ) / 3)) - p / q|`. -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (p : ℤ) (q : ℕ), 1 ≤ q →
    C / ((q : ℝ) ^ 3) ≤ |((2 : ℝ) ^ ((1 : ℝ) / 3)) - (p : ℝ) / (q : ℝ)|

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

private noncomputable def root : ℝ := (2 : ℝ)^((1:ℝ)/3)

private theorem root_cube : root^3 = 2 := by
  unfold root
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), show
    (1:ℝ)/3 * (↑(3:ℕ):ℝ) = 1 by norm_num, Real.rpow_one]

private theorem root_bounds : (12599/10000 : ℝ) ≤ root ∧ root ≤ (12600/10000 : ℝ) := by
  have hp : 0 ≤ root := Real.rpow_nonneg (by norm_num) _
  constructor
  · by_contra! h
    have h' := pow_lt_pow_left₀ h hp (n := 3) (by decide)
    rw [root_cube] at h'
    norm_num at h'
  · by_contra! h
    have h' := pow_lt_pow_left₀ h (by norm_num) (n := 3) (by decide)
    rw [root_cube] at h'
    norm_num at h'

private theorem root_irrational : Irrational root := by
  apply irrational_nrt_of_notint_nrt 3 2 (by simpa only [Int.cast_ofNat] using root_cube)
    ?_ (by decide)
  rintro ⟨z, hz⟩
  have hlo : (1 : ℝ) < z := by linarith only [root_bounds.1, hz]
  have hhi : (z : ℝ) < 2 := by linarith only [root_bounds.2, hz]
  have hlo' : (1 : ℤ) < z := by exact_mod_cast hlo
  have hhi' : (z : ℤ) < 2 := by exact_mod_cast hhi
  omega

theorem target_bound : target_pred (206299/1000000) := by
  refine ⟨by norm_num, ?_⟩
  intro p q hq
  let c : ℝ := (206299/1000000 : ℝ)
  have hc : 0 < c := by norm_num [c]
  change c/(q:ℝ)^3 ≤ |root-(p:ℝ)/q|
  have ⟨hlo,hhi⟩ := root_bounds
  rcases (show q=1 ∨ q=2 ∨ 3≤q by omega) with rfl | rfl | hq3
  · simpa only [Nat.cast_one, one_pow, div_one] using
      distanceToInteger (c := c) (by dsimp [c]; linarith only [hlo])
        (by dsimp [c]; linarith only [hhi]) p
  · change c/(2:ℝ)^3 ≤ |root-(p:ℝ)/2|
    by_cases hp : p ≤ 2
    · have h : (p:ℝ) ≤ 2 := by exact_mod_cast hp
      exact (by dsimp [c]; linarith only [h, hlo] : c/(2:ℝ)^3 ≤ root-(p:ℝ)/2).trans
        (le_abs_self _)
    · have h : (3:ℝ) ≤ p := by exact_mod_cast (show (3:ℤ) ≤ p by omega)
      exact (by dsimp [c]; linarith only [h, hhi] : c/(2:ℝ)^3 ≤ -(root-(p:ℝ)/2)).trans
        (neg_le_abs _)
  · let y : ℝ := (p:ℝ)/q
    have hqR : (3:ℝ) ≤ q := by exact_mod_cast hq3
    have hqPos : 0 < (q:ℝ) := by linarith only [hqR]
    change c/(q:ℝ)^3 ≤ |root-y|
    by_contra! hlt
    have hclose : |root-y| ≤ c/27 := hlt.le.trans (div_le_div_of_nonneg_left hc.le
      (by norm_num) (by exact_mod_cast (show 27 ≤ q^3 by
        simpa only [Nat.reducePow] using Nat.pow_le_pow_left hq3 3)))
    obtain ⟨hL,hU⟩ := abs_le.mp hclose
    have hyPos : 0 ≤ y := by dsimp [c] at hU; linarith only [hU, hlo]
    have hyHi : y ≤ (1268/1000 : ℝ) := by dsimp [c] at hL; linarith only [hL, hhi]
    have hxPos : 0 < root := by linarith only [hlo]
    have hv : 0 < y^2+y*root+root^2 := by positivity
    have hvB : y^2+y*root+root^2 ≤ (1268/1000:ℝ)^2 +
        (1268/1000)*(12600/10000)+(12600/10000)^2 := by gcongr
    have hcv : c * (y^2+y*root+root^2) ≤ 1 :=
      (mul_le_mul_of_nonneg_left hvB hc.le).trans (by norm_num [c])
    let w : ℤ := p^3-2*(q:ℤ)^3
    have he : (w:ℝ)/(q:ℝ)^3 = (y-root)*(y^2+y*root+root^2) := by
      calc
        _ = y^3-2 := by dsimp [w,y]; push_cast; field_simp [hqPos.ne']
        _ = _ := by linear_combination root_cube
    have hy : y ≠ root := by
      simpa only [y, Int.cast_natCast] using (root_irrational.ne_rational p (q:ℤ)).symm
    have hw : w ≠ 0 := by
      intro h
      rw [h, Int.cast_zero, zero_div] at he
      exact (mul_ne_zero (sub_ne_zero.mpr hy) hv.ne') he.symm
    have h := boundFromInteger hc (pow_pos hqPos 3) hv hcv hw he
    rw [abs_sub_comm] at h
    exact hlt.not_ge h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

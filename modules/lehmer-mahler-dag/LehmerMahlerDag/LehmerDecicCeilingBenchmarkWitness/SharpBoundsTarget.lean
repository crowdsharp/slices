import LehmerMahlerDag.Specs
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

open scoped Classical

namespace LehmerMahlerDag.LehmerDecicCeilingBenchmarkWitness

open Polynomial
open scoped Polynomial

private noncomputable def Q : ℝ[X] := X^5 + X^4 - C 5 * X^3 - C 5 * X^2 + C 4 * X + C 3

private theorem q_monic : Q.IsMonicOfDegree 5 := by
  apply (Polynomial.isMonicOfDegree_iff _ _).mpr
  constructor
  · unfold Q
    compute_degree!
  · norm_num [Q, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow, Polynomial.coeff_C]

private theorem root_between (a b : ℝ) (hab : a ≤ b)
    (ha : Q.eval a < 0) (hb : 0 < Q.eval b) :
    ∃ r, a < r ∧ r < b ∧ Q.eval r = 0 := by
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc hab Q.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (Q.eval a) (Q.eval b) from ⟨ha.le,hb.le⟩)
  change Q.eval r = 0 at hz
  exact ⟨r, lt_of_le_of_ne hr.1 (fun h => by rw [h,hz] at ha; exact (lt_irrefl 0) ha),
    lt_of_le_of_ne hr.2 (fun h => by rw [← h,hz] at hb; exact (lt_irrefl 0) hb), hz⟩

private theorem root_between_rev (a b : ℝ) (hab : a ≤ b)
    (ha : 0 < Q.eval a) (hb : Q.eval b < 0) :
    ∃ r, a < r ∧ r < b ∧ Q.eval r = 0 := by
  obtain ⟨r, hr, hz⟩ := intermediate_value_Icc' hab Q.continuous.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (Q.eval b) (Q.eval a) from ⟨hb.le,ha.le⟩)
  change Q.eval r = 0 at hz
  exact ⟨r, lt_of_le_of_ne hr.1 (fun h => by rw [h,hz] at ha; exact (lt_irrefl 0) ha),
    lt_of_le_of_ne hr.2 (fun h => by rw [← h,hz] at hb; exact (lt_irrefl 0) hb), hz⟩

private theorem quintic_factor :
    ∃ a b c d r : ℝ, -2 < a ∧ a < b ∧ b < c ∧ c < d ∧ d < 2 ∧
      2 < r ∧ r < (59 / 50 : ℝ) + (50 / 59 : ℝ) ∧
      Q = (X-C a)*(X-C b)*(X-C c)*(X-C d)*(X-C r) := by
  obtain ⟨a,ha₀,ha₁,ha⟩ := root_between (-2) (-7/4) (by norm_num) (by norm_num [Q]) (by norm_num [Q])
  obtain ⟨b,hb₀,hb₁,hb⟩ := root_between_rev (-7/4) (-1) (by norm_num) (by norm_num [Q]) (by norm_num [Q])
  obtain ⟨c,hc₀,hc₁,hc⟩ := root_between (-1) 0 (by norm_num) (by norm_num [Q]) (by norm_num [Q])
  obtain ⟨d,hd₀,hd₁,hd⟩ := root_between_rev 0 1 (by norm_num) (by norm_num [Q]) (by norm_num [Q])
  obtain ⟨r,hr₀,hr₁,hr⟩ := root_between 2 (59/50+50/59) (by norm_num) (by norm_num [Q]) (by norm_num [Q])
  let P := (X-C a)*(X-C b)*(X-C c)*(X-C d)*(X-C r)
  have hm (x : ℝ) : (X - C x).IsMonicOfDegree 1 :=
    ⟨natDegree_X_sub_C _, monic_X_sub_C _⟩
  have hmP : P.IsMonicOfDegree 5 := (((hm a).mul (hm b)).mul (hm c) |>.mul (hm d)).mul (hm r)
  have hdeg := q_monic.natDegree_sub_lt (by decide) hmP
  let S : Finset ℝ := {a,b,c,d,r}
  have hcard : S.card = 5 := by
    have hab : a < b := ha₁.trans hb₀
    have hbc : b < c := hb₁.trans hc₀
    have hcd : c < d := hc₁.trans hd₀
    have hdr : d < r := by linarith
    have H (x y z : ℝ) (h : x < y) (h' : y < z) : x ≠ z := (h.trans h').ne
    simp [S, hab.ne, hbc.ne, hcd.ne, hdr.ne, H a b c hab hbc,
      H a b d hab (hbc.trans hcd), H a b r hab (hbc.trans (hcd.trans hdr)),
      H b c d hbc hcd, H b c r hbc (hcd.trans hdr), H c d r hcd hdr]
  have hzero : Q - P = 0 := by
    apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero' _ S
    · intro x hx
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [P, ha, hb, hc, hd, hr]
    · rwa [hcard]
  exact ⟨a,b,c,d,r,ha₀,ha₁.trans hb₀,hb₁.trans hc₀,hc₁.trans hd₀,
    hd₁.trans (by norm_num),hr₀,hr₁,sub_eq_zero.mp hzero⟩

private noncomputable def Quad (r : ℝ) : ℂ[X] := X^2 - C (r : ℂ) * X + 1

private theorem factor_quad (r : ℝ) (z w : ℂ)
    (hs : z+w = (r:ℂ)) (hp : z*w = 1) :
    Quad r = (X-C z)*(X-C w) := by
  symm
  calc
    _ = X^2-(C z+C w)*X+C z*C w := by ring
    _ = Quad r := by rw [← map_add, hs, ← map_mul, hp, map_one, Quad]

private theorem inner_quad (r : ℝ) (hl : -2 ≤ r) (hu : r ≤ 2) :
    (Quad r).mahlerMeasure = 1 := by
  let a := r/2
  have ha : a^2 ≤ 1 := by
    dsimp [a]
    nlinarith [mul_nonneg (show 0 ≤ r+2 by linarith) (show 0 ≤ 2-r by linarith)]
  let b := Real.sqrt (1-a^2)
  have hb : b^2 = 1-a^2 := Real.sq_sqrt (sub_nonneg.mpr ha)
  let z : ℂ := ⟨a,b⟩
  let w : ℂ := ⟨a,-b⟩
  have hs : z+w = (r:ℂ) := by
    apply Complex.ext
    · change a+a = r
      dsimp [a]
      ring
    · change b + -b = 0
      ring
  have hp : z*w = 1 := by
    apply Complex.ext
    · change a*a-b*(-b)=1
      nlinarith
    · change a*(-b)+b*a=0
      ring
  have hz : ‖z‖ = 1 := by
    have H : ‖z‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change a*a+b*b=1
      nlinarith
    nlinarith [norm_nonneg z]
  have hw : ‖w‖ = 1 := by
    have H : ‖w‖^2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      change a*a+(-b)*(-b)=1
      nlinarith
    nlinarith [norm_nonneg w]
  rw [factor_quad r z w hs hp, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C, hz, hw]
  norm_num

private theorem outer_quad (r : ℝ) (hl : 2 < r) (hu : r < (59 / 50 : ℝ) + (50 / 59 : ℝ)) :
    (Quad r).mahlerMeasure < 118 / 100 := by
  let D := Real.sqrt (r^2-4)
  have hD : D^2 = r^2-4 := Real.sq_sqrt (by nlinarith)
  have hD₀ : 0 ≤ D := Real.sqrt_nonneg _
  let z := (r+D)/2
  let w := (r-D)/2
  have hs : z+w = r := by dsimp [z,w]; ring
  have hp : z*w = 1 := by dsimp [z,w]; nlinarith
  have hz : 1 < z := by dsimp [z]; linarith
  have hw₀ : 0 < w := by
    by_contra hw
    have h := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ z by linarith) (le_of_not_gt hw)
    linarith
  have hw : w < 1 := by
    by_contra hw
    have h := le_mul_of_one_le_right (show 0 ≤ z by linarith) (le_of_not_gt hw)
    linarith
  let U : ℝ := 59/50
  have hU₀ : 0 < U := by norm_num [U]
  have hU₁ : w < U := hw.trans (by norm_num [U])
  have hpoly : 0 < (U-z)*(U-w) := by
    have H := mul_pos hU₀ (sub_pos.mpr hu)
    have hUV : U * (50/59 : ℝ) = 1 := by norm_num [U]
    change 0 < U * ((U + 50/59)-r) at H
    calc
      0 < U*((U+50/59)-r) := H
      _ = U^2 + U*(50/59) - U*r := by ring
      _ = U^2 - U*(z+w) + z*w := by rw [hUV, hs, hp]; ring
      _ = (U-z)*(U-w) := by ring
  have hZU : z < U := sub_pos.mp (pos_of_mul_pos_left hpoly (sub_nonneg.mpr hU₁.le))
  have hcS : (z:ℂ)+(w:ℂ) = (r:ℂ) := by exact_mod_cast hs
  have hcP : (z:ℂ)*(w:ℂ) = 1 := by exact_mod_cast hp
  rw [factor_quad r _ _ hcS hcP, mahlerMeasure_mul, mahlerMeasure_X_sub_C, mahlerMeasure_X_sub_C,
    Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ z),
    Real.norm_of_nonneg hw₀.le, max_eq_right hz.le, max_eq_left hw.le, mul_one]
  exact lt_of_lt_of_eq hZU (by norm_num [U])

private noncomputable def L : ℤ[X] :=
  X^10 + X^9 - X^7 - X^6 - X^5 - X^4 - X^3 + X + 1



private theorem l_monic : L.IsMonicOfDegree 10 := by
  apply (Polynomial.isMonicOfDegree_iff _ _).mpr
  constructor
  · unfold L
    compute_degree!
  · norm_num [L, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

private theorem l_constant : (L.coeff 0).natAbs = 1 := by
  norm_num [L, Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_X_pow]

private theorem reciprocal_eval (z : ℂ) (hz : z ≠ 0) :
    (L.map (Int.castRingHom ℂ)).eval z = z^5 * (Q.map (algebraMap ℝ ℂ)).eval (z+z⁻¹) := by
  simp [L, Q]
  field_simp
  ring

private theorem reciprocal_factor (a b c d r : ℝ)
    (h : Q = (X-C a)*(X-C b)*(X-C c)*(X-C d)*(X-C r)) :
    L.map (Int.castRingHom ℂ) = Quad a * Quad b * Quad c * Quad d * Quad r := by
  have h' : Q.map (algebraMap ℝ ℂ) =
      (X-C (a:ℂ))*(X-C (b:ℂ))*(X-C (c:ℂ))*(X-C (d:ℂ))*(X-C (r:ℂ)) := by
    rw [h]
    simp
  apply Polynomial.funext
  intro z
  by_cases hz : z = 0
  · subst z
    norm_num [L,Quad]
  · rw [reciprocal_eval _ hz, h']
    have cEval (u : ℝ) : (Quad u).eval z = z * (z+z⁻¹-(u:ℂ)) := by
      simp [Quad]
      field_simp
      ring
    simp only [eval_mul, cEval, eval_sub, eval_X, eval_C]
    ring
theorem lehmer_decic_118_ceil_ok : LehmerMahlerDag.Specs.LehmerDecicCeilingBenchmarkWitnessSpec := by
  refine ⟨L, l_monic.monic, l_monic.natDegree_eq, l_constant, ?_⟩
  obtain ⟨a,b,c,d,r,ha,hab,hbc,hcd,hd,hr,hr',hQ⟩ := quintic_factor
  rw [reciprocal_factor a b c d r hQ]
  simp only [mahlerMeasure_mul, inner_quad a ha.le (by linarith),
    inner_quad b (by linarith) (by linarith), inner_quad c (by linarith) (by linarith),
    inner_quad d (by linarith) hd.le, one_mul]
  exact outer_quad r hr hr'

end LehmerMahlerDag.LehmerDecicCeilingBenchmarkWitness

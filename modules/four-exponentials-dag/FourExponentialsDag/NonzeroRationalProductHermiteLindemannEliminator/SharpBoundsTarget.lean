import FourExponentialsDag.Specs
import Mathlib.NumberTheory.Transcendental.Lindemann.AnalyticalPart
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.Algebraic.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Topology.Algebra.Order.Floor

open scoped Classical

namespace FourExponentialsDag.NonzeroRationalProductHermiteLindemannEliminator


open Polynomial Filter Complex
open scoped Topology Nat

private theorem relation_with_nonzero_constant (x : ℂ) (hx : x ≠ 0)
    (f : ℤ[X]) (hf : f ≠ 0) (hfx : aeval x f = 0) :
    ∃ g : ℤ[X], g.coeff 0 ≠ 0 ∧ aeval x g = 0 := by
  by_cases h0 : f.coeff 0 = 0
  · have he : X * f.divX = f := by simpa [h0] using f.X_mul_divX_add
    have hd : f.divX ≠ 0 := by
      intro h
      simp [h] at he
      exact hf he.symm
    have hroot : aeval x f.divX = 0 := by
      have h := congrArg (aeval x) he
      simp [hfx, hx] at h
      exact h
    exact relation_with_nonzero_constant x hx f.divX hd hroot
  · exact ⟨f, h0, hfx⟩
termination_by f.natDegree
decreasing_by
  rw [natDegree_divX_eq_natDegree_tsub_one]
  have hpos : 0 < f.natDegree := by
    by_contra! h
    exact hf (by simpa [h0] using (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero h)))
  omega

private theorem exp_one_transcendental : Transcendental ℚ (Complex.exp 1) := by
  intro ha
  obtain ⟨p, hp, hpa⟩ := (IsFractionRing.isAlgebraic_iff ℤ ℚ ℂ).mpr ha
  obtain ⟨g, hg0, hga⟩ := relation_with_nonzero_constant _ (Complex.exp_ne_zero _) p hp hpa
  let S := Finset.Icc 1 g.natDegree
  let f : ℤ[X] := ∏ i ∈ S, (X - C (i : ℤ))
  have hf0 : f.eval 0 ≠ 0 := by
    simp only [f, Polynomial.eval_prod, eval_sub, eval_X, eval_C, zero_sub]
    apply Finset.prod_ne_zero_iff.mpr
    intro i hi
    have hi' : (i : ℤ) ≠ 0 := by exact_mod_cast (show i ≠ 0 by have := (Finset.mem_Icc.mp hi).1; omega)
    simpa using hi'
  have hfne : f ≠ 0 := fun h => hf0 (by simp [h])
  have hroot (i : ℕ) (hi : i ∈ S) : (i : ℂ) ∈ f.aroots ℂ := by
    rw [Polynomial.mem_aroots]
    refine ⟨hfne, ?_⟩
    simp only [f, map_prod]
    apply Finset.prod_eq_zero hi
    simp
  have hSeries : ∑ i ∈ S, (g.coeff i : ℂ) * Complex.exp i = -(g.coeff 0 : ℂ) := by
    rw [Polynomial.aeval_eq_sum_range] at hga
    simp only [zsmul_eq_mul, ← Complex.exp_nat_mul, mul_one] at hga
    rw [Nat.range_succ_eq_Icc_zero] at hga
    have hsplit : Finset.Icc 0 g.natDegree = insert 0 S := by
      ext i
      simp only [S, Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp [S]), Nat.cast_zero, Complex.exp_zero, mul_one] at hga
    linear_combination hga
  obtain ⟨c, hc⟩ := LindemannWeierstrass.exp_polynomial_approx f hf0
  let W : ℝ := ∑ i ∈ S, ‖(g.coeff i : ℂ)‖
  have hW : 0 ≤ W := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let b : ℝ := max 1 |c|
  have hb : 0 < b := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hlim : Tendsto (fun n : ℕ => (W * b) * (b ^ n / (n ! : ℝ))) atTop (𝓝 0) := by
    simpa using (FloorSemiring.tendsto_pow_div_factorial_atTop b).const_mul (W * b)
  have hev := hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  obtain ⟨r, hr, hrp⟩ :=
    Nat.exists_infinite_primes (max (N + 1) (max ((f.eval 0).natAbs + 1) ((g.coeff 0).natAbs + 1)))
  obtain ⟨u, hu, v, _, hApprox⟩ := hc r (by omega) hrp
  let z : ℤ := -(u * g.coeff 0) - (r : ℤ) * ∑ i ∈ S, g.coeff i * v.eval (i : ℤ)
  have hz : z ≠ 0 := by
    intro he
    have hD : (r : ℤ) ∣ u * g.coeff 0 := by
      refine ⟨-(∑ i ∈ S, g.coeff i * v.eval (i : ℤ)), ?_⟩
      change -(u * g.coeff 0) - (r : ℤ) * ∑ i ∈ S, g.coeff i * v.eval (i : ℤ) = 0 at he
      linarith
    rcases Int.Prime.dvd_mul' hrp hD with hh | hh
    · exact hu hh
    · have hz := Nat.le_of_dvd (Int.natAbs_pos.mpr hg0) (Int.natCast_dvd.mp hh)
      omega
  have hCast : (z : ℂ) =
      ∑ i ∈ S, (g.coeff i : ℂ) * ((u : ℂ) * Complex.exp i - (r : ℂ) * aeval (i : ℂ) v) := by
    have heval (i : ℕ) : (↑(v.eval (i : ℤ)) : ℂ) = aeval (i : ℂ) v := by
      simpa using (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (i : ℤ) v).symm
    calc
      _ = -(u : ℂ) * (g.coeff 0 : ℂ) - (r : ℂ) *
            ∑ i ∈ S, (g.coeff i : ℂ) * aeval (i : ℂ) v := by
        simp only [z, Int.cast_sub, Int.cast_neg, Int.cast_mul, Int.cast_natCast, Int.cast_sum,
          neg_mul, heval]
      _ = (u : ℂ) * (∑ i ∈ S, (g.coeff i : ℂ) * Complex.exp i) -
            (r : ℂ) * ∑ i ∈ S, (g.coeff i : ℂ) * aeval (i : ℂ) v := by rw [hSeries]; ring
      _ = _ := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
  have hErr : ‖(z : ℂ)‖ ≤ W * (b ^ r / ((r - 1)! : ℝ)) := by
    rw [hCast]
    refine (norm_sum_le _ _).trans ?_
    change _ ≤ (∑ i ∈ S, ‖(g.coeff i : ℂ)‖) * _
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i hi
    rw [norm_mul]
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    have h1 := hApprox (hroot i hi)
    simp only [zsmul_eq_mul, nsmul_eq_mul] at h1
    refine h1.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    exact (le_abs_self (c ^ r)).trans (by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (le_max_right _ _) _)
  have hsmall : W * (b ^ r / ((r - 1)! : ℝ)) < 1 := by
    have hh := hN (r - 1) (by omega)
    have hpw : b ^ r = b ^ (r - 1) * b := by
      conv_lhs => rw [show r = (r - 1) + 1 by omega]
      exact pow_succ _ _
    rw [hpw]
    calc
      _ = (W * b) * (b ^ (r - 1) / ((r - 1)! : ℝ)) := by ring
      _ < 1 := hh
  have hzAbs : (1 : ℝ) ≤ ‖(z : ℂ)‖ := by
    rw [Complex.norm_intCast, ← Int.cast_abs]
    exact_mod_cast (show (1 : ℤ) ≤ |z| by have := abs_pos.mpr hz; omega)
  exact (not_lt_of_ge hzAbs) (hErr.trans_lt hsmall)

theorem hermite_lindemann_rat_exp_ok : FourExponentialsDag.Specs.NonzeroRationalProductHermiteLindemannEliminatorSpec := by
  intro q hq ha
  have hqd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_nz
  have heq : (q.den : ℂ) * (q : ℂ) = (q.num : ℂ) := by
    rw [Rat.cast_def]
    field_simp
  have he : IsAlgebraic ℚ (Complex.exp (q.num : ℂ)) := by
    rw [← heq, Complex.exp_nat_mul]
    exact ha.pow _
  have hn : q.num ≠ 0 := by
    intro hh
    apply hq
    have hzero : (q : ℂ) = 0 := (mul_eq_zero.mp (heq.trans (by simp [hh]))).resolve_left hqd
    exact_mod_cast hzero
  have hm : IsAlgebraic ℚ (Complex.exp (1 : ℂ) ^ q.num.natAbs) := by
    by_cases hp : 0 ≤ q.num
    · rw [← Complex.exp_nat_mul, mul_one]
      have hcast : (q.num.natAbs : ℂ) = (q.num : ℂ) :=
        by simpa only [Int.cast_natCast] using congrArg (fun a : ℤ => (a : ℂ)) (Int.natAbs_of_nonneg hp)
      rw [hcast]
      exact he
    · rw [← Complex.exp_nat_mul, mul_one]
      have hcast : (q.num.natAbs : ℂ) = -(q.num : ℂ) := by
        have hcast' : (q.num.natAbs : ℤ) = -q.num := by rw [Int.natCast_natAbs, abs_of_neg (lt_of_not_ge hp)]
        simpa only [Int.cast_natCast, Int.cast_neg] using congrArg (fun a : ℤ => (a : ℂ)) hcast'
      rw [hcast, Complex.exp_neg]
      exact IsAlgebraic.inv_iff.mpr he
  exact exp_one_transcendental (IsAlgebraic.of_pow (Int.natAbs_pos.mpr hn) hm)

end FourExponentialsDag.NonzeroRationalProductHermiteLindemannEliminator

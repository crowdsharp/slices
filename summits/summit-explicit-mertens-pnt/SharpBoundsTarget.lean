import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.NumberTheory.AbelSummation
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.Primorial
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.Harmonic.GammaDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/- The Mertens constant identification and coarse logarithmic error proof are
   from Alben Weeks's EulerCellRH archive, as ported in mertens-tail-sharp.
   The product transfer and finite interval certificates are supplied here. -/

/- ProductPerturbation -/
section MertensSource0

namespace ExplicitMertensDag.CoarseTail

theorem gamma_lower : (9/16 : ℝ) < Real.eulerMascheroniConstant := by
  apply lt_trans _ (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 63)
  rw [Real.eulerMascheroniSeq]
  norm_num only [Nat.cast_ofNat]
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
  have hh : (4723/1000 : ℝ) < (harmonic 63 : ℝ) := by
    norm_num [harmonic_succ]
  linarith only [hh, Real.log_two_lt_d9]

theorem gamma_upper : Real.eulerMascheroniConstant < (59/100 : ℝ) := by
  apply lt_trans (Real.eulerMascheroniConstant_lt_eulerMascheroniSeq' 64)
  rw [Real.eulerMascheroniSeq']
  norm_num only [Nat.cast_ofNat, OfNat.ofNat_ne_zero, ite_false]
  rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]
  have hh : (harmonic 64 : ℝ) < 4745/1000 := by
    norm_num [harmonic_succ]
  linarith only [hh, Real.log_two_gt_d9]

theorem normalized_constant_upper :
    Real.exp (-Real.eulerMascheroniConstant) ≤ (4/7 : ℝ) := by
  have he : (7/4 : ℝ) ≤ Real.exp (9/16) := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 9/16) 5)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ]
  rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
  exact (by norm_num : (4/7 : ℝ)⁻¹ = 7/4) ▸ he.trans (Real.exp_le_exp.mpr gamma_lower.le)

theorem normalized_constant_lower :
    (11/20 : ℝ) ≤ Real.exp (-Real.eulerMascheroniConstant) := by
  have he : Real.exp (59/100 : ℝ) ≤ 20/11 := by
    have h := Real.exp_bound' (x := (59/100 : ℝ)) (by norm_num) (by norm_num) (n := 5) (by decide)
    norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
    linarith only [h]
  rw [Real.exp_neg, le_inv_comm₀ (by norm_num) (Real.exp_pos _)]
  norm_num
  exact (Real.exp_le_exp.mpr gamma_upper.le).trans he

/-- At log size at least ten, even the larger logarithmic error constant
`189/125` implies the locked product error. -/
theorem perturbation (L P : ℝ) (hL : 10 ≤ L) (hP : 0 < P)
    (he : |Real.log P + Real.eulerMascheroniConstant + Real.log L| ≤ (189/125)/L) :
    |P - Real.exp (-Real.eulerMascheroniConstant)/L| ≤ 1/L^2 := by
  have hLp : 0 < L := by linarith
  let E := Real.log P + Real.eulerMascheroniConstant + Real.log L
  let G := Real.exp (-Real.eulerMascheroniConstant)
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hE : |E| ≤ (189/125)/L := he
  have hsmall : |E| ≤ 189/1250 := hE.trans (by
    have h := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 189/125)
      (by norm_num : (0 : ℝ) < 10) hL
    convert h using 1 <;> norm_num)
  have hexp : Real.exp E = P / (G/L) := by
    dsimp [E, G]
    rw [Real.exp_add, Real.exp_add, Real.exp_log hP, Real.exp_log hLp, Real.exp_neg]
    field_simp
  have hrewrite : P - G/L = G/L * (Real.exp E - 1) := by
    rw [hexp]
    have hGL : G/L ≠ 0 := (div_pos (Real.exp_pos _) hLp).ne'
    rw [mul_sub, mul_one, ← mul_div_assoc, mul_comm (G/L) P, mul_div_cancel_right₀ _ hGL]
  have herr : |Real.exp E - 1| ≤ |E| * (1 + 189/1250) := by
    have h := Real.abs_exp_sub_one_sub_id_le (show |E| ≤ 1 by linarith)
    calc
      _ = |(Real.exp E - 1 - E) + E| := by congr 1 <;> ring
      _ ≤ |Real.exp E - 1 - E| + |E| := abs_add_le _ _
      _ ≤ E ^ 2 + |E| := by linarith
      _ = |E| * (1 + |E|) := by rw [← sq_abs E]; ring
      _ ≤ _ := by gcongr
  change |P - G/L| ≤ _
  rw [hrewrite, abs_mul, abs_of_nonneg (div_nonneg hG hLp.le)]
  calc
    G/L * |Real.exp E - 1| ≤ G/L * (((189/125)/L) * (1 + 189/1250)) := by
      gcongr
      exact herr.trans (by gcongr)
    _ ≤ (4/7 : ℝ)/L * (((189/125)/L) * (1 + 189/1250)) := by
      gcongr
      exact normalized_constant_upper
    _ ≤ _ := by
      rw [show (4/7 : ℝ)/L * (((189/125)/L) * (1 + 189/1250)) =
        ((4/7 : ℝ) * (189/125) * (1 + 189/1250)) / L^2 by ring]
      gcongr
      norm_num

#print axioms normalized_constant_lower
#print axioms normalized_constant_upper
#print axioms perturbation

end ExplicitMertensDag.CoarseTail

end MertensSource0

/- PrimePrefixArithmetic -/
section MertensSource1

namespace ExplicitMertensDag.FiniteArithmetic

noncomputable def primeProduct (n : ℕ) : ℝ :=
  ∏ p ∈ Finset.range n, if p.Prime then 1 - 1/(p : ℝ) else 1

theorem prefix_succ {n : ℕ} :
    primeProduct (n + 1) = primeProduct n * (if n.Prime then 1 - 1/(n : ℝ) else 1) :=
  Finset.prod_range_succ _ _

theorem prefix_eq_locked (n : ℕ) :
    primeProduct (n + 1) = ((Finset.Icc 2 n).filter Nat.Prime).prod (fun p => 1 - 1/(p : ℝ)) := by
  rw [primeProduct, ← Finset.prod_filter]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
  exact ⟨fun ⟨hp, h⟩ => ⟨⟨h.two_le, by omega⟩, h⟩, fun ⟨⟨_, hp⟩, h⟩ => ⟨by omega, h⟩⟩

theorem prefix_pos (n : ℕ) : 0 < primeProduct n := by
  apply Finset.prod_pos
  intro p _
  split
  · rename_i hp
    have h : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    rw [sub_pos]
    exact (div_lt_one (by positivity)).mpr h
  · exact zero_lt_one

theorem prefix_antitone : Antitone primeProduct := by
  apply antitone_nat_of_succ_le
  intro n
  rw [prefix_succ]
  apply mul_le_of_le_one_right (prefix_pos n).le
  split
  · have : (0 : ℝ) ≤ 1 / (n : ℝ) := by positivity
    exact sub_le_self _ this
  · exact le_rfl

/-- Fuel-bounded counterpart of the well-founded odd trial division in Mathlib. -/
def leastOdd (n k : ℕ) : ℕ → ℕ
  | 0 => n
  | fuel + 1 =>
    if n < k*k then n else if n % k = 0 then k else leastOdd n (k + 2) fuel

theorem leastOdd_eq (n k fuel : ℕ) (h : n < (k + 2*fuel)^2) :
    leastOdd n k fuel = Nat.minFacAux n k := by
  induction fuel generalizing k with
  | zero =>
    have hk : n < k*k := by simpa [pow_two] using h
    simp [leastOdd, Nat.minFacAux, hk]
  | succ f ih =>
    rw [leastOdd, Nat.minFacAux]
    simp only [Nat.dvd_iff_mod_eq_zero]
    split
    · rfl
    · split
      · rfl
      · apply ih
        convert h using 2 <;> omega

def primeFlag (n : ℕ) : Bool :=
  decide (2 ≤ n) && (if n % 2 = 0 then decide (n = 2) else decide (leastOdd n 3 100 = n))

theorem primeFlag_iff {n : ℕ} (hn : n < 40000) : primeFlag n = true ↔ n.Prime := by
  unfold primeFlag
  rw [Nat.prime_def_minFac, Nat.minFac_eq]
  by_cases h : n % 2 = 0
  · have hd := (Nat.dvd_iff_mod_eq_zero).mpr h
    simp only [h, hd, ite_true, Bool.and_eq_true, decide_eq_true_eq]
    exact and_congr_right (fun _ => eq_comm)
  · have hd : ¬ 2 ∣ n := fun d => h (Nat.dvd_iff_mod_eq_zero.mp d)
    simp only [ite_eq_right h, ite_eq_right hd, Bool.and_eq_true, decide_eq_true_eq,
      leastOdd_eq n 3 100 (hn.trans (by decide))]

def scale : ℕ := 1000000000

def step (n : ℕ) (bounds : ℕ × ℕ) : ℕ × ℕ :=
  if primeFlag n then
    (bounds.1*(n - 1)/n, (bounds.2*(n - 1)+(n - 1))/n)
  else bounds

def run (start : ℕ) : ℕ → (ℕ × ℕ) → (ℕ × ℕ)
  | 0, bounds => bounds
  | fuel + 1, bounds => run (start + 1) fuel (step start bounds)

def Certified (n : ℕ) (bounds : ℕ × ℕ) : Prop :=
  (bounds.1 : ℝ)/scale ≤ primeProduct n ∧ primeProduct n ≤ (bounds.2 : ℝ)/scale

private theorem ceil_product (b n : ℕ) (hn : 0 < n) :
    b*(n - 1) ≤ (b*(n - 1)+(n - 1))/n*n := by
  let x := b*(n - 1)+(n - 1)
  have h := Nat.mod_add_div x n
  have hl := Nat.mod_lt x hn
  rw [Nat.mul_comm n] at h
  change _ ≤ x/n*n
  omega

private theorem step_sound {n : ℕ} {bounds : ℕ × ℕ} (hn : n < 40000)
    (hb : Certified n bounds) : Certified (n + 1) (step n bounds) := by
  by_cases hp : Nat.Prime n
  · have hprime := (primeFlag_iff hn).mpr hp
    have hN : (0 : ℝ) < n := by exact_mod_cast hp.pos
    have hNs : 1 ≤ n := hp.one_lt.le
    have hfac : 0 ≤ 1 - 1/(n : ℝ) :=
      sub_nonneg.mpr ((div_le_iff₀ hN).mpr (by simpa using (show (1 : ℝ) ≤ n by exact_mod_cast hNs)))
    have hscale : (0 : ℝ) < scale := by norm_num [scale]
    have hloN := Nat.div_mul_le_self (bounds.1*(n - 1)) n
    have hupN := ceil_product bounds.2 n hp.pos
    have hlo : ((bounds.1*(n - 1)/n : ℕ) : ℝ) ≤ bounds.1 * (1 - 1/(n : ℝ)) := by
      apply (le_of_mul_le_mul_right ?_ hN)
      convert (show ((bounds.1*(n - 1)/n : ℕ) : ℝ) * n ≤
          (bounds.1 : ℝ) * (n - 1 : ℝ) by
        simpa only [Nat.cast_mul, Nat.cast_sub hNs, Nat.cast_one] using
          (show ((bounds.1*(n - 1)/n*n : ℕ) : ℝ) ≤ (bounds.1*(n - 1) : ℕ) by exact_mod_cast hloN)) using 1
      field_simp
    have hup : bounds.2 * (1 - 1/(n : ℝ)) ≤ (((bounds.2*(n - 1)+(n - 1))/n : ℕ) : ℝ) := by
      apply (le_of_mul_le_mul_right ?_ hN)
      convert (show (bounds.2 : ℝ) * (n - 1 : ℝ) ≤
          (((bounds.2*(n - 1)+(n - 1))/n : ℕ) : ℝ) * n by
        simpa only [Nat.cast_mul, Nat.cast_sub hNs, Nat.cast_one] using
          (show ((bounds.2*(n - 1) : ℕ) : ℝ) ≤
            ((bounds.2*(n - 1)+(n - 1))/n*n : ℕ) by exact_mod_cast hupN)) using 1
      field_simp
    simp only [Certified, step, hprime, ite_true, prefix_succ, hp]
    constructor
    · calc
        _ ≤ (bounds.1 * (1 - 1/(n : ℝ)))/scale := div_le_div_of_nonneg_right hlo hscale.le
        _ = (bounds.1 : ℝ)/scale * (1 - 1/(n : ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hb.1 hfac
    · refine (mul_le_mul_of_nonneg_right hb.2 hfac).trans ?_
      convert div_le_div_of_nonneg_right hup hscale.le using 1
      ring
  · have hflag : primeFlag n = false := Bool.eq_false_iff.mpr (fun h => hp ((primeFlag_iff hn).mp h))
    simpa [Certified, step, hflag, prefix_succ, hp] using hb

theorem initial : Certified 0 (scale, scale) := by norm_num [Certified, primeProduct, scale]

theorem run_sound (start fuel : ℕ) (bounds : ℕ × ℕ)
    (hmax : start + fuel ≤ 40000) (hb : Certified start bounds) :
    Certified (start + fuel) (run start fuel bounds) := by
  induction fuel generalizing start bounds with
  | zero => simpa [run] using hb
  | succ f ih =>
    rw [run, show start + (f + 1) = start + 1 + f by omega]
    exact ih (start + 1) (step start bounds) (by omega) (step_sound (by omega) hb)

theorem next_checkpoint {start fuel : ℕ} {before after : ℕ × ℕ}
    (hmax : start + fuel ≤ 40000) (hb : Certified start before)
    (hc : run start fuel before = after) : Certified (start + fuel) after :=
  hc ▸ run_sound start fuel before hmax hb

#print axioms prefix_eq_locked
#print axioms next_checkpoint

end ExplicitMertensDag.FiniteArithmetic

end MertensSource1

/- JacobsthalFormal.SupportAbelIdentityV215 -/
section MertensSource2

set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

def supportCumulative (c : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k

theorem supportCumulative_measurable (c : ℕ → ℝ) : Measurable (supportCumulative c) :=
  (measurable_of_countable (fun n : ℕ => ∑ k ∈ Finset.Icc 0 n, c k)).comp Nat.measurable_floor

theorem supportCumulative_integrable (c : ℕ → ℝ) (a b : ℝ) :
    IntegrableOn (supportCumulative c) (Set.Icc a b) := by
  apply Measure.integrableOn_of_bounded (M := ∑ k ∈ Finset.Icc 0 ⌊b⌋₊, ‖c k‖)
    (measure_Icc_lt_top.ne) (supportCumulative_measurable c).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  apply (norm_sum_le _ _).trans
  exact Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc le_rfl (Nat.floor_le_floor ht.2)) (fun _ _ _ => norm_nonneg _)

/-- Exact Abel error identity for any cumulative sequence and C1 comparison
primitive. No analytic estimate on that sequence is assumed here. -/
theorem support_abel_error_identity (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hdG : ContinuousOn (deriv G) (Set.Icc a b)) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k =
      (∫ t in a..b, f t*deriv G t) + f b*(supportCumulative c b-G b) -
      f a*(supportCumulative c a-G a) -
      ∫ t in a..b, deriv f t*(supportCumulative c t-G t) := by
  have hfc : ContinuousOn f (Set.Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hGc : ContinuousOn G (Set.Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hdf.integrableOn_Icc)
  have hdGi : IntervalIntegrable (deriv G) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr (hdG.integrableOn_Icc)
  have hdfA : IntervalIntegrable (fun t => deriv f t*supportCumulative c t) volume a b := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
    exact (supportCumulative_integrable c a b).continuousOn_mul hdf isCompact_Icc
  have hdfG : IntervalIntegrable (fun t => deriv f t*G t) volume a b :=
    hdfi.mul_continuousOn (by simpa only [Set.uIcc_of_le hab] using hGc)
  have hfGp : IntervalIntegrable (fun t => f t*deriv G t) volume a b :=
    hdGi.continuousOn_mul (by simpa only [Set.uIcc_of_le hab] using hfc)
  have habelf := sum_mul_eq_sub_sub_integral_mul c ha hab hf hdf.integrableOn_Icc
  rw [← integral_of_le hab] at habelf
  have hparts := integral_deriv_mul_eq_sub
    (fun t ht => (hf t (by simpa only [Set.uIcc_of_le hab] using ht)).hasDerivAt)
    (fun t ht => (hG t (by simpa only [Set.uIcc_of_le hab] using ht)).hasDerivAt)
    hdfi hdGi
  rw [integral_add hdfG hfGp] at hparts
  simp_rw [mul_sub]
  rw [integral_sub hdfA hdfG]
  change _ = _ at habelf
  dsimp only [supportCumulative] at *
  linarith

end
end JacobsthalFormal

end MertensSource2

/- JacobsthalFormal.SupportAbelBoundsV215 -/
section MertensSource3

set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

theorem support_abel_error_integrable (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hG : ContinuousOn G (Set.Icc a b))
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    IntervalIntegrable (fun t => deriv f t*(supportCumulative c t-G t)) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  have hE : IntegrableOn (fun t => supportCumulative c t-G t) (Set.Icc a b) :=
    (supportCumulative_integrable c a b).sub hG.integrableOn_Icc
  exact IntegrableOn.continuousOn_mul hdf hE isCompact_Icc

/-- An increasing weight needs a lower error bound throughout the interval
and only an upper error bound at the right endpoint. -/
theorem support_abel_upper_increasing (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hdG : ContinuousOn (deriv G) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv f t)
    (hlower : ∀ t ∈ Set.Icc a b, -δ ≤ supportCumulative c t-G t)
    (hupper : supportCumulative c b-G b ≤ ε) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k ≤
      (∫ t in a..b, f t*deriv G t) + (ε+δ)*f b := by
  have hGc : ContinuousOn G (Set.Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdf.integrableOn_Icc
  have hEi := support_abel_error_integrable c hab hGc hdf
  have hmono := integral_mono_on hab (hdfi.mul_const (-δ)) hEi
    (fun t ht => mul_le_mul_of_nonneg_left (hlower t ht) (hinc t ht))
  rw [intervalIntegral.integral_mul_const, integral_deriv_eq_sub
    (fun t ht => hf t (by simpa only [Set.uIcc_of_le hab] using ht)) hdfi] at hmono
  have hb := mul_le_mul_of_nonneg_left hupper hfb
  have ha' := mul_le_mul_of_nonneg_left (hlower a ⟨le_rfl,hab⟩) hfa
  rw [support_abel_error_identity c ha hab hf hG hdf hdG]
  nlinarith

/-- A decreasing weight needs an upper error bound throughout the interval
and only a lower error bound at the left endpoint. -/
theorem support_abel_upper_decreasing (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hdG : ContinuousOn (deriv G) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0)
    (hupper : ∀ t ∈ Set.Icc a b, supportCumulative c t-G t ≤ ε)
    (hlower : -δ ≤ supportCumulative c a-G a) :
    ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k ≤
      (∫ t in a..b, f t*deriv G t) + (ε+δ)*f a := by
  have hGc : ContinuousOn G (Set.Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdf.integrableOn_Icc
  have hEi := support_abel_error_integrable c hab hGc hdf
  have hmono := integral_mono_on hab (hdfi.mul_const ε) hEi
    (fun t ht => mul_le_mul_of_nonpos_left (hupper t ht) (hdec t ht))
  rw [intervalIntegral.integral_mul_const, integral_deriv_eq_sub
    (fun t ht => hf t (by simpa only [Set.uIcc_of_le hab] using ht)) hdfi] at hmono
  have hb := mul_le_mul_of_nonneg_left (hupper b ⟨hab,le_rfl⟩) hfb
  have ha' := mul_le_mul_of_nonneg_left hlower hfa
  rw [support_abel_error_identity c ha hab hf hG hdf hdG]
  nlinarith

end
end JacobsthalFormal

end MertensSource3

/- JacobsthalFormal.SupportPrimeHarmonicV215 -/
section MertensSource4

set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

def supportPrimeReciprocal (p : ℕ) : ℝ := if Nat.Prime p then 1/(p : ℝ) else 0
def supportPrimeHarmonic (t : ℝ) : ℝ := supportCumulative supportPrimeReciprocal t
def supportPrimeError (B t : ℝ) : ℝ := supportPrimeHarmonic t - (Real.log (Real.log t)+B)
def supportPrimeWindow (a b : ℝ) : Finset ℕ := (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊).filter Nat.Prime
def supportPrimeWeighted (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∑ p ∈ supportPrimeWindow a b, f p/(p : ℝ)

theorem supportPrimeWindow_mem {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {p : ℕ} :
    p ∈ supportPrimeWindow a b ↔ a < p ∧ (p : ℝ) ≤ b ∧ Nat.Prime p := by
  simp only [supportPrimeWindow,Finset.mem_filter,Finset.mem_Ioc,Nat.floor_lt ha,Nat.le_floor_iff hb]
  tauto

theorem supportPrimeWeighted_eq (a b : ℝ) (f : ℝ → ℝ) :
    supportPrimeWeighted a b f =
      ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f p*supportPrimeReciprocal p := by
  unfold supportPrimeWeighted supportPrimeWindow
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  simp only [supportPrimeReciprocal]
  split_ifs <;> simp [div_eq_mul_inv]

theorem support_loglog_hasDeriv {t B : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => Real.log (Real.log x)+B) (1/(t*Real.log t)) t := by
  have ht0 : 0 < t := by linarith
  have hL : 0 < Real.log t := Real.log_pos ht
  convert ((Real.hasDerivAt_log ht0.ne').log hL.ne').add_const B using 1 <;> field_simp <;> ring

theorem support_loglog_deriv_continuous {a b B : ℝ} (ha : 1 < a) :
    ContinuousOn (deriv (fun x : ℝ => Real.log (Real.log x)+B)) (Set.Icc a b) := by
  have hc : ContinuousOn (fun x : ℝ => 1/(x*Real.log x)) (Set.Icc a b) := by
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
    · intro t ht
      change t ≠ 0
      linarith [ht.1]
    · intro t ht
      change t*Real.log t ≠ 0
      have ht1 : 1<t := ha.trans_le ht.1
      exact (mul_pos (by linarith) (Real.log_pos ht1)).ne'
  apply hc.congr
  intro t ht
  exact (support_loglog_hasDeriv (B := B) (ha.trans_le ht.1)).deriv

/-- The paper's increasing-weight prime sum comparison, with the error
hypotheses stated explicitly rather than assumed as external axioms. -/
theorem supportPrimeWeighted_upper_increasing {a b B δ ε : ℝ} {f : ℝ → ℝ}
    (ha : 1 < a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv f t)
    (hlower : ∀ t ∈ Set.Icc a b, -δ ≤ supportPrimeError B t)
    (hupper : supportPrimeError B b ≤ ε) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) + (ε+δ)*f b := by
  have hG : ∀ t ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun x => Real.log (Real.log x)+B) t :=
    fun t ht => (support_loglog_hasDeriv (ha.trans_le ht.1)).differentiableAt
  have h := support_abel_upper_increasing supportPrimeReciprocal (by linarith) hab hf hG hdf
    (support_loglog_deriv_continuous ha) hfa hfb hinc hlower hupper
  rw [← supportPrimeWeighted_eq] at h
  have he : (∫ t in a..b, f t*deriv (fun x => Real.log (Real.log x)+B) t) =
      ∫ t in a..b, f t/(t*Real.log t) := by
    apply integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
    dsimp only
    rw [(support_loglog_hasDeriv (B := B) (ha.trans_le ht'.1)).deriv]
    ring
  rwa [he] at h

theorem supportPrimeWeighted_upper_decreasing {a b B δ ε : ℝ} {f : ℝ → ℝ}
    (ha : 1 < a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0)
    (hupper : ∀ t ∈ Set.Icc a b, supportPrimeError B t ≤ ε)
    (hlower : -δ ≤ supportPrimeError B a) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) + (ε+δ)*f a := by
  have hG : ∀ t ∈ Set.Icc a b,
      DifferentiableAt ℝ (fun x => Real.log (Real.log x)+B) t :=
    fun t ht => (support_loglog_hasDeriv (ha.trans_le ht.1)).differentiableAt
  have h := support_abel_upper_decreasing supportPrimeReciprocal (by linarith) hab hf hG hdf
    (support_loglog_deriv_continuous ha) hfa hfb hdec hupper hlower
  rw [← supportPrimeWeighted_eq] at h
  have he : (∫ t in a..b, f t*deriv (fun x => Real.log (Real.log x)+B) t) =
      ∫ t in a..b, f t/(t*Real.log t) := by
    apply integral_congr
    intro t ht
    have ht' : t ∈ Set.Icc a b := by simpa only [Set.uIcc_of_le hab] using ht
    dsimp only
    rw [(support_loglog_hasDeriv (B := B) (ha.trans_le ht'.1)).deriv]
    ring
  rwa [he] at h

end
end JacobsthalFormal

end MertensSource4

/- JacobsthalFormal.MertensInfiniteCorrectionV224 -/
section MertensSource5

/-!
The infinite Euler-product correction used in the unbounded Mertens argument.
No prime-harmonic error estimate, prime-distribution theorem, or finite cutoff
certificate is assumed. The constant defined below is specified by its convergent
series; no asymptotic characterization of the prime harmonic sum is asserted.
-/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
open Filter Set
noncomputable section

-- This elementary calculus proof is kept local to avoid importing the older
-- finite-certificate dependency chain through SieveLogRemainderV28.
private theorem log_factor_quadratic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    -Real.log (1-x)-x ≤ x^2/(2*(1-x)) := by
  let f : ℝ → ℝ := fun t => t+t^2/(2*(1-t))+Real.log (1-t)
  have hc : ContinuousOn f (Icc 0 x) := by
    apply ContinuousOn.add
    · exact continuousOn_id.add ((continuousOn_id.pow 2).div
        (continuousOn_const.mul (continuousOn_const.sub continuousOn_id))
        (fun t ht => by have htx := ht.2; change t ≤ x at htx; change 2 * (1 - t) ≠ 0; nlinarith))
    · exact (continuousOn_const.sub continuousOn_id).log (fun t ht => by change 1 - t ≠ 0; have htx := ht.2; linarith)
  have hm : MonotoneOn f (Icc 0 x) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 x) hc
      (f' := fun t => t^2/(2*(1-t)^2))
    · intro t ht
      have ht' : t ∈ Icc 0 x := interior_subset ht
      have hn : 1-t ≠ 0 := by linarith [ht'.2]
      have hd := ((hasDerivAt_id t).add (((hasDerivAt_id t).pow 2).div
        (((hasDerivAt_id t).const_sub 1).const_mul 2) (mul_ne_zero (by norm_num) hn))).add
        (((hasDerivAt_id t).const_sub 1).log hn)
      convert hd.hasDerivWithinAt using 1
      · funext z
        rfl
      · simp only [id_eq, Pi.pow_apply]
        field_simp [hn] <;> ring
    · intro t _
      exact div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (sq_nonneg _))
  have h := hm (show (0:ℝ) ∈ Icc 0 x from ⟨le_rfl,hx0⟩)
    (show x ∈ Icc 0 x from ⟨hx0,le_rfl⟩) hx0
  dsimp [f] at h
  norm_num at h
  linarith


/-- The difference between a logarithmic Euler factor and its linear term,
extended by zero at nonprimes. -/
def mertensPrimeCorrection (p : ℕ) : ℝ :=
  if p.Prime then -Real.log (1 - 1 / (p : ℝ)) - 1 / (p : ℝ) else 0

theorem mertensPrimeCorrection_nonneg (p : ℕ) : 0 ≤ mertensPrimeCorrection p := by
  unfold mertensPrimeCorrection
  split_ifs with hp
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    have hx : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
    have h := Real.log_le_sub_one_of_pos (show 0 < 1 - 1 / (p : ℝ) by linarith)
    linarith
  · exact le_rfl

/-- A summable majorant, valid at every integer at least two. -/
theorem mertensPrimeCorrection_le_telescoping {p : ℕ} (hp : 2 ≤ p) :
    mertensPrimeCorrection p ≤ 1 / (2 * ((p : ℝ) - 1)) - 1 / (2 * (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have hx : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have he : (1 / (p : ℝ))^2 / (2 * (1 - 1 / (p : ℝ))) =
      1 / (2 * ((p : ℝ) - 1)) - 1 / (2 * (p : ℝ)) := by
    field_simp
    ring
  unfold mertensPrimeCorrection
  split_ifs
  · rw [← he]
    exact log_factor_quadratic (by positivity) hx
  · rw [← he]
    exact div_nonneg (sq_nonneg _) (by linarith)

/-- Every finite tail has an endpoint-sensitive telescoping bound. -/
theorem mertensPrimeCorrection_sum_tail {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    (∑ j ∈ Finset.range k, mertensPrimeCorrection (j + N)) ≤
      1 / (2 * ((N : ℝ) - 1)) - 1 / (2 * ((k + N : ℕ) - 1 : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hb := mertensPrimeCorrection_le_telescoping (show 2 ≤ k + N by omega)
    have he : (((k + 1 + N : ℕ) : ℝ) - 1) = (k + N : ℕ) := by push_cast; ring
    rw [he]
    linarith

/-- The correction series converges by a uniform bound on its nonnegative
partial sums; no analytic information about prime density is needed. -/
theorem mertensPrimeCorrection_summable : Summable mertensPrimeCorrection := by
  have ht : Summable (fun j : ℕ => mertensPrimeCorrection (j + 2)) := by
    apply summable_of_sum_range_le (fun j => mertensPrimeCorrection_nonneg (j + 2))
      (c := (1 / 2 : ℝ))
    intro k
    have h := mertensPrimeCorrection_sum_tail (by omega : 2 ≤ 2) k
    have hk : (1 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + 2 by omega)
    have hn : 0 ≤ 1 / (2 * ((k + 2 : ℕ) - 1 : ℝ)) :=
      div_nonneg (by norm_num) (by linarith)
    have hb := h.trans (sub_le_self _ hn)
    norm_num at hb
    exact hb
  exact (summable_nat_add_iff 2).mp ht

/-- Explicit infinite tail bound, uniform in every integer cutoff. -/
theorem mertensPrimeCorrection_tsum_tail {N : ℕ} (hN : 2 ≤ N) :
    0 ≤ (∑' j : ℕ, mertensPrimeCorrection (j + N)) ∧
    (∑' j : ℕ, mertensPrimeCorrection (j + N)) ≤ 1 / (2 * ((N : ℝ) - 1)) := by
  refine ⟨tsum_nonneg (fun j => mertensPrimeCorrection_nonneg (j + N)), ?_⟩
  apply Real.tsum_le_of_sum_range_le (fun j => mertensPrimeCorrection_nonneg (j + N))
  intro k
  have h := mertensPrimeCorrection_sum_tail hN k
  have hpos : 0 ≤ 1 / (2 * ((k + N : ℕ) - 1 : ℝ)) := by
    have hn : (1 : ℝ) ≤ ((k + N : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ k + N by omega)
    exact div_nonneg (by norm_num) (by linarith)
  linarith

/-- The prime Mertens constant specified by the convergent correction series.
Identifying it with a prime-harmonic limit is a separate analytic theorem. -/
def mertensPrimeConstant : ℝ :=
  Real.eulerMascheroniConstant - ∑' p : ℕ, mertensPrimeCorrection p

/-- Actual Euler product over all primes less than the integer endpoint. -/
def mertensPrimeEulerPrefix (N : ℕ) : ℝ :=
  ∏ p ∈ Finset.range N, if p.Prime then (1 - 1 / (p : ℝ))⁻¹ else 1

def mertensPrimeHarmonicPrefix (N : ℕ) : ℝ :=
  ∑ p ∈ Finset.range N, supportPrimeReciprocal p

def mertensPrimeCorrectionTail (N : ℕ) : ℝ :=
  ∑' j : ℕ, mertensPrimeCorrection (j + N)

private theorem euler_factor_pos (p : ℕ) :
    0 < (if p.Prime then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
  split_ifs with hp
  · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
    apply inv_pos.mpr
    have h := (div_lt_one (show 0 < (p : ℝ) by linarith)).mpr hp1
    linarith
  · norm_num

theorem mertensPrimeEulerPrefix_pos (N : ℕ) : 0 < mertensPrimeEulerPrefix N := by
  exact Finset.prod_pos (fun p _ => euler_factor_pos p)

/-- Exact finite product identity before taking the infinite correction. -/
theorem mertensPrimeEulerPrefix_log (N : ℕ) :
    Real.log (mertensPrimeEulerPrefix N) = mertensPrimeHarmonicPrefix N +
      ∑ p ∈ Finset.range N, mertensPrimeCorrection p := by
  unfold mertensPrimeEulerPrefix mertensPrimeHarmonicPrefix
  rw [Real.log_prod (fun p _ => (euler_factor_pos p).ne'), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold supportPrimeReciprocal mertensPrimeCorrection
  split_ifs <;> simp [Real.log_inv]

/-- The convergent series gives an exact identity, not an assumed asymptotic
formula or a numerical approximation to the Mertens constant. -/
theorem mertensPrimeEulerPrefix_log_exact (N : ℕ) :
    Real.log (mertensPrimeEulerPrefix N) = mertensPrimeHarmonicPrefix N +
      Real.eulerMascheroniConstant - mertensPrimeConstant - mertensPrimeCorrectionTail N := by
  have h := mertensPrimeCorrection_summable.sum_add_tsum_nat_add N
  rw [mertensPrimeEulerPrefix_log]
  dsimp [mertensPrimeConstant, mertensPrimeCorrectionTail]
  linarith

/-- Strict real cutoff, including at prime endpoints. -/
def mertensPrimeEulerBelow (u : ℝ) : ℝ := mertensPrimeEulerPrefix ⌈u⌉₊
def mertensPrimeHarmonicBelow (u : ℝ) : ℝ := mertensPrimeHarmonicPrefix ⌈u⌉₊
def mertensPrimeErrorBelow (u : ℝ) : ℝ :=
  mertensPrimeHarmonicBelow u - (Real.log (Real.log u) + mertensPrimeConstant)

/-- Endpoint semantics: this product includes precisely the primes p < u. -/
theorem mertensPrimeEulerBelow_eq (u : ℝ) :
    mertensPrimeEulerBelow u =
      ∏ p ∈ (Finset.range (Nat.ceil u + 1)).filter (fun p : ℕ => p.Prime ∧ (p : ℝ) < u),
        (1 - 1 / (p : ℝ))⁻¹ := by
  unfold mertensPrimeEulerBelow mertensPrimeEulerPrefix
  rw [Finset.prod_filter, Finset.prod_range_succ]
  have hceil : ¬ ((⌈u⌉₊ : ℕ) : ℝ) < u := not_lt.mpr (Nat.le_ceil u)
  simp only [hceil, and_false, ite_false, mul_one]
  apply Finset.prod_congr rfl
  intro p hp
  have hp' : (p : ℝ) < u := Nat.lt_ceil.mp (Finset.mem_range.mp hp)
  simp only [hp', and_true]

/-- An explicit real tail estimate. It is stronger than the manuscript's
1 / (2 * (u - 2)) estimate and holds uniformly for u ≥ 2. -/
theorem mertensPrimeCorrectionTail_real {u : ℝ} (hu : 2 ≤ u) :
    0 ≤ mertensPrimeCorrectionTail ⌈u⌉₊ ∧
    mertensPrimeCorrectionTail ⌈u⌉₊ ≤ 1 / (2 * (u - 1)) := by
  have hc : u ≤ (⌈u⌉₊ : ℝ) := Nat.le_ceil u
  have hN : 2 ≤ ⌈u⌉₊ := by exact_mod_cast (hu.trans hc)
  have h := mertensPrimeCorrection_tsum_tail hN
  refine ⟨h.1, h.2.trans ?_⟩
  exact one_div_le_one_div_of_le (by linarith) (by linarith)

/-- The exact connection between the two analytic error terms at a strict
cutoff. The correction is nonnegative and has an unconditional tail bound. -/
theorem mertensPrime_error_identity (u : ℝ) :
    Real.log (mertensPrimeEulerBelow u) - (Real.log (Real.log u) +
      Real.eulerMascheroniConstant) = mertensPrimeErrorBelow u -
        mertensPrimeCorrectionTail ⌈u⌉₊ := by
  unfold mertensPrimeEulerBelow mertensPrimeErrorBelow mertensPrimeHarmonicBelow
  rw [mertensPrimeEulerPrefix_log_exact]
  ring

/-- Transfers a reciprocal-prime lower estimate to the Euler product, with
its precise, now-proved correction cost. The harmonic estimate remains explicit. -/
theorem mertensPrime_log_lower_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : -ε ≤ mertensPrimeErrorBelow u) :
    Real.log (Real.log u) + Real.eulerMascheroniConstant - ε - 1 / (2 * (u - 1)) ≤
      Real.log (mertensPrimeEulerBelow u) := by
  have h := mertensPrime_error_identity u
  have ht := (mertensPrimeCorrectionTail_real hu).2
  linarith

/-- The upper transfer does not pay a correction cost. -/
theorem mertensPrime_log_upper_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : mertensPrimeErrorBelow u ≤ ε) :
    Real.log (mertensPrimeEulerBelow u) ≤
      Real.log (Real.log u) + Real.eulerMascheroniConstant + ε := by
  have h := mertensPrime_error_identity u
  have ht := (mertensPrimeCorrectionTail_real hu).1
  linarith

/-- In particular, the strict inequality used by the manuscript holds at
every real cutoff greater than two, without an asymptotic prime hypothesis. -/
theorem mertensPrimeCorrectionTail_manuscript {u : ℝ} (hu : 2 < u) :
    mertensPrimeCorrectionTail ⌈u⌉₊ < 1 / (2 * (u - 2)) := by
  exact (mertensPrimeCorrectionTail_real hu.le).2.trans_lt
    (one_div_lt_one_div_of_lt (by linarith) (by linarith))

/-- Compatibility with the existing inclusive prime harmonic sum. -/
theorem mertensPrimeHarmonicPrefix_floor (u : ℝ) :
    mertensPrimeHarmonicPrefix (⌊u⌋₊ + 1) = supportPrimeHarmonic u := by
  unfold mertensPrimeHarmonicPrefix supportPrimeHarmonic supportCumulative
  congr 1
  ext p
  simp only [Finset.mem_range, Finset.mem_Icc]
  omega

/-- Compatibility with the existing prime-harmonic error interface. The
product here is inclusive, matching supportPrimeError exactly. -/
theorem mertensPrime_error_identity_inclusive (u : ℝ) :
    Real.log (mertensPrimeEulerPrefix (⌊u⌋₊ + 1)) -
      (Real.log (Real.log u) + Real.eulerMascheroniConstant) =
      supportPrimeError mertensPrimeConstant u - mertensPrimeCorrectionTail (⌊u⌋₊ + 1) := by
  rw [mertensPrimeEulerPrefix_log_exact, mertensPrimeHarmonicPrefix_floor]
  unfold supportPrimeError
  ring

/-- Multiplicative form needed by the unbounded Mertens ladder. -/
theorem mertensPrime_euler_lower_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : -ε ≤ mertensPrimeErrorBelow u) :
    Real.exp Real.eulerMascheroniConstant * Real.log u *
      Real.exp (-(ε + 1 / (2 * (u - 1)))) ≤ mertensPrimeEulerBelow u := by
  have h := Real.exp_le_exp.mpr (mertensPrime_log_lower_of_harmonic hu hH)
  have hu1 : 1 < u := by linarith
  have he : Real.log (Real.log u) + Real.eulerMascheroniConstant - ε -
      1 / (2 * (u - 1)) = Real.eulerMascheroniConstant + Real.log (Real.log u) +
      (-(ε + 1 / (2 * (u - 1)))) := by ring
  rw [he, Real.exp_add, Real.exp_add, Real.exp_log (Real.log_pos hu1),
    Real.exp_log (show 0 < mertensPrimeEulerBelow u from mertensPrimeEulerPrefix_pos _)] at h
  exact h

theorem mertensPrime_euler_upper_of_harmonic {u ε : ℝ} (hu : 2 ≤ u)
    (hH : mertensPrimeErrorBelow u ≤ ε) :
    mertensPrimeEulerBelow u ≤
      Real.exp Real.eulerMascheroniConstant * Real.log u * Real.exp ε := by
  have h := Real.exp_le_exp.mpr (mertensPrime_log_upper_of_harmonic hu hH)
  have hu1 : 1 < u := by linarith
  rw [Real.exp_log (show 0 < mertensPrimeEulerBelow u from mertensPrimeEulerPrefix_pos _), Real.exp_add, Real.exp_add,
    Real.exp_log (Real.log_pos hu1)] at h
  simpa only [mul_comm (Real.log u)] using h

end
end JacobsthalFormal

end MertensSource5

/- JacobsthalFormal.MertensDirichletCorrectionV224 -/
section MertensSource6

/-! The prime correction series with a real Dirichlet parameter. The same
summable correction at s=1 dominates the entire family s>=1. This justifies
the passage to the boundary without identifying the harmonic limit yet. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

/-- The logarithmic correction is increasing on the nonnegative unit interval. -/
theorem mertens_log_correction_mono {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    -Real.log (1-x)-x ≤ -Real.log (1-y)-y := by
  let f : ℝ → ℝ := fun t => -Real.log (1-t)-t
  have hc : ContinuousOn f (Icc 0 y) := by
    exact ((continuousOn_const.sub continuousOn_id).log
      (fun t ht => by change 1 - t ≠ 0; linarith [ht.2])).neg.sub continuousOn_id
  have hm : MonotoneOn f (Icc 0 y) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 y) hc
      (f' := fun t => t/(1-t))
    · intro t ht
      have ht' : t ∈ Icc 0 y := interior_subset ht
      have hn : 1-t ≠ 0 := by linarith [ht'.2]
      have hd := (((hasDerivAt_id t).const_sub 1).log hn).neg.sub (hasDerivAt_id t)
      convert hd.hasDerivWithinAt using 1
      · funext z; rfl
      · simp only [id_eq]; field_simp [hn] <;> ring
    · intro t ht
      have ht' : t ∈ Icc 0 y := interior_subset ht
      exact div_nonneg ht'.1 (by linarith [ht'.2])
  exact hm ⟨hx,hxy⟩ ⟨hx.trans hxy,le_rfl⟩ hxy

/-- Prime reciprocal powers, extended by zero at nonprimes. -/
def mertensPrimeDirichletTerm (s : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then (p : ℝ)^(-s) else 0

/-- The nonlinear part of a prime Euler factor at exponent s. -/
def mertensDirichletCorrection (s : ℝ) (p : ℕ) : ℝ :=
  if p.Prime then -Real.log (1-(p : ℝ)^(-s))-(p : ℝ)^(-s) else 0

theorem mertens_prime_rpow_bounds {s : ℝ} (hs : 1 ≤ s) {p : ℕ} (hp : p.Prime) :
    0 ≤ (p : ℝ)^(-s) ∧ (p : ℝ)^(-s) ≤ 1/(p : ℝ) ∧ 1/(p : ℝ) < 1 := by
  have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  refine ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, ?_, ?_⟩
  · simpa only [Real.rpow_neg_one, one_div] using
      (Real.rpow_le_rpow_of_exponent_le hp1.le (show -s ≤ (-1:ℝ) by linarith))
  · exact (div_lt_one (by linarith)).mpr hp1

theorem mertensDirichletCorrection_one (p : ℕ) :
    mertensDirichletCorrection 1 p = mertensPrimeCorrection p := by
  simp [mertensDirichletCorrection, mertensPrimeCorrection, Real.rpow_neg_one, one_div]

/-- A single fixed summable sequence dominates all s>=1. -/
theorem mertensDirichletCorrection_bounds {s : ℝ} (hs : 1 ≤ s) (p : ℕ) :
    0 ≤ mertensDirichletCorrection s p ∧
      mertensDirichletCorrection s p ≤ mertensPrimeCorrection p := by
  unfold mertensDirichletCorrection mertensPrimeCorrection
  split_ifs with hp
  · have h := mertens_prime_rpow_bounds hs hp
    constructor
    · have hl := Real.log_le_sub_one_of_pos (show 0 < 1-(p:ℝ)^(-s) by linarith)
      linarith
    · exact mertens_log_correction_mono h.1 h.2.1 h.2.2
  · exact ⟨le_rfl,le_rfl⟩

theorem mertensDirichletCorrection_summable {s : ℝ} (hs : 1 ≤ s) :
    Summable (mertensDirichletCorrection s) :=
  Summable.of_nonneg_of_le (fun p => (mertensDirichletCorrection_bounds hs p).1)
    (fun p => (mertensDirichletCorrection_bounds hs p).2) mertensPrimeCorrection_summable

theorem mertensDirichletCorrection_continuousOn (p : ℕ) :
    ContinuousOn (fun s => mertensDirichletCorrection s p) (Ici 1) := by
  by_cases hp : p.Prime
  · have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hc : Continuous (fun s : ℝ => (p:ℝ)^(-s)) :=
      continuous_const.rpow continuous_id.neg (fun _ => Or.inl hp0.ne')
    have he := (((continuousOn_const.sub (hc.continuousOn (s := Ici (1 : ℝ)))).log
        (fun s hs => ne_of_gt (show 0 < 1-(p:ℝ)^(-s) by
          have h := mertens_prime_rpow_bounds hs hp; linarith))).neg.sub hc.continuousOn)
    apply he.congr
    intro s _
    simp only [mertensDirichletCorrection, if_pos hp, Pi.sub_apply, Pi.neg_apply]
  · simpa only [mertensDirichletCorrection, if_neg hp] using
      (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Ici 1))

/-- Uniform domination proves continuity even at the boundary exponent 1. -/
theorem mertensDirichletCorrection_tsum_continuousOn :
    ContinuousOn (fun s : ℝ => ∑' p, mertensDirichletCorrection s p) (Ici 1) := by
  apply continuousOn_tsum mertensDirichletCorrection_continuousOn mertensPrimeCorrection_summable
  intro p s hs
  rw [Real.norm_eq_abs, abs_of_nonneg (mertensDirichletCorrection_bounds hs p).1]
  exact (mertensDirichletCorrection_bounds hs p).2

/-- The right-hand boundary value is the original convergent correction series. -/
theorem mertensDirichletCorrection_tsum_tendsto_one :
    Tendsto (fun s : ℝ => ∑' p, mertensDirichletCorrection s p) (𝓝[>] 1)
      (𝓝 (Real.eulerMascheroniConstant-mertensPrimeConstant)) := by
  have h := (mertensDirichletCorrection_tsum_continuousOn.continuousWithinAt
    (show (1:ℝ) ∈ Ici 1 by simp)).mono Ioi_subset_Ici_self
  simpa only [ContinuousWithinAt, mertensDirichletCorrection_one, mertensPrimeConstant,
    sub_sub_cancel] using h

theorem mertensPrimeDirichletTerm_summable {s : ℝ} (hs : 1 < s) :
    Summable (mertensPrimeDirichletTerm s) := by
  apply Summable.of_nonneg_of_le (fun p => ?_) (fun p => ?_)
    (Real.summable_nat_rpow.mpr (show -s < -1 by linarith))
  · unfold mertensPrimeDirichletTerm
    split_ifs <;> positivity
  · unfold mertensPrimeDirichletTerm
    split_ifs
    · exact le_rfl
    · positivity

end
end JacobsthalFormal

end MertensSource6

/- JacobsthalFormal.MertensDirichletEulerV224 -/
section MertensSource7

/-! An exact logarithmic Euler-product identity for real s>1. The prime sum
and the correction series are proved summable before their limits are used. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

/-- The real zeta series; only its convergent domain s>1 is used below. -/
def mertensDirichletZeta (s : ℝ) : ℝ := ∑' n : ℕ, (n : ℝ)^(-s)

/-- The absolutely convergent prime Dirichlet sum for s>1. -/
def mertensPrimeDirichletSum (s : ℝ) : ℝ := ∑' p, mertensPrimeDirichletTerm s p

def mertensDirichletEulerPrefix (s : ℝ) (N : ℕ) : ℝ :=
  ∏ p ∈ Finset.range N, if p.Prime then (1-(p:ℝ)^(-s))⁻¹ else 1

theorem mertensDirichletZeta_pos {s : ℝ} (hs : 1 < s) : 0 < mertensDirichletZeta s := by
  apply (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).tsum_pos
    (fun n => Real.rpow_nonneg (Nat.cast_nonneg _) _) (i := 1)
  simp

/-- Removing the zero term gives the conventional positive-integer zeta series. -/
theorem mertensDirichletZeta_shift {s : ℝ} (hs : 1 < s) :
    mertensDirichletZeta s = ∑' n : ℕ, 1/(n+1:ℝ)^s := by
  unfold mertensDirichletZeta
  have hsum := (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).sum_add_tsum_nat_add 1
  rw [Finset.sum_range_one] at hsum
  rw [← hsum]
  simp only [Nat.cast_zero, Real.zero_rpow (show -s ≠ 0 by linarith), zero_add]
  apply tsum_congr
  intro n
  rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg (by positivity), one_div]

private theorem factor_pos {s : ℝ} (hs : 1 ≤ s) (p : ℕ) :
    0 < (if p.Prime then (1-(p:ℝ)^(-s))⁻¹ else 1) := by
  split_ifs with hp
  · have h := mertens_prime_rpow_bounds hs hp
    exact inv_pos.mpr (by linarith)
  · norm_num

theorem mertensDirichletEulerPrefix_pos {s : ℝ} (hs : 1 ≤ s) (N : ℕ) :
    0 < mertensDirichletEulerPrefix s N :=
  Finset.prod_pos (fun p _ => factor_pos hs p)

theorem mertensDirichletEulerPrefix_log {s : ℝ} (hs : 1 ≤ s) (N : ℕ) :
    Real.log (mertensDirichletEulerPrefix s N) =
      (∑ p ∈ Finset.range N, mertensPrimeDirichletTerm s p) +
      ∑ p ∈ Finset.range N, mertensDirichletCorrection s p := by
  unfold mertensDirichletEulerPrefix
  rw [Real.log_prod (fun p _ => (factor_pos hs p).ne'), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  unfold mertensPrimeDirichletTerm mertensDirichletCorrection
  split_ifs <;> simp [Real.log_inv]

/-- The finite prime products converge to the actual real zeta series. -/
theorem mertensDirichletEulerPrefix_tendsto {s : ℝ} (hs : 1 < s) :
    Tendsto (mertensDirichletEulerPrefix s) atTop (𝓝 (mertensDirichletZeta s)) := by
  let f : ℕ →*₀ ℝ := {
    toFun := fun n => (n:ℝ)^(-s)
    map_zero' := by simpa using Real.zero_rpow (show -s ≠ 0 by linarith)
    map_one' := by simp
    map_mul' := fun m n => by
      simp only [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)] }
  have hsum : Summable (fun n => ‖f n‖) :=
    (Real.summable_nat_rpow.mpr (show -s < -1 by linarith)).norm
  have h := EulerProduct.eulerProduct_completely_multiplicative hsum
  apply h.congr'
  filter_upwards with N
  simp only [mertensDirichletEulerPrefix, Nat.primesBelow, Finset.prod_filter]
  rfl

/-- Exact identity for the convergent prime sum and nonlinear correction. -/
theorem mertensDirichletZeta_log {s : ℝ} (hs : 1 < s) :
    Real.log (mertensDirichletZeta s) = mertensPrimeDirichletSum s +
      ∑' p, mertensDirichletCorrection s p := by
  have hlog := (Real.continuousAt_log (mertensDirichletZeta_pos hs).ne').tendsto.comp
    (mertensDirichletEulerPrefix_tendsto hs)
  have hsum := (mertensPrimeDirichletTerm_summable hs).hasSum.tendsto_sum_nat.add
    (mertensDirichletCorrection_summable hs.le).hasSum.tendsto_sum_nat
  apply tendsto_nhds_unique hlog
  exact hsum.congr' (Eventually.of_forall (fun N =>
    (mertensDirichletEulerPrefix_log hs.le N).symm))

end
end JacobsthalFormal

end MertensSource7

/- JacobsthalFormal.PrimeChebyshevV28 -/
section MertensSource8

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Chebyshev's theta function at a natural endpoint. -/
def primeThetaNat (n : ℕ) : ℝ :=
  ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)

theorem primeThetaNat_eq_log_primorial (n : ℕ) :
    primeThetaNat n=Real.log (_root_.primorial n:ℝ) := by
  unfold primeThetaNat _root_.primorial
  rw [Nat.cast_prod,Real.log_prod]
  intro p hp
  exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero

/-- An unconditional linear Chebyshev estimate, derived from the proved
_root_.primorial inequality and valid at every natural endpoint. -/
theorem primeThetaNat_le (n : ℕ) : primeThetaNat n ≤ (n:ℝ)*Real.log 4 := by
  rw [primeThetaNat_eq_log_primorial]
  have hp : (0:ℝ) < _root_.primorial n := by exact_mod_cast _root_.primorial_pos n
  have hb : (_root_.primorial n:ℝ) ≤ (4:ℝ)^n := by exact_mod_cast _root_.primorial_le_four_pow n
  exact (Real.log_le_log hp hb).trans_eq (Real.log_pow 4 n)
end
end JacobsthalFormal

end MertensSource8

/- JacobsthalFormal.PrimeWeightedSumV28 -/
section MertensSource9

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- The first term of Legendre's factorial valuation formula. -/
theorem prime_div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (n : ℕ) :
    n/p ≤ (Nat.factorial n).factorization p := by
  apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp
  apply (hp.pow_dvd_factorial_iff (b := Nat.log p n+2) (by omega)).mpr
  have h := Finset.single_le_sum (fun i (_ : i ∈ Finset.Ico 1 (Nat.log p n+2)) =>
    Nat.zero_le (n/p^i)) (show 1 ∈ Finset.Ico 1 (Nat.log p n+2) by simp)
  simpa using h

/-- Prime logarithms weighted by the first factorial multiplicity fit below
log(n!), with no unproved estimate of the von Mangoldt function. -/
theorem prime_floor_log_sum_le_factorial (n : ℕ) :
    (∑ p∈(Finset.range (n+1)).filter Nat.Prime,((n/p:ℕ):ℝ)*Real.log (p:ℝ)) ≤
      Real.log (Nat.factorial n:ℝ) := by
  have he : (Nat.factorial n).factorization.support =
      (Finset.range (n+1)).filter Nat.Prime := by
    ext p
    simp only [Nat.support_factorization,Nat.mem_primeFactors,Finset.mem_filter,
      Finset.mem_range]
    constructor
    · rintro ⟨hp,hpd,_⟩
      exact ⟨by have := hp.dvd_factorial.mp hpd; omega,hp⟩
    · rintro ⟨hpn,hp⟩
      exact ⟨hp,hp.dvd_factorial.mpr (by omega),Nat.factorial_ne_zero n⟩
  rw [Real.log_nat_eq_sum_factorization,Finsupp.sum,he]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  apply mul_le_mul_of_nonneg_right
  · exact_mod_cast prime_div_le_factorization_factorial hprime n
  · exact Real.log_nonneg (by exact_mod_cast hprime.one_lt.le)

/-- An elementary global weighted-prime estimate. Its constant is explicit,
and the assertion is valid at every positive natural endpoint. -/
theorem prime_weighted_sum_le_log_add (n : ℕ) (hn : 0 < n) :
    (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ)+Real.log 4 := by
  have hpoint : ∀ p∈(Finset.range (n+1)).filter Nat.Prime,
      (n:ℝ)*(Real.log (p:ℝ)/(p:ℝ)) ≤ ((n/p:ℕ):ℝ)*Real.log (p:ℝ)+Real.log (p:ℝ) := by
    intro p hp
    have hprime := (Finset.mem_filter.mp hp).2
    have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
    have hdiv : (n:ℝ)/(p:ℝ) ≤ ((n/p:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ hp0).mpr
      have h := Nat.div_add_mod n p
      have hr := Nat.mod_lt n hprime.pos
      have hh : n ≤ (n/p+1)*p := by nlinarith
      exact_mod_cast hh
    have hm := mul_le_mul_of_nonneg_right hdiv
      (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hprime.one_lt.le))
    convert hm using 1 <;> ring
  have hsum := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hsum
  have hf := prime_floor_log_sum_le_factorial n
  have ht := primeThetaNat_le n
  change (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)) ≤ (n:ℝ)*Real.log 4 at ht
  have hfact : Real.log (Nat.factorial n:ℝ) ≤ (n:ℝ)*Real.log (n:ℝ) := by
    have hp : (0:ℝ) < Nat.factorial n := by exact_mod_cast Nat.factorial_pos n
    have hpow : (Nat.factorial n:ℝ) ≤ (n:ℝ)^n := by exact_mod_cast Nat.factorial_le_pow n
    exact (Real.log_le_log hp hpow).trans_eq (Real.log_pow (n:ℝ) n)
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  apply (mul_le_mul_iff_right₀ hn0).mp
  nlinarith
end
end JacobsthalFormal

end MertensSource9

/- JacobsthalFormal.PrimeFactorialLowerV28 -/
section MertensSource10

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- The elementary lower Stirling inequality with its endpoint +1 retained. -/
theorem log_factorial_lower (n : ℕ) (hn : 1 ≤ n) :
    (n:ℝ)*Real.log (n:ℝ)-(n:ℝ)+1 ≤ Real.log (Nat.factorial n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs : (0:ℝ) < n+1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hs hn0)
    rw [Real.log_div hs.ne' hn0.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hn0.le
    have he : (n:ℝ)*(((n:ℝ)+1)/(n:ℝ)-1)=1 := by field_simp <;> ring
    rw [he] at hm
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero n),Nat.cast_add,Nat.cast_one]
    nlinarith

/-- The full geometric tail in Legendre's formula bounds every factorial
prime exponent, uniformly in the endpoint. -/
theorem prime_factorization_factorial_le_div_pred {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.factorial n).factorization p ≤ n/(p-1) := by
  have hd := (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mpr
    (le_refl ((Nat.factorial n).factorization p))
  have hs := (hp.pow_dvd_factorial_iff (b:=Nat.log p n+1) (by omega)).mp hd
  exact hs.trans (Nat.geom_sum_Ico_le hp.two_le n (Nat.log p n+1))

theorem factorial_prime_support (n : ℕ) : (Nat.factorial n).factorization.support =
    (Finset.range (n+1)).filter Nat.Prime := by
  ext p
  simp only [Nat.support_factorization,Nat.mem_primeFactors,Finset.mem_filter,Finset.mem_range]
  constructor
  · rintro ⟨hp,hpd,_⟩
    exact ⟨by have := hp.dvd_factorial.mp hpd; omega,hp⟩
  · rintro ⟨hpn,hp⟩
    exact ⟨hp,hp.dvd_factorial.mpr (by omega),Nat.factorial_ne_zero n⟩

/-- All prime powers in the factorial are accounted for by 1/(p-1). -/
theorem log_factorial_le_prime_geometric_sum (n : ℕ) :
    Real.log (Nat.factorial n:ℝ) ≤
      (n:ℝ)*(∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/((p:ℝ)-1)) := by
  rw [Real.log_nat_eq_sum_factorization,Finsupp.sum,factorial_prime_support,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  have hp1 : 1 ≤ p := hprime.one_lt.le
  have hp0 : (0:ℝ) < (p:ℝ)-1 := by
    have h : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
    linarith
  have hv : ((Nat.factorial n).factorization p:ℝ) ≤ (n:ℝ)/((p:ℝ)-1) := by
    have hnat := prime_factorization_factorial_le_div_pred hprime n
    have hd : (n/(p-1))*(p-1) ≤ n := Nat.div_mul_le_self n (p-1)
    apply (le_div_iff₀ hp0).mpr
    have hh : (Nat.factorial n).factorization p*(p-1) ≤ n :=
      (Nat.mul_le_mul_right (p-1) hnat).trans hd
    exact_mod_cast hh
  have hm := mul_le_mul_of_nonneg_right hv
    (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp1))
  convert hm using 1 <;> ring
end
end JacobsthalFormal

end MertensSource10

/- JacobsthalFormal.PrimePowerCorrectionV28 -/
section MertensSource11

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Exact contribution of higher prime powers after separating 1/p. -/
def primePowerCorrection (n : ℕ) : ℝ :=
  ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/((p:ℝ)*((p:ℝ)-1))

/-- A telescoping potential for the correction over all integers above m. -/
def primePowerTailPotential (m : ℕ) : ℝ := (Real.log ((m:ℝ)+1)+1)/(m:ℝ)

theorem primePowerTailPotential_nonneg {m : ℕ} (hm : 1 ≤ m) :
    0 ≤ primePowerTailPotential m := by
  unfold primePowerTailPotential
  apply div_nonneg
  · have h : 0 ≤ Real.log ((m:ℝ)+1) := Real.log_nonneg (by have := Nat.cast_nonneg (α:=ℝ) m; linarith)
    linarith
  · positivity

theorem primePowerCorrection_nonneg (n : ℕ) : 0 ≤ primePowerCorrection n := by
  apply Finset.sum_nonneg
  intro p hp
  have hprime := (Finset.mem_filter.mp hp).2
  apply div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
  have h : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
  exact mul_nonneg (by positivity) (sub_nonneg.mpr h.le)

theorem primePowerCorrection_mono : Monotone primePowerCorrection := by
  intro n m hnm
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · exact Finset.filter_subset_filter _ (Finset.range_mono (by omega))
  · intro p hp _
    have hprime := (Finset.mem_filter.mp hp).2
    apply div_nonneg (Real.log_nonneg (by exact_mod_cast hprime.one_lt.le))
    have h : (1:ℝ) < p := by exact_mod_cast hprime.one_lt
    exact mul_nonneg (by positivity) (sub_nonneg.mpr h.le)

/-- A one-step logarithm inequality pays for every integer's correction,
so discarding composite integers improves the estimate. -/
theorem primePowerCorrection_cell {a : ℝ} (ha : 1 ≤ a) :
    Real.log (a+1)/((a+1)*a) ≤ (Real.log (a+1)+1)/a-(Real.log (a+2)+1)/(a+1) := by
  have ha0 : 0 < a := by linarith
  have hap : 0 < a+1 := by linarith
  have haq : 0 < a+2 := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos haq hap)
  rw [Real.log_div haq.ne' hap.ne'] at h
  have he : (a+2)/(a+1)-1=1/(a+1) := by field_simp; ring
  rw [he] at h
  have hi : 1/(a+1) ≤ 1/a := div_le_div_of_nonneg_left (by norm_num) ha0 (by linarith)
  have hl : Real.log (a+2)-Real.log (a+1) ≤ 1/a := h.trans hi
  have hm := mul_le_mul_of_nonneg_right hl (inv_pos.mpr hap).le
  have he2 : (Real.log (a+1)+1)/a-(Real.log (a+2)+1)/(a+1)-
      Real.log (a+1)/((a+1)*a) =
      (1/a-(Real.log (a+2)-Real.log (a+1)))/(a+1) := by field_simp; ring
  have hnon := div_nonneg (sub_nonneg.mpr hl) hap.le
  linarith [he2]

theorem primePowerCorrection_tail {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    primePowerCorrection n ≤ primePowerCorrection m+
      primePowerTailPotential m-primePowerTailPotential n := by
  induction n, hmn using Nat.le_induction with
  | base => linarith
  | succ n hmn ih =>
    have hn : 1 ≤ n := hm.trans hmn
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hc := primePowerCorrection_cell hn'
    have he : primePowerCorrection (n+1)=primePowerCorrection n+
      if Nat.Prime (n+1) then Real.log ((n:ℝ)+1)/(((n:ℝ)+1)*(n:ℝ)) else 0 := by
      simp [primePowerCorrection,Finset.sum_filter,Finset.sum_range_succ,Nat.cast_add,Nat.cast_one]
    rw [he]
    have hp : primePowerTailPotential (n+1)=(Real.log ((n:ℝ)+2)+1)/((n:ℝ)+1) := by
      simp [primePowerTailPotential,Nat.cast_add,Nat.cast_one]; congr 2 <;> ring
    rw [hp]
    dsimp [primePowerTailPotential] at ih ⊢
    split_ifs
    · linarith
    · have hlog : 0 ≤ Real.log ((n:ℝ)+1)/(((n:ℝ)+1)*(n:ℝ)) := by
        apply div_nonneg (Real.log_nonneg (by linarith))
        positivity
      linarith

/-- A tunable uniform bound: keep all primes up to m exactly and bound only
the remaining tail. There is no upper endpoint restriction on n. -/
theorem primePowerCorrection_uniform {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    primePowerCorrection n ≤ primePowerCorrection m+primePowerTailPotential m := by
  rcases le_total m n with hmn | hnm
  · exact (primePowerCorrection_tail hm hmn).trans
      (by linarith [primePowerTailPotential_nonneg (hm.trans hmn)])
  · exact (primePowerCorrection_mono hnm).trans
      (le_add_of_nonneg_right (primePowerTailPotential_nonneg hm))
end
end JacobsthalFormal

end MertensSource11

/- JacobsthalFormal.PrimeWeightedLowerCoreV224 -/
section MertensSource12

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Separate the higher-power correction without discarding its sign. -/
theorem prime_geometric_sum_split (n : ℕ) :
    (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/((p:ℝ)-1)) =
      (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ))+
        primePowerCorrection n := by
  rw [primePowerCorrection,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p hp
  have h : (1:ℝ) < p := by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt
  field_simp [show (p:ℝ) ≠ 0 by linarith,show (p:ℝ)-1 ≠ 0 by linarith]
  <;> ring

/-- The matching lower estimate retains the exact factorial endpoint and
all higher-prime-power corrections. -/
theorem prime_weighted_sum_lower (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n:ℝ)-1+1/(n:ℝ)-primePowerCorrection n ≤
      ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ) := by
  have hl := log_factorial_lower n hn
  have hu := log_factorial_le_prime_geometric_sum n
  rw [prime_geometric_sum_split] at hu
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  apply (mul_le_mul_iff_right₀ hn0).mp
  have he : (n:ℝ)*(1/(n:ℝ))=1 := by field_simp
  nlinarith

/-- Uniform lower weighted-prime estimate with a tunable finite correction. -/
theorem prime_weighted_sum_lower_uniform {m : ℕ} (hm : 1 ≤ m) (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n:ℝ)-1+1/(n:ℝ)-
      (primePowerCorrection m+primePowerTailPotential m) ≤
        ∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ) := by
  have h := prime_weighted_sum_lower n hn
  have hQ := primePowerCorrection_uniform hm n
  linarith

end
end JacobsthalFormal

end MertensSource12

/- JacobsthalFormal.PrimeFactorialUpperV216 -/
section MertensSource13

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- The upper elementary Stirling inequality saves one in the weighted
prime discrepancy, up to an explicit decaying endpoint term. -/
theorem log_factorial_upper (n : ℕ) (hn : 1 ≤ n) :
    Real.log (Nat.factorial n:ℝ) ≤ (n:ℝ)*Real.log (n:ℝ)-(n:ℝ)+1+Real.log (n:ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have hs : (0:ℝ) < n+1 := by positivity
    have hl := Real.log_le_sub_one_of_pos (div_pos hn0 hs)
    rw [Real.log_div hn0.ne' hs.ne'] at hl
    have hm := mul_le_mul_of_nonneg_left hl hs.le
    have he : ((n:ℝ)+1)*((n:ℝ)/((n:ℝ)+1)-1) = -1 := by field_simp <;> ring
    rw [he] at hm
    rw [Nat.factorial_succ,Nat.cast_mul,Real.log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero n),Nat.cast_add,Nat.cast_one]
    nlinarith

theorem prime_weighted_sum_upper_refined (n : ℕ) (hn : 1 ≤ n) :
    (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ)+Real.log 4-1+(Real.log (n:ℝ)+1)/(n:ℝ) := by
  have hpoint : ∀ p∈(Finset.range (n+1)).filter Nat.Prime,
      (n:ℝ)*(Real.log (p:ℝ)/(p:ℝ)) ≤ ((n/p:ℕ):ℝ)*Real.log (p:ℝ)+Real.log (p:ℝ) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hdiv : (n:ℝ)/(p:ℝ) ≤ ((n/p:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast hp'.pos : (0:ℝ) < p)).mpr
      have hr := Nat.mod_lt n hp'.pos
      have hd := Nat.div_add_mod n p
      have hh : n ≤ (n/p+1)*p := by nlinarith
      exact_mod_cast hh
    have h := mul_le_mul_of_nonneg_right hdiv
      (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp'.one_lt.le))
    convert h using 1 <;> ring
  have hs := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hs
  have hf := (prime_floor_log_sum_le_factorial n).trans (log_factorial_upper n hn)
  have ht := primeThetaNat_le n
  change (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)) ≤ (n:ℝ)*Real.log 4 at ht
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ)*((Real.log (n:ℝ)+1)/(n:ℝ))=Real.log (n:ℝ)+1 := by field_simp
  apply (mul_le_mul_iff_right₀ hn0).mp
  nlinarith

/-- Elementary monotonicity of the factorial endpoint correction. -/
theorem prime_weighted_endpoint_antitone {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    (Real.log b+1)/b ≤ (Real.log a+1)/a := by
  have ha0 : 0 < a := by linarith
  have hb0 := ha0.trans_le hab
  have hl := Real.log_le_sub_one_of_pos (div_pos hb0 ha0)
  rw [Real.log_div hb0.ne' ha0.ne'] at hl
  have hm := mul_le_mul_of_nonneg_left hl ha0.le
  have he : a*(b/a-1)=b-a := by field_simp <;> ring
  rw [he] at hm
  have hpos := mul_nonneg (sub_nonneg.mpr hab) (Real.log_nonneg ha)
  apply (div_le_div_iff₀ hb0 ha0).mpr
  nlinarith

end
end JacobsthalFormal

end MertensSource13

/- JacobsthalFormal.PrimePowerUpperV215 -/
section MertensSource14

set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators
noncomputable section

/-- Higher prime powers retained in Legendre's formula. -/
def primePowerFloorCredit (P : Finset ℕ) (k n : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ j ∈ Finset.Ico 2 (k+2), ((n / p^j : ℕ) : ℝ) * Real.log (p:ℝ)

def primePowerSelectedMass (P : Finset ℕ) (k : ℕ) : ℝ :=
  ∑ p ∈ P, ∑ j ∈ Finset.Ico 2 (k+2), Real.log (p:ℝ) / (p:ℝ)^j

def primePowerSelectedCost (P : Finset ℕ) (k : ℕ) : ℝ :=
  (k:ℝ) * ∑ p ∈ P, Real.log (p:ℝ)

theorem prime_factorial_selected_powers {p : ℕ} (hp : p.Prime) (n k : ℕ) :
    n / p + ∑ j ∈ Finset.Ico 2 (k+2), n / p^j ≤ (n.factorial).factorization p := by
  have hsum : (∑ j ∈ Finset.Ico 1 (k+2), n / p^j) ≤ (n.factorial).factorization p := by
    apply (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero n)).mp
    apply (hp.pow_dvd_factorial_iff (b := max (k+2) (Nat.log p n+2)) (by omega)).mpr
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [Finset.mem_Ico] at hj ⊢
      exact ⟨hj.1, lt_of_lt_of_le hj.2 (le_max_left _ _)⟩
    · intros; exact Nat.zero_le _
  have he : (∑ j ∈ Finset.Ico 1 (k+2), n / p^j) =
      n / p + ∑ j ∈ Finset.Ico 2 (k+2), n / p^j := by
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < k+2)]
    simp
  rwa [he] at hsum

theorem primePowerFloorCredit_nonneg {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (k n : ℕ) :
    0 ≤ primePowerFloorCredit P k n := by
  apply Finset.sum_nonneg
  intro p hp
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (hP p hp).one_lt.le))

set_option maxHeartbeats 3200000 in
/-- The exact floor credit is subtracted before applying Stirling. -/
theorem prime_floor_log_sum_add_credit_le_factorial {P : Finset ℕ} {n : ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) (k : ℕ) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, ((n/p:ℕ):ℝ)*Real.log (p:ℝ)) +
      primePowerFloorCredit P k n ≤ Real.log (n.factorial:ℝ) := by
  classical
  let A := (Finset.range (n+1)).filter Nat.Prime
  have hPA : P ⊆ A := by
    intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := (hP p hp).2; omega), (hP p hp).1⟩
  have hsub : primePowerFloorCredit P k n ≤
      ∑ p ∈ A, ∑ j ∈ Finset.Ico 2 (k+2), ((n / p^j : ℕ):ℝ)*Real.log (p:ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg hPA
    intro p hp _
    apply Finset.sum_nonneg
    intro j hj
    exact mul_nonneg (by positivity)
      (Real.log_nonneg (by exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le))
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum, factorial_prime_support]
  calc
    _ ≤ (∑ p ∈ A, ((n/p:ℕ):ℝ)*Real.log (p:ℝ)) +
        ∑ p ∈ A, ∑ j ∈ Finset.Ico 2 (k+2), ((n / p^j : ℕ):ℝ)*Real.log (p:ℝ) := add_le_add le_rfl hsub
    _ = ∑ p ∈ A, (((n/p:ℕ):ℝ) + ∑ j ∈ Finset.Ico 2 (k+2), ((n / p^j : ℕ):ℝ))*Real.log (p:ℝ) := by
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro p hp
      have hp' := (Finset.mem_filter.mp hp).2
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hp'.one_lt.le))
      exact_mod_cast prime_factorial_selected_powers hp' n k

/-- Retaining any selected higher prime powers improves the old upper bound. -/
theorem prime_weighted_sum_upper_floor_credit {P : Finset ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) (k : ℕ) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ)+Real.log 4-1+(Real.log (n:ℝ)+1)/(n:ℝ)-primePowerFloorCredit P k n/(n:ℝ) := by
  have hpoint : ∀ p∈(Finset.range (n+1)).filter Nat.Prime,
      (n:ℝ)*(Real.log (p:ℝ)/(p:ℝ)) ≤ ((n/p:ℕ):ℝ)*Real.log (p:ℝ)+Real.log (p:ℝ) := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).2
    have hdiv : (n:ℝ)/(p:ℝ) ≤ ((n/p:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast hp'.pos : (0:ℝ) < p)).mpr
      have hr := Nat.mod_lt n hp'.pos
      have hd := Nat.div_add_mod n p
      have hh : n ≤ (n/p+1)*p := by nlinarith
      exact_mod_cast hh
    have h := mul_le_mul_of_nonneg_right hdiv
      (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hp'.one_lt.le))
    convert h using 1 <;> ring
  have hs := Finset.sum_le_sum hpoint
  rw [← Finset.mul_sum, Finset.sum_add_distrib] at hs
  have hf := (prime_floor_log_sum_add_credit_le_factorial hP k).trans (log_factorial_upper n hn)
  have ht := primeThetaNat_le n
  change (∑ p∈(Finset.range (n+1)).filter Nat.Prime,Real.log (p:ℝ)) ≤ (n:ℝ)*Real.log 4 at ht
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ)*((Real.log (n:ℝ)+1)/(n:ℝ))=Real.log (n:ℝ)+1 := by field_simp
  have hc : (n:ℝ)*(primePowerFloorCredit P k n/(n:ℝ))=primePowerFloorCredit P k n := by field_simp
  apply (mul_le_mul_iff_right₀ hn0).mp
  nlinarith

/-- A finite geometric mass lower-bounds the floor credit, with explicit rounding cost. -/
theorem primePowerSelectedMass_le_floor_add_cost {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime) (k n : ℕ) :
    (n:ℝ)*primePowerSelectedMass P k ≤ primePowerFloorCredit P k n+primePowerSelectedCost P k := by
  have hpoint : ∀ p ∈ P, ∀ j ∈ Finset.Ico 2 (k+2),
      (n:ℝ)*(Real.log (p:ℝ)/(p:ℝ)^j) ≤ ((n/p^j:ℕ):ℝ)*Real.log (p:ℝ)+Real.log (p:ℝ) := by
    intro p hp j hj
    have hdiv : (n:ℝ)/((p^j:ℕ):ℝ) ≤ ((n/p^j:ℕ):ℝ)+1 := by
      apply (div_le_iff₀ (by exact_mod_cast pow_pos (hP p hp).pos j : (0:ℝ) < (p^j:ℕ))).mpr
      have hr := Nat.mod_lt n (pow_pos (hP p hp).pos j)
      have hd := Nat.div_add_mod n (p^j)
      have hh : n ≤ (n/p^j+1)*p^j := by nlinarith
      exact_mod_cast hh
    rw [Nat.cast_pow] at hdiv
    have h := mul_le_mul_of_nonneg_right hdiv
      (Real.log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast (hP p hp).one_lt.le))
    convert h using 1 <;> ring
  have hs := Finset.sum_le_sum (fun p hp => Finset.sum_le_sum (hpoint p hp))
  simpa [primePowerSelectedMass, primePowerFloorCredit, primePowerSelectedCost,
    Finset.mul_sum, Finset.sum_add_distrib, Nat.card_Ico, mul_comm] using hs

/-- A completely elementary upper bound with an explicit selected prime-power saving. -/
theorem prime_weighted_sum_upper_selected {P : Finset ℕ} {n : ℕ} (hn : 1 ≤ n)
    (hP : ∀ p ∈ P, p.Prime ∧ p ≤ n) (k : ℕ) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ)+Real.log 4-1-primePowerSelectedMass P k+
        (Real.log (n:ℝ)+1+primePowerSelectedCost P k)/(n:ℝ) := by
  have hu := prime_weighted_sum_upper_floor_credit hn hP k
  have hc := primePowerSelectedMass_le_floor_add_cost (fun p hp => (hP p hp).1) k n
  have hn0 : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have he : (n:ℝ)*((Real.log (n:ℝ)+1)/(n:ℝ))=Real.log (n:ℝ)+1 := by field_simp
  have he' : (n:ℝ)*((Real.log (n:ℝ)+1+primePowerSelectedCost P k)/(n:ℝ))=
      Real.log (n:ℝ)+1+primePowerSelectedCost P k := by field_simp
  have he'' : (n:ℝ)*(primePowerFloorCredit P k n/(n:ℝ))=primePowerFloorCredit P k n := by field_simp
  apply hu.trans
  apply (mul_le_mul_iff_right₀ hn0).mp
  nlinarith
end
end JacobsthalFormal

end MertensSource14

/- JacobsthalFormal.PrimePowerUpperLogsV215 -/
section MertensSource15

namespace JacobsthalFormal
theorem primePowerUpperLog2_bounds : (693147/1000000:ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (693148/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (0/1 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (0/1 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(0/1 : ℝ))/(1-(0/1 : ℝ)) = (2 : ℝ)/2^1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog3_bounds : (1098612/1000000:ℝ) ≤ Real.log 3 ∧
    Real.log 3 ≤ (1098613/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(1/5 : ℝ))/(1-(1/5 : ℝ)) = (3 : ℝ)/2^1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog5_bounds : (1609437/1000000:ℝ) ≤ Real.log 5 ∧
    Real.log 5 ≤ (1609438/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1/9 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (1/9 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(1/9 : ℝ))/(1-(1/9 : ℝ)) = (5 : ℝ)/2^2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog7_bounds : (1945910/1000000:ℝ) ≤ Real.log 7 ∧
    Real.log 7 ≤ (1945911/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (3/11 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (3/11 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(3/11 : ℝ))/(1-(3/11 : ℝ)) = (7 : ℝ)/2^2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog11_bounds : (2397895/1000000:ℝ) ≤ Real.log 11 ∧
    Real.log 11 ≤ (2397896/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (3/19 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (3/19 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(3/19 : ℝ))/(1-(3/19 : ℝ)) = (11 : ℝ)/2^3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog13_bounds : (2564949/1000000:ℝ) ≤ Real.log 13 ∧
    Real.log 13 ≤ (2564950/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (5/21 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (5/21 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(5/21 : ℝ))/(1-(5/21 : ℝ)) = (13 : ℝ)/2^3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog17_bounds : (2833213/1000000:ℝ) ≤ Real.log 17 ∧
    Real.log 17 ≤ (2833214/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1/33 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (1/33 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(1/33 : ℝ))/(1-(1/33 : ℝ)) = (17 : ℝ)/2^4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog19_bounds : (2944438/1000000:ℝ) ≤ Real.log 19 ∧
    Real.log 19 ≤ (2944439/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (3/35 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (3/35 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(3/35 : ℝ))/(1-(3/35 : ℝ)) = (19 : ℝ)/2^4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog23_bounds : (3135494/1000000:ℝ) ≤ Real.log 23 ∧
    Real.log 23 ≤ (3135495/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (7/39 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (7/39 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(7/39 : ℝ))/(1-(7/39 : ℝ)) = (23 : ℝ)/2^4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog29_bounds : (3367295/1000000:ℝ) ≤ Real.log 29 ∧
    Real.log 29 ≤ (3367296/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (13/45 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (13/45 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(13/45 : ℝ))/(1-(13/45 : ℝ)) = (29 : ℝ)/2^4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog31_bounds : (3433987/1000000:ℝ) ≤ Real.log 31 ∧
    Real.log 31 ≤ (3433988/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (15/47 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (15/47 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(15/47 : ℝ))/(1-(15/47 : ℝ)) = (31 : ℝ)/2^4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog37_bounds : (3610917/1000000:ℝ) ≤ Real.log 37 ∧
    Real.log 37 ≤ (3610918/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (5/69 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (5/69 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(5/69 : ℝ))/(1-(5/69 : ℝ)) = (37 : ℝ)/2^5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog41_bounds : (3713572/1000000:ℝ) ≤ Real.log 41 ∧
    Real.log 41 ≤ (3713573/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (9/73 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (9/73 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(9/73 : ℝ))/(1-(9/73 : ℝ)) = (41 : ℝ)/2^5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog43_bounds : (3761200/1000000:ℝ) ≤ Real.log 43 ∧
    Real.log 43 ≤ (3761201/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (11/75 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (11/75 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(11/75 : ℝ))/(1-(11/75 : ℝ)) = (43 : ℝ)/2^5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog47_bounds : (3850147/1000000:ℝ) ≤ Real.log 47 ∧
    Real.log 47 ≤ (3850148/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (15/79 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (15/79 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(15/79 : ℝ))/(1-(15/79 : ℝ)) = (47 : ℝ)/2^5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog4_bounds : (1386294/1000000:ℝ) ≤ Real.log 4 ∧
    Real.log 4 ≤ (1386295/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (0/1 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (0/1 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(0/1 : ℝ))/(1-(0/1 : ℝ)) = (4 : ℝ)/2^2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

theorem primePowerUpperLog36288_bounds : (10499242/1000000:ℝ) ≤ Real.log 36288 ∧
    Real.log 36288 ≤ (10499243/1000000:ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (55/1079 : ℝ)) (by norm_num) (by norm_num) 12
  have hhi := Real.log_div_le_sum_range_add (x := (55/1079 : ℝ)) (by norm_num) (by norm_num) 12
  rw [show (1+(55/1079 : ℝ))/(1-(55/1079 : ℝ)) = (36288 : ℝ)/2^15 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

end JacobsthalFormal

end MertensSource15

/- JacobsthalFormal.PrimePowerUpperCertificateV215 -/
section MertensSource16

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace JacobsthalFormal

/-- The selected primes and exponents are only a convenience; the preceding theorem
allows any finite selection and never discards the exact floor saving. -/
def primePowerUpperPrimes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47}

theorem primePowerUpperPrimes_valid : ∀ p ∈ primePowerUpperPrimes, p.Prime ∧ p ≤ 47 := by
  decide +kernel

noncomputable section

def primePowerLogLower (p : ℕ) : ℚ :=
  if p=2 then 693147/1000000 else
  if p=3 then 1098612/1000000 else
  if p=5 then 1609437/1000000 else
  if p=7 then 1945910/1000000 else
  if p=11 then 2397895/1000000 else
  if p=13 then 2564949/1000000 else
  if p=17 then 2833213/1000000 else
  if p=19 then 2944438/1000000 else
  if p=23 then 3135494/1000000 else
  if p=29 then 3367295/1000000 else
  if p=31 then 3433987/1000000 else
  if p=37 then 3610917/1000000 else
  if p=41 then 3713572/1000000 else
  if p=43 then 3761200/1000000 else
  if p=47 then 3850147/1000000 else
  0

theorem primePowerLogLower_le {p : ℕ} (hp : p ∈ primePowerUpperPrimes) :
    (primePowerLogLower p:ℝ) ≤ Real.log p := by
  simp only [primePowerUpperPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa [primePowerLogLower] using primePowerUpperLog2_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog3_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog5_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog7_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog11_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog13_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog17_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog19_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog23_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog29_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog31_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog37_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog41_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog43_bounds.1
  · simpa [primePowerLogLower] using primePowerUpperLog47_bounds.1

theorem primePowerUpperMass_lower : (7309/10000:ℝ) ≤ primePowerSelectedMass primePowerUpperPrimes 6 := by
  have hsum : (∑ p ∈ primePowerUpperPrimes, ∑ j ∈ Finset.Ico 2 (6+2),
      (primePowerLogLower p:ℝ)/(p:ℝ)^j) ≤ primePowerSelectedMass primePowerUpperPrimes 6 := by
    apply Finset.sum_le_sum
    intro p hp
    apply Finset.sum_le_sum
    intro j hj
    exact div_le_div_of_nonneg_right (primePowerLogLower_le hp) (by positivity)
  have hq : (7309/10000:ℚ) ≤ ∑ p ∈ primePowerUpperPrimes, ∑ j ∈ Finset.Ico 2 (6+2),
      primePowerLogLower p/(p:ℚ)^j := by decide +kernel
  have hr : (7309/10000:ℝ) ≤ ∑ p ∈ primePowerUpperPrimes, ∑ j ∈ Finset.Ico 2 (6+2),
      (primePowerLogLower p:ℝ)/(p:ℝ)^j := by
    have hh := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_div, Rat.cast_sum, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat] using hh
  exact hr.trans hsum

theorem primePowerLogUpper_ge {p : ℕ} (hp : p ∈ primePowerUpperPrimes) :
    Real.log p ≤ ((primePowerLogLower p+1/1000000:ℚ):ℝ) := by
  simp only [primePowerUpperPrimes, Finset.mem_insert, Finset.mem_singleton] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := primePowerUpperLog2_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog3_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog5_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog7_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog11_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog13_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog17_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog19_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog23_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog29_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog31_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog37_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog41_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog43_bounds.2
    norm_num [primePowerLogLower] at *
    exact h
  · have h := primePowerUpperLog47_bounds.2
    norm_num [primePowerLogLower] at *
    exact h

theorem primePowerUpperCost_upper : primePowerSelectedCost primePowerUpperPrimes 6 ≤ 246 := by
  have hs := Finset.sum_le_sum (fun p (hp : p ∈ primePowerUpperPrimes) => primePowerLogUpper_ge hp)
  have hm := mul_le_mul_of_nonneg_left hs (by norm_num : (0:ℝ) ≤ 6)
  have hq : (6:ℚ)*(∑ p ∈ primePowerUpperPrimes, (primePowerLogLower p+1/1000000)) ≤ 246 := by decide +kernel
  have hr : (6:ℝ)*(∑ p ∈ primePowerUpperPrimes, ((primePowerLogLower p+1/1000000:ℚ):ℝ)) ≤ 246 := by
    have hh := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_mul, Rat.cast_sum, Rat.cast_ofNat, Rat.cast_add, Rat.cast_div, Rat.cast_one] using hh
  exact hm.trans hr

theorem primePowerUpper_log4 : Real.log 4 ≤ (13863/10000:ℝ) := by
  have h := primePowerUpperLog4_bounds.2
  linarith

theorem primePowerUpper_log36288 : Real.log 36288 ≤ (21/2:ℝ) := by
  have h := primePowerUpperLog36288_bounds.2
  linarith

/-- Global, unconditional weighted-prime improvement beyond the certified harmonic horizon. -/
theorem prime_weighted_sum_upper_tail {n : ℕ} (hn : 36288 ≤ n) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ) - 337/1000 := by
  have hP : ∀ p ∈ primePowerUpperPrimes, p.Prime ∧ p ≤ n := by
    intro p hp
    have h := primePowerUpperPrimes_valid p hp
    exact ⟨h.1, by omega⟩
  have hu := prime_weighted_sum_upper_selected (by omega : 1 ≤ n) hP 6
  have hnR : (36288:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have he := prime_weighted_endpoint_antitone (by norm_num : (1:ℝ) ≤ 36288) hnR
  have he' : (Real.log (n:ℝ)+1)/(n:ℝ) ≤ (23/2:ℝ)/36288 := by
    exact he.trans (div_le_div_of_nonneg_right (by have := primePowerUpper_log36288; linarith) (by norm_num))
  have hc : primePowerSelectedCost primePowerUpperPrimes 6/(n:ℝ) ≤ (246:ℝ)/36288 := by
    calc
      _ ≤ 246/(n:ℝ) := div_le_div_of_nonneg_right primePowerUpperCost_upper hn0.le
      _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hnR
  have hm := primePowerUpperMass_lower
  have hl := primePowerUpper_log4
  rw [add_div] at hu
  linarith

theorem prime_weighted_sum_upper_sub_third {n : ℕ} (hn : 36288 ≤ n) :
    (∑ p ∈ (Finset.range (n+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ)) ≤
      Real.log (n:ℝ) - 1/3 := by
  have h := prime_weighted_sum_upper_tail hn
  linarith
end
end JacobsthalFormal

end MertensSource16

/- JacobsthalFormal.PrimeWeightedRealV215 -/
section MertensSource17

set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

/-- The log-weighted prime measure, including the prime two. -/
def primeLogWeight (p : ℕ) : ℝ := if p.Prime then Real.log (p:ℝ)/(p:ℝ) else 0

theorem primeLogWeight_cumulative (t : ℝ) :
    supportCumulative primeLogWeight t =
      ∑ p ∈ (Finset.range (⌊t⌋₊+1)).filter Nat.Prime, Real.log (p:ℝ)/(p:ℝ) := by
  simp only [supportCumulative, primeLogWeight, Finset.sum_filter]
  congr 1
  ext p
  simp only [Finset.mem_Icc, Finset.mem_range]
  omega

/-- No rounding loss remains: the positive Stirling endpoint absorbs the floor gap. -/
theorem primeLogWeight_cumulative_lower {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 1 ≤ t) :
    Real.log t - 1 - (primePowerCorrection m+primePowerTailPotential m) ≤
      supportCumulative primeLogWeight t := by
  have hn : 1 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hnR : (0:ℝ) < ⌊t⌋₊ := by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)
  have ht0 : 0<t := by linarith
  have h := prime_weighted_sum_lower_uniform hm ⌊t⌋₊ hn
  have hl := Real.log_le_sub_one_of_pos (div_pos ht0 hnR)
  rw [Real.log_div ht0.ne' hnR.ne'] at hl
  have hf : t < (⌊t⌋₊:ℝ)+1 := Nat.lt_floor_add_one t
  have hg : t/(⌊t⌋₊:ℝ)-1 ≤ 1/(⌊t⌋₊:ℝ) := by
    apply (le_div_iff₀ hnR).mpr
    have he : (t/(⌊t⌋₊:ℝ)-1)*(⌊t⌋₊:ℝ)=t-(⌊t⌋₊:ℝ) := by field_simp
    rw [he]
    linarith
  rw [primeLogWeight_cumulative]
  linarith

theorem primeLogWeight_cumulative_upper {t : ℝ} (ht : 36288 ≤ t) :
    supportCumulative primeLogWeight t ≤ Real.log t - 337/1000 := by
  have hn : 36288 ≤ ⌊t⌋₊ := Nat.le_floor (by simpa using ht)
  have hn0 : (0:ℝ) < ⌊t⌋₊ := by exact_mod_cast (show 0 < ⌊t⌋₊ by omega)
  have h := prime_weighted_sum_upper_tail hn
  have hl := Real.log_le_log hn0 (Nat.floor_le (by linarith : 0 ≤ t))
  rw [primeLogWeight_cumulative]
  linarith

def primeLogTailWidth (m : ℕ) : ℝ := 663/1000+primePowerCorrection m+primePowerTailPotential m

/-- Global comparison for increasing weights, with a tunable elementary error. -/
theorem primeLogWeighted_upper_increasing {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {f : ℝ → ℝ} (ha : 36288 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv f t) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*primeLogWeight k) ≤
      (∫ t in a..b, f t/t) + primeLogTailWidth m*f b := by
  have hlog : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ Real.log t := by
    intro t ht
    exact (Real.hasDerivAt_log (by linarith [ht.1] : t≠0)).differentiableAt
  have hdlog : ContinuousOn (deriv Real.log) (Set.Icc a b) := by
    have hc : ContinuousOn (fun t : ℝ => 1/t) (Set.Icc a b) :=
      continuousOn_const.div continuousOn_id (fun t ht => by change t≠0; linarith [ht.1])
    apply hc.congr
    intro t ht
    simpa only [one_div] using (Real.hasDerivAt_log (by linarith [ht.1] : t≠0)).deriv
  have h := support_abel_upper_increasing primeLogWeight (G := Real.log)
    (δ := 1+(primePowerCorrection m+primePowerTailPotential m)) (ε := -(337/1000))
    (by linarith) hab hf hlog hdf hdlog hfa hfb hinc
    (fun t ht => by have h := primeLogWeight_cumulative_lower hm (show 1≤t by linarith [ht.1]); linarith)
    (by have h := primeLogWeight_cumulative_upper (ha.trans hab); linarith)
  convert h using 1
  simp only [Real.deriv_log, mul_one_div, primeLogTailWidth]
  congr 1 <;> ring

theorem primeLogWeighted_upper_decreasing {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {f : ℝ → ℝ} (ha : 36288 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv f t ≤ 0) :
    (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*primeLogWeight k) ≤
      (∫ t in a..b, f t/t) + primeLogTailWidth m*f a := by
  have hlog : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ Real.log t := by
    intro t ht
    exact (Real.hasDerivAt_log (by linarith [ht.1] : t≠0)).differentiableAt
  have hdlog : ContinuousOn (deriv Real.log) (Set.Icc a b) := by
    have hc : ContinuousOn (fun t : ℝ => 1/t) (Set.Icc a b) :=
      continuousOn_const.div continuousOn_id (fun t ht => by change t≠0; linarith [ht.1])
    apply hc.congr
    intro t ht
    simpa only [one_div] using (Real.hasDerivAt_log (by linarith [ht.1] : t≠0)).deriv
  have h := support_abel_upper_decreasing primeLogWeight (G := Real.log)
    (δ := 1+(primePowerCorrection m+primePowerTailPotential m)) (ε := -(337/1000))
    (by linarith) hab hf hlog hdf hdlog hfa hfb hdec
    (fun t ht => by have h := primeLogWeight_cumulative_upper (ha.trans ht.1); linarith)
    (by have h := primeLogWeight_cumulative_lower hm (show 1≤a by linarith); linarith)
  convert h using 1
  simp only [Real.deriv_log, mul_one_div, primeLogTailWidth]
  congr 1 <;> ring
end
end JacobsthalFormal

end MertensSource17

/- JacobsthalFormal.SupportLogWeightedTailV215 -/
section MertensSource18

set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral
open scoped BigOperators
noncomputable section

/-- Divide the test weight by log before switching from reciprocal to log-weighted primes. -/
theorem supportPrimeWeighted_logWeight_eq (a b : ℝ) (f : ℝ → ℝ) :
    supportPrimeWeighted a b f =
      ∑ p ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (f p/Real.log p)*primeLogWeight p := by
  unfold supportPrimeWeighted supportPrimeWindow
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p hp
  unfold primeLogWeight
  split_ifs with hprime
  · have hlog : Real.log (p:ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast hprime.one_lt : (1:ℝ)<p)).ne'
    field_simp
  · simp

/-- An unconditional reciprocal-prime comparison beyond 36288. The monotonicity
condition belongs to f/log, not f. No global harmonic-error conjecture is used. -/
theorem supportPrimeWeighted_log_tail_increasing {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {f : ℝ → ℝ} (ha : 36288 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x => f x/Real.log x) t)
    (hdf : ContinuousOn (deriv (fun x => f x/Real.log x)) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hinc : ∀ t ∈ Set.Icc a b, 0 ≤ deriv (fun x => f x/Real.log x) t) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) +
      primeLogTailWidth m*f b/Real.log b := by
  have h := primeLogWeighted_upper_increasing hm ha hab hf hdf
    (div_nonneg hfa (Real.log_nonneg (by linarith)))
    (div_nonneg hfb (Real.log_nonneg (by linarith))) hinc
  rw [← supportPrimeWeighted_logWeight_eq] at h
  convert h using 1
  congr 1
  · congr 1
    ext t
    ring
  · ring

theorem supportPrimeWeighted_log_tail_decreasing {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} {f : ℝ → ℝ} (ha : 36288 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ (fun x => f x/Real.log x) t)
    (hdf : ContinuousOn (deriv (fun x => f x/Real.log x)) (Set.Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Set.Icc a b, deriv (fun x => f x/Real.log x) t ≤ 0) :
    supportPrimeWeighted a b f ≤ (∫ t in a..b, f t/(t*Real.log t)) +
      primeLogTailWidth m*f a/Real.log a := by
  have h := primeLogWeighted_upper_decreasing hm ha hab hf hdf
    (div_nonneg hfa (Real.log_nonneg (by linarith)))
    (div_nonneg hfb (Real.log_nonneg (by linarith))) hdec
  rw [← supportPrimeWeighted_logWeight_eq] at h
  convert h using 1
  congr 1
  · congr 1
    ext t
    ring
  · ring

/-- A generic calculus helper for the transformed prime-sum weight. -/
theorem support_div_log_deriv_continuous {a b : ℝ} {f : ℝ → ℝ} (ha : 1<a)
    (hf : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (hdf : ContinuousOn (deriv f) (Set.Icc a b)) :
    ContinuousOn (deriv (fun t => f t/Real.log t)) (Set.Icc a b) := by
  have hfc : ContinuousOn f (Set.Icc a b) := fun t ht => (hf t ht).continuousAt.continuousWithinAt
  have hlog : ContinuousOn Real.log (Set.Icc a b) :=
    continuousOn_id.log (fun t ht => by change t≠0; linarith [ht.1])
  have hinv : ContinuousOn (fun t : ℝ => 1/t) (Set.Icc a b) :=
    continuousOn_const.div continuousOn_id (fun t ht => by change t≠0; linarith [ht.1])
  have hc := ((hdf.mul hlog).sub (hfc.mul hinv)).div (hlog.pow 2)
    (fun t ht => pow_ne_zero 2 (Real.log_pos (ha.trans_le ht.1)).ne')
  apply hc.congr
  intro t ht
  change deriv (fun t => f t / Real.log t) t =
    (deriv f t * Real.log t - f t * (1 / t)) / Real.log t ^ 2
  have hd := ((hf t ht).hasDerivAt.div (Real.hasDerivAt_log (by linarith [ht.1]))
    (Real.log_pos (ha.trans_le ht.1)).ne').deriv
  change deriv (fun z : ℝ => f z / Real.log z) t =
    (deriv f t * Real.log t - f t * t⁻¹) / Real.log t ^ 2 at hd
  simpa only [one_div] using hd
end
end JacobsthalFormal

end MertensSource18

/- JacobsthalFormal.PrimeWeightedTailConstantsV215 -/
section MertensSource19

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
namespace JacobsthalFormal
noncomputable section

theorem primePowerUpperPrimes_complete :
    (Finset.range 48).filter Nat.Prime = primePowerUpperPrimes := by decide +kernel

theorem primePowerCorrection47_upper : primePowerCorrection 47 ≤ (737/1000:ℝ) := by
  have hsum : primePowerCorrection 47 ≤
      ∑ p ∈ primePowerUpperPrimes, ((primePowerLogLower p+1/1000000:ℚ):ℝ)/((p:ℝ)*((p:ℝ)-1)) := by
    unfold primePowerCorrection
    norm_num only [show 47+1=48 from rfl]
    rw [primePowerUpperPrimes_complete]
    apply Finset.sum_le_sum
    intro p hp
    have hpR : (1:ℝ) ≤ p := by exact_mod_cast (primePowerUpperPrimes_valid p hp).1.one_lt.le
    exact div_le_div_of_nonneg_right (primePowerLogUpper_ge hp)
      (mul_nonneg (by linarith) (by linarith))
  have hq : (∑ p ∈ primePowerUpperPrimes,
      (primePowerLogLower p+1/1000000)/((p:ℚ)*((p:ℚ)-1))) ≤ (737/1000:ℚ) := by decide +kernel
  have hr : (∑ p ∈ primePowerUpperPrimes,
      ((primePowerLogLower p+1/1000000:ℚ):ℝ)/((p:ℝ)*((p:ℝ)-1))) ≤ (737/1000:ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).2 hq
    simpa only [Rat.cast_sum, Rat.cast_div, Rat.cast_mul, Rat.cast_sub,
      Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, Rat.cast_add] using hh
  exact hsum.trans hr

theorem primePowerTailPotential47_upper : primePowerTailPotential 47 ≤ (5158888/47000000:ℝ) := by
  have h64 : Real.log 64 = 6*Real.log 2 := by
    have h := Real.log_pow (2:ℝ) 6
    norm_num at h
    exact h
  have h48 : Real.log 48 ≤ Real.log 64 := Real.log_le_log (by norm_num) (by norm_num)
  have h2 := primePowerUpperLog2_bounds.2
  rw [h64] at h48
  unfold primePowerTailPotential
  norm_num
  linarith

/-- A simple numeric width; the tunable formula remains available and can be sharper. -/
theorem primeLogTailWidth47_upper : primeLogTailWidth 47 ≤ (151/100:ℝ) := by
  have hQ := primePowerCorrection47_upper
  have hF := primePowerTailPotential47_upper
  unfold primeLogTailWidth
  linarith
end
end JacobsthalFormal

end MertensSource19

/- JacobsthalFormal.MertensHarmonicEndpointsV224 -/
section MertensSource20

/-!
Strict-cutoff prime harmonic sums as left limits of the existing inclusive
sum. This is an endpoint theorem, independent of any prime-distribution bound.
Analytic inequalities are transferred only when explicitly supplied.
-/
set_option autoImplicit false
namespace JacobsthalFormal
open scoped BigOperators Topology
open Filter Set
noncomputable section

/-- The strict error with an arbitrary constant, so it can use the existing
harmonic interfaces without changing the chosen constant. -/
def supportPrimeErrorBelow (B u : ℝ) : ℝ :=
  mertensPrimeHarmonicBelow u - (Real.log (Real.log u) + B)

theorem supportPrimeErrorBelow_mertens (u : ℝ) :
    supportPrimeErrorBelow mertensPrimeConstant u = mertensPrimeErrorBelow u := rfl

/-- Exact integer endpoint relation on the final cell before u. -/
theorem mertens_floor_succ_eq_ceil_on_left {u t : ℝ} (hu : 0 < u)
    (ht : ((⌈u⌉₊ - 1 : ℕ) : ℝ) ≤ t) (htu : t < u) :
    ⌊t⌋₊ + 1 = ⌈u⌉₊ := by
  have hN : 0 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by simpa using hu)
  have ht0 : 0 ≤ t := (Nat.cast_nonneg _).trans ht
  have hlo : ⌈u⌉₊ - 1 ≤ ⌊t⌋₊ := (Nat.le_floor_iff ht0).mpr ht
  have hhi : ⌊t⌋₊ < ⌈u⌉₊ := (Nat.floor_lt ht0).mpr (htu.trans_le (Nat.le_ceil u))
  omega

/-- On the last integer cell before u, the inclusive harmonic sum is exactly
the sum over primes strictly below u. The cell excludes u itself. -/
theorem supportPrimeHarmonic_eq_below_on_left {u t : ℝ} (hu : 0 < u)
    (ht : ((⌈u⌉₊ - 1 : ℕ) : ℝ) ≤ t) (htu : t < u) :
    supportPrimeHarmonic t = mertensPrimeHarmonicBelow u := by
  rw [← mertensPrimeHarmonicPrefix_floor, mertens_floor_succ_eq_ceil_on_left hu ht htu]
  rfl

/-- The left limit retains the strict cutoff even when u is prime. -/
theorem supportPrimeHarmonic_tendsto_left {u : ℝ} (hu : 0 < u) :
    Tendsto supportPrimeHarmonic (nhdsWithin u (Iio u)) (𝓝 (mertensPrimeHarmonicBelow u)) := by
  have hN : 0 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by simpa using hu)
  have hm : ((⌈u⌉₊ - 1 : ℕ) : ℝ) < u := Nat.lt_ceil.mp (by omega)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT hm] with t ht
  exact (supportPrimeHarmonic_eq_below_on_left hu ht.1.le ht.2).symm

theorem supportPrimeError_tendsto_left {B u : ℝ} (hu : 1 < u) :
    Tendsto (supportPrimeError B) (nhdsWithin u (Iio u)) (𝓝 (supportPrimeErrorBelow B u)) := by
  have hlog : ContinuousAt (fun t : ℝ => Real.log (Real.log t) + B) u :=
    ((Real.continuousAt_log (by linarith)).log (Real.log_pos hu).ne').add_const B
  exact (supportPrimeHarmonic_tendsto_left (by linarith)).sub
    (hlog.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))

/-- Any continuous lower envelope survives passage to the strict endpoint.
The hypothesis concerns a genuine left neighborhood, not just the value at u. -/
theorem supportPrimeErrorBelow_lower_of_left {B a u : ℝ} {f : ℝ → ℝ}
    (hu : 1 < u) (hau : a < u) (hf : ContinuousAt f u)
    (h : ∀ t ∈ Ioo a u, f t ≤ supportPrimeError B t) :
    f u ≤ supportPrimeErrorBelow B u := by
  apply le_of_tendsto_of_tendsto (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))
    (supportPrimeError_tendsto_left hu)
  filter_upwards [Ioo_mem_nhdsLT hau] with t ht using h t ht

theorem supportPrimeErrorBelow_upper_of_left {B a u : ℝ} {f : ℝ → ℝ}
    (hu : 1 < u) (hau : a < u) (hf : ContinuousAt f u)
    (h : ∀ t ∈ Ioo a u, supportPrimeError B t ≤ f t) :
    supportPrimeErrorBelow B u ≤ f u := by
  apply le_of_tendsto_of_tendsto (supportPrimeError_tendsto_left hu)
    (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))
  filter_upwards [Ioo_mem_nhdsLT hau] with t ht using h t ht

/-- A constant lower bound transfers without paying a spurious 1/u term. -/
theorem supportPrimeErrorBelow_lower_constant {B a u δ : ℝ}
    (hu : 1 < u) (hau : a < u)
    (h : ∀ t ∈ Ioo a u, -δ ≤ supportPrimeError B t) :
    -δ ≤ supportPrimeErrorBelow B u :=
  supportPrimeErrorBelow_lower_of_left hu hau continuousAt_const h

/-- The variable error a/log(u) used in the Mertens ladder transfers with
its exact value at u, rather than a fixed larger neighborhood budget. -/
theorem supportPrimeErrorBelow_lower_div_log {B a u A : ℝ}
    (hu : 1 < u) (hau : a < u)
    (h : ∀ t ∈ Ioo a u, -(A / Real.log t) ≤ supportPrimeError B t) :
    -(A / Real.log u) ≤ supportPrimeErrorBelow B u := by
  apply supportPrimeErrorBelow_lower_of_left hu hau _ h
  exact (continuousAt_const.div (Real.continuousAt_log (by linarith))
    (Real.log_pos hu).ne').neg

/-- The strict sum never exceeds the inclusive sum at the same cutoff. -/
theorem mertensPrimeHarmonicBelow_le_inclusive (u : ℝ) :
    mertensPrimeHarmonicBelow u ≤ supportPrimeHarmonic u := by
  rw [← mertensPrimeHarmonicPrefix_floor]
  unfold mertensPrimeHarmonicBelow mertensPrimeHarmonicPrefix
  apply Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.range_mono (Nat.ceil_le_floor_add_one u))
  intro p _ _
  unfold supportPrimeReciprocal
  split_ifs <;> positivity

/-- An upper bound may be read directly at u; no continuity of its envelope
is needed, including at the eta-plus breakpoint 286. -/
theorem supportPrimeErrorBelow_le_inclusive (B u : ℝ) :
    supportPrimeErrorBelow B u ≤ supportPrimeError B u := by
  exact sub_le_sub_right (mertensPrimeHarmonicBelow_le_inclusive u) _

/-- Euler factors are at least one, so prefix products are monotone. -/
theorem mertensPrimeEulerPrefix_mono : Monotone mertensPrimeEulerPrefix := by
  apply monotone_nat_of_le_succ
  intro p
  have hf : (1 : ℝ) ≤ (if p.Prime then (1 - 1 / (p : ℝ))⁻¹ else 1) := by
    split_ifs with hp
    · have hp1 : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      have hx : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr hp1
      exact (one_le_inv₀ (show 0 < 1 - 1 / (p : ℝ) by linarith)).mpr
        (by
          have h : 0 ≤ 1 / (p : ℝ) := by positivity
          linarith)
    · exact le_rfl
  have h := mul_le_mul_of_nonneg_left hf (mertensPrimeEulerPrefix_pos p).le
  simpa only [mertensPrimeEulerPrefix, Finset.prod_range_succ, mul_one] using h

/-- An inclusive Euler-product upper estimate is also a strict-cutoff upper
estimate at the same real endpoint. -/
theorem mertensPrimeEulerBelow_le_inclusive (u : ℝ) :
    mertensPrimeEulerBelow u ≤ mertensPrimeEulerPrefix (⌊u⌋₊ + 1) :=
  mertensPrimeEulerPrefix_mono (Nat.ceil_le_floor_add_one u)

/-- The product has the same exact left-cell endpoint relation as the sum. -/
theorem mertensPrimeEulerPrefix_tendsto_left {u : ℝ} (hu : 0 < u) :
    Tendsto (fun t : ℝ => mertensPrimeEulerPrefix (⌊t⌋₊ + 1))
      (nhdsWithin u (Iio u)) (𝓝 (mertensPrimeEulerBelow u)) := by
  have hN : 0 < ⌈u⌉₊ := Nat.lt_ceil.mpr (by simpa using hu)
  have hm : ((⌈u⌉₊ - 1 : ℕ) : ℝ) < u := Nat.lt_ceil.mp (by omega)
  apply tendsto_const_nhds.congr'
  filter_upwards [Ioo_mem_nhdsLT hm] with t ht
  rw [mertens_floor_succ_eq_ceil_on_left hu ht.1.le ht.2]
  rfl

/-- Inclusive product lower bounds with continuous envelopes also pass to
the strict endpoint without including the prime at that endpoint. -/
theorem mertensPrimeEulerBelow_lower_of_left {a u : ℝ} {f : ℝ → ℝ}
    (hu : 0 < u) (hau : a < u) (hf : ContinuousAt f u)
    (h : ∀ t ∈ Ioo a u, f t ≤ mertensPrimeEulerPrefix (⌊t⌋₊ + 1)) :
    f u ≤ mertensPrimeEulerBelow u := by
  apply le_of_tendsto_of_tendsto
    (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio u)))
    (mertensPrimeEulerPrefix_tendsto_left hu)
  filter_upwards [Ioo_mem_nhdsLT hau] with t ht using h t ht

end
end JacobsthalFormal

end MertensSource20

/- JacobsthalFormal.MertensHarmonicOscillationV224 -/
section MertensSource21

/-! A two-sided elementary oscillation estimate for the centered prime harmonic
sum. All weighted-prime inputs are existing proved theorems. No global harmonic
error hypothesis, limit identification, or new finite cutoff is used. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory intervalIntegral Set
open scoped BigOperators
noncomputable section

/-- Lower counterpart of the existing decreasing-weight Abel estimate. -/
theorem support_abel_lower_decreasing (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Icc a b))
    (hdG : ContinuousOn (deriv G) (Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Icc a b, deriv f t ≤ 0)
    (hlower : ∀ t ∈ Icc a b, -δ ≤ supportCumulative c t-G t)
    (hupper : supportCumulative c a-G a ≤ ε) :
    (∫ t in a..b, f t*deriv G t) - (ε+δ)*f a ≤
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k := by
  have hGc : ContinuousOn G (Icc a b) := fun t ht => (hG t ht).continuousAt.continuousWithinAt
  have hdfi : IntervalIntegrable (deriv f) volume a b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hdf.integrableOn_Icc
  have hEi := support_abel_error_integrable c hab hGc hdf
  have hmono := integral_mono_on hab hEi (hdfi.mul_const (-δ))
    (fun t ht => mul_le_mul_of_nonpos_left (hlower t ht) (hdec t ht))
  rw [intervalIntegral.integral_mul_const, integral_deriv_eq_sub
    (fun t ht => hf t (by simpa only [Set.uIcc_of_le hab] using ht)) hdfi] at hmono
  have hb := mul_le_mul_of_nonneg_left (hlower b ⟨hab,le_rfl⟩) hfb
  have ha' := mul_le_mul_of_nonneg_left hupper hfa
  rw [support_abel_error_identity c ha hab hf hG hdf hdG]
  nlinarith

/-- With both cumulative error bounds, the interval error has both signs. -/
theorem support_abel_abs_decreasing (c : ℕ → ℝ) {f G : ℝ → ℝ} {a b δ ε : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b)
    (hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ f t)
    (hG : ∀ t ∈ Icc a b, DifferentiableAt ℝ G t)
    (hdf : ContinuousOn (deriv f) (Icc a b))
    (hdG : ContinuousOn (deriv G) (Icc a b))
    (hfa : 0 ≤ f a) (hfb : 0 ≤ f b)
    (hdec : ∀ t ∈ Icc a b, deriv f t ≤ 0)
    (hlower : ∀ t ∈ Icc a b, -δ ≤ supportCumulative c t-G t)
    (hupper : ∀ t ∈ Icc a b, supportCumulative c t-G t ≤ ε) :
    |(∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, f k*c k) -
      (∫ t in a..b, f t*deriv G t)| ≤ (ε+δ)*f a := by
  have hL := support_abel_lower_decreasing c ha hab hf hG hdf hdG hfa hfb hdec
    hlower (hupper a ⟨le_rfl,hab⟩)
  have hU := support_abel_upper_decreasing c ha hab hf hG hdf hdG hfa hfb hdec
    hupper (hlower a ⟨le_rfl,hab⟩)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- The reciprocal logarithm is the Abel test weight. -/
theorem mertens_inv_log_hasDeriv {t : ℝ} (ht : 1 < t) :
    HasDerivAt (fun x : ℝ => 1/Real.log x) (-(1/(t*(Real.log t)^2))) t := by
  have ht0 : t ≠ 0 := by linarith
  have hL : Real.log t ≠ 0 := (Real.log_pos ht).ne'
  convert (hasDerivAt_const t (1:ℝ)).div (Real.hasDerivAt_log ht0) hL using 1 <;> field_simp <;> ring

theorem mertens_inv_log_deriv_continuous {a b : ℝ} (ha : 1 < a) :
    ContinuousOn (deriv (fun x : ℝ => 1/Real.log x)) (Icc a b) := by
  apply support_div_log_deriv_continuous ha
  · intro t _; exact differentiableAt_const 1
  · simpa using (continuousOn_const : ContinuousOn (fun _ : ℝ => (0:ℝ)) (Icc a b))

/-- Exact integral of the smooth main term. -/
theorem mertens_loglog_integral {a b : ℝ} (ha : 1 < a) (hab : a ≤ b) :
    (∫ t in a..b, (1/Real.log t)*deriv Real.log t) =
      Real.log (Real.log b) - Real.log (Real.log a) := by
  have hf : ∀ t ∈ Set.uIcc a b,
      HasDerivAt (fun x : ℝ => Real.log (Real.log x)+0) (1/(t*Real.log t)) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    exact support_loglog_hasDeriv (ha.trans_le ht.1)
  have hc : ContinuousOn (fun t : ℝ => 1/(t*Real.log t)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    apply continuousOn_const.div (continuousOn_id.mul (continuousOn_id.log ?_)) ?_
    · intro t ht; change t ≠ 0; linarith [ht.1]
    · intro t ht; change t*Real.log t ≠ 0
      exact mul_ne_zero (by linarith [ht.1]) (Real.log_pos (ha.trans_le ht.1)).ne'
  have he : (fun t : ℝ => (1/Real.log t)*deriv Real.log t) =
      (fun t : ℝ => 1/(t*Real.log t)) := by
    funext t; rw [Real.deriv_log]; ring
  rw [he]
  simpa using integral_eq_sub_of_hasDerivAt hf hc.intervalIntegrable

private theorem cumulative_window (c : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    supportCumulative c b = supportCumulative c a + ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, c k := by
  have hfloor := Nat.floor_le_floor hab
  have he : Finset.Icc 0 ⌊b⌋₊ = Finset.Icc 0 ⌊a⌋₊ ∪ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊ := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hd : Disjoint (Finset.Icc 0 ⌊a⌋₊) (Finset.Ioc ⌊a⌋₊ ⌊b⌋₊) := by
    apply Finset.disjoint_left.mpr
    intro k hk hk'; simp only [Finset.mem_Icc, Finset.mem_Ioc] at hk hk'; omega
  unfold supportCumulative
  rw [he,Finset.sum_union hd]

/-- Centering removes the smooth log-log main term. -/
def mertensCenteredHarmonic (t : ℝ) : ℝ := supportPrimeHarmonic t - Real.log (Real.log t)

theorem mertensCenteredHarmonic_sub {a b : ℝ} (hab : a ≤ b) :
    mertensCenteredHarmonic b - mertensCenteredHarmonic a =
      (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (1/Real.log k)*primeLogWeight k) -
        (Real.log (Real.log b)-Real.log (Real.log a)) := by
  have he : (∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, (1/Real.log k)*primeLogWeight k) =
      ∑ k ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, supportPrimeReciprocal k := by
    rw [← supportPrimeWeighted_logWeight_eq (f := fun _ => 1), supportPrimeWeighted_eq]
    simp
  rw [he]
  have h := cumulative_window supportPrimeReciprocal hab
  change supportPrimeHarmonic b = supportPrimeHarmonic a + _ at h
  unfold mertensCenteredHarmonic
  linarith

/-- Uniform two-sided interval control, with a tunable elementary constant. -/
theorem mertensCenteredHarmonic_oscillation {m : ℕ} (hm : 1 ≤ m)
    {a b : ℝ} (ha : 36288 ≤ a) (hab : a ≤ b) :
    |mertensCenteredHarmonic b-mertensCenteredHarmonic a| ≤ primeLogTailWidth m / Real.log a := by
  have ha1 : 1 < a := by linarith
  have hf : ∀ t ∈ Icc a b, DifferentiableAt ℝ (fun x => 1/Real.log x) t :=
    fun t ht => (mertens_inv_log_hasDeriv (ha1.trans_le ht.1)).differentiableAt
  have hG : ∀ t ∈ Icc a b, DifferentiableAt ℝ Real.log t :=
    fun t ht => (Real.hasDerivAt_log (by linarith [ht.1])).differentiableAt
  have hdG : ContinuousOn (deriv Real.log) (Icc a b) := by
    have hc : ContinuousOn (fun t : ℝ => 1/t) (Icc a b) :=
      continuousOn_const.div continuousOn_id (fun t ht => by change t ≠ 0; linarith [ht.1])
    apply hc.congr
    intro t ht
    simpa only [one_div] using (Real.hasDerivAt_log (by linarith [ht.1] : t ≠ 0)).deriv
  have hdec : ∀ t ∈ Icc a b, deriv (fun x : ℝ => 1/Real.log x) t ≤ 0 := by
    intro t ht
    rw [(mertens_inv_log_hasDeriv (ha1.trans_le ht.1)).deriv]
    exact neg_nonpos.mpr (div_nonneg (by norm_num)
      (mul_nonneg (by linarith [ht.1]) (sq_nonneg _)))
  have h := support_abel_abs_decreasing primeLogWeight (G := Real.log)
    (δ := 1+(primePowerCorrection m+primePowerTailPotential m)) (ε := -(337/1000))
    (by linarith) hab hf hG (mertens_inv_log_deriv_continuous ha1) hdG
    (div_nonneg (by norm_num) (Real.log_pos ha1).le)
    (div_nonneg (by norm_num) (Real.log_pos (ha1.trans_le hab)).le) hdec
    (fun t ht => by have h := primeLogWeight_cumulative_lower hm (show 1 ≤ t by linarith [ht.1]); linarith)
    (fun t ht => by have h := primeLogWeight_cumulative_upper (ha.trans ht.1); linarith)
  rw [mertens_loglog_integral ha1 hab, ← mertensCenteredHarmonic_sub hab] at h
  convert h using 1
  dsimp [primeLogTailWidth]
  ring

/-- An explicit vanishing oscillation bound, valid for all real endpoints. -/
theorem mertensCenteredHarmonic_oscillation_numeric {a b : ℝ}
    (ha : 36288 ≤ a) (hab : a ≤ b) :
    |mertensCenteredHarmonic b-mertensCenteredHarmonic a| ≤ (151/100)/Real.log a :=
  (mertensCenteredHarmonic_oscillation (m := 47) (by norm_num) ha hab).trans
    (div_le_div_of_nonneg_right primeLogTailWidth47_upper (Real.log_nonneg (by linarith)))

end
end JacobsthalFormal

end MertensSource21

/- JacobsthalFormal.MertensHarmonicConvergenceV224 -/
section MertensSource22

/-! Unconditional convergence of the centered prime harmonic sum. The limit is
named separately from the correction-series constant: equality of those two
constants is a further theorem, and is not silently assumed here. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped Topology
noncomputable section

/-- The explicit oscillation budget tends to zero along all real endpoints. -/
theorem mertensHarmonicBudget_tendsto_zero :
    Tendsto (fun t : ℝ => (151/100)/Real.log t) atTop (𝓝 0) :=
  Real.tendsto_log_atTop.const_div_atTop (151/100)

/-- Cauchy control at infinity, with real rather than just integer indexing. -/
theorem mertensCenteredHarmonic_cauchy : CauchySeq mertensCenteredHarmonic := by
  apply Metric.cauchySeq_iff.mpr
  intro ε hε
  have he : ∀ᶠ t : ℝ in atTop, (151/100)/Real.log t < ε :=
    mertensHarmonicBudget_tendsto_zero.eventually (gt_mem_nhds hε)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop (36288:ℝ)).and he)
  refine ⟨N,?_⟩
  intro a ha b hb
  rw [Real.dist_eq]
  rcases le_total b a with hba | hab
  · exact (mertensCenteredHarmonic_oscillation_numeric (hN b hb).1 hba).trans_lt (hN b hb).2
  · rw [abs_sub_comm]
    exact (mertensCenteredHarmonic_oscillation_numeric (hN a ha).1 hab).trans_lt (hN a ha).2

/-- Elementary Mertens convergence, before identifying the constant. -/
theorem mertensCenteredHarmonic_exists_limit :
    ∃ C : ℝ, Tendsto mertensCenteredHarmonic atTop (𝓝 C) :=
  cauchySeq_tendsto_of_complete mertensCenteredHarmonic_cauchy

/-- The actual harmonic limit, introduced only after proving existence. -/
def mertensHarmonicLimit : ℝ := Classical.choose mertensCenteredHarmonic_exists_limit

theorem mertensCenteredHarmonic_tendsto :
    Tendsto mertensCenteredHarmonic atTop (𝓝 mertensHarmonicLimit) :=
  Classical.choose_spec mertensCenteredHarmonic_exists_limit

theorem mertensHarmonicLimit_unique {C : ℝ}
    (hC : Tendsto mertensCenteredHarmonic atTop (𝓝 C)) : C = mertensHarmonicLimit :=
  tendsto_nhds_unique hC mertensCenteredHarmonic_tendsto

/-- Sending the upper endpoint to infinity preserves the explicit error. -/
theorem mertensHarmonicLimit_error {m : ℕ} (hm : 1 ≤ m) {t : ℝ} (ht : 36288 ≤ t) :
    |mertensCenteredHarmonic t-mertensHarmonicLimit| ≤ primeLogTailWidth m / Real.log t := by
  have h := le_of_tendsto ((mertensCenteredHarmonic_tendsto.sub_const (mertensCenteredHarmonic t)).abs)
    ((eventually_ge_atTop t).mono (fun u hu => mertensCenteredHarmonic_oscillation hm ht hu))
  simpa only [abs_sub_comm] using h

/-- An unconditional O(1/log(t)) bound around the actual harmonic limit. -/
theorem mertensHarmonicLimit_error_numeric {t : ℝ} (ht : 36288 ≤ t) :
    |supportPrimeHarmonic t - (Real.log (Real.log t)+mertensHarmonicLimit)| ≤
      (151/100)/Real.log t := by
  have h := (mertensHarmonicLimit_error (m := 47) (by norm_num) ht).trans
    (div_le_div_of_nonneg_right primeLogTailWidth47_upper (Real.log_nonneg (by linarith)))
  convert h using 1
  dsimp [mertensCenteredHarmonic]
  congr 1
  ring

/-- Centering at any B makes the residual limit explicit. -/
theorem supportPrimeError_tendsto_atTop (B : ℝ) :
    Tendsto (supportPrimeError B) atTop (𝓝 (mertensHarmonicLimit-B)) := by
  convert mertensCenteredHarmonic_tendsto.sub_const B using 1
  funext t
  dsimp [supportPrimeError, mertensCenteredHarmonic]
  ring

/-- The exact identification still needed for the series-defined constant. -/
theorem mertensPrimeConstant_limit_iff :
    Tendsto (supportPrimeError mertensPrimeConstant) atTop (𝓝 0) ↔
      mertensHarmonicLimit = mertensPrimeConstant := by
  constructor
  · intro h
    have he := tendsto_nhds_unique (supportPrimeError_tendsto_atTop mertensPrimeConstant) h
    exact sub_eq_zero.mp he
  · intro h
    simpa only [h, sub_self] using supportPrimeError_tendsto_atTop mertensPrimeConstant

/-- Strict-cutoff endpoints retain the same constant and error coefficient. -/
theorem mertensHarmonicLimit_error_below {u : ℝ} (hu : 36288 < u) :
    |supportPrimeErrorBelow mertensHarmonicLimit u| ≤ (151/100)/Real.log u := by
  apply abs_le.mpr
  constructor
  · apply supportPrimeErrorBelow_lower_div_log (a := 36288) (by linarith) hu
    intro t ht
    exact (abs_le.mp (mertensHarmonicLimit_error_numeric ht.1.le)).1
  · exact (supportPrimeErrorBelow_le_inclusive mertensHarmonicLimit u).trans
      (abs_le.mp (mertensHarmonicLimit_error_numeric hu.le)).2

/-- The strict-cutoff harmonic sum converges to the same limit. -/
theorem mertensCenteredHarmonicBelow_tendsto :
    Tendsto (fun u : ℝ => mertensPrimeHarmonicBelow u - Real.log (Real.log u))
      atTop (𝓝 mertensHarmonicLimit) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : ∀ᶠ t : ℝ in atTop, (151/100)/Real.log t < ε :=
    mertensHarmonicBudget_tendsto_zero.eventually (gt_mem_nhds hε)
  filter_upwards [eventually_gt_atTop (36288:ℝ),he] with u hu hεu
  have h := (mertensHarmonicLimit_error_below hu).trans_lt hεu
  rw [Real.dist_eq]
  convert h using 1
  dsimp [supportPrimeErrorBelow]
  congr 1
  ring

end
end JacobsthalFormal

end MertensSource22

/- JacobsthalFormal.MertensDirichletBoundaryV224 -/
section MertensSource23

/-! Evaluation of the prime Dirichlet sum at the singular boundary s=1.
This fixes the constant for Dirichlet smoothing independently of the harmonic
limit C. Connecting this smoothed limit to C remains a separate Abelian step. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter Set
open scoped BigOperators Topology
noncomputable section

/-- The real zeta series with its simple pole removed tends to Euler's constant. -/
theorem mertensDirichletZeta_regularized_tendsto :
    Tendsto (fun s : ℝ => mertensDirichletZeta s-1/(s-1)) (𝓝[>] 1)
      (𝓝 Real.eulerMascheroniConstant) := by
  have ht := (ZetaAsymptotics.continuousOn_term_tsum.continuousWithinAt
    (show (1:ℝ) ∈ Ici 1 by simp)).mono Ioi_subset_Ici_self
  have hid : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have h := (tendsto_const_nhds (x := (1:ℝ))).sub (hid.mul ht)
  have he : 1-1*ZetaAsymptotics.termTSum 1 = Real.eulerMascheroniConstant := by
    have hsum := ZetaAsymptotics.term_tsum_one.tsum_eq
    change ZetaAsymptotics.termTSum 1 = 1-Real.eulerMascheroniConstant at hsum
    rw [hsum]; ring
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [mertensDirichletZeta_shift hs, ZetaAsymptotics.zeta_limit_aux1 hs]

/-- The residue is one, stated wholly in terms of the real convergent series. -/
theorem mertensDirichletZeta_residue_tendsto :
    Tendsto (fun s : ℝ => (s-1)*mertensDirichletZeta s) (𝓝[>] 1) (𝓝 1) := by
  have hid : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    have hi : Tendsto (fun s : ℝ => s) (𝓝[>] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hi.sub_const (1:ℝ)
  have h := (hid.mul mertensDirichletZeta_regularized_tendsto).add_const 1
  simp only [zero_mul, zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hn : s-1 ≠ 0 := by exact ne_of_gt (sub_pos.mpr hs)
  field_simp
  ring

/-- The logarithmic zeta singularity has zero constant term. -/
theorem mertensDirichletZeta_log_tendsto :
    Tendsto (fun s : ℝ => Real.log (mertensDirichletZeta s)+Real.log (s-1))
      (𝓝[>] 1) (𝓝 0) := by
  have h := (Real.continuousAt_log one_ne_zero).tendsto.comp
    mertensDirichletZeta_residue_tendsto
  simp only [Real.log_one] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  dsimp only [Function.comp_def]
  rw [Real.log_mul (ne_of_gt (sub_pos.mpr hs)) (mertensDirichletZeta_pos hs).ne']
  ring

/-- Independent evaluation of the constant in the prime Dirichlet asymptotic. -/
theorem mertensPrimeDirichlet_boundary :
    Tendsto (fun s : ℝ => mertensPrimeDirichletSum s+Real.log (s-1)) (𝓝[>] 1)
      (𝓝 (mertensPrimeConstant-Real.eulerMascheroniConstant)) := by
  have h := mertensDirichletZeta_log_tendsto.sub mertensDirichletCorrection_tsum_tendsto_one
  have he : (0:ℝ)-(Real.eulerMascheroniConstant-mertensPrimeConstant) =
      mertensPrimeConstant-Real.eulerMascheroniConstant := by ring
  rw [he] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [mertensDirichletZeta_log hs]
  ring

/-- Equivalent positive-parameter form, convenient for a Laplace/Abel argument. -/
theorem mertensPrimeDirichlet_boundary_zero :
    Tendsto (fun ε : ℝ => mertensPrimeDirichletSum (1+ε)+Real.log ε) (𝓝[>] 0)
      (𝓝 (mertensPrimeConstant-Real.eulerMascheroniConstant)) := by
  have ht : Tendsto (fun ε : ℝ => 1+ε) (𝓝[>] 0) (𝓝[>] 1) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have hi : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using hi.const_add (1:ℝ)
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      change 1 < 1+ε
      change 0 < ε at hε
      linarith
  simpa only [Function.comp_def, add_sub_cancel_left] using mertensPrimeDirichlet_boundary.comp ht

/-- The exact remaining Abelian comparison, stated as an equivalence.
Neither side of this equivalence is asserted here. -/
theorem mertensPrimeDirichlet_harmonic_limit_iff :
    Tendsto (fun ε : ℝ => mertensPrimeDirichletSum (1+ε)+Real.log ε) (𝓝[>] 0)
      (𝓝 (mertensHarmonicLimit-Real.eulerMascheroniConstant)) ↔
        mertensHarmonicLimit = mertensPrimeConstant := by
  constructor
  · intro h
    have he := tendsto_nhds_unique h mertensPrimeDirichlet_boundary_zero
    linarith
  · intro h
    simpa only [h] using mertensPrimeDirichlet_boundary_zero

end
end JacobsthalFormal

end MertensSource23

/- JacobsthalFormal.MertensLaplaceKernelsV224 -/
section MertensSource24

/-! The exponential kernels and their exact logarithmic moment. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set Filter
open scoped Topology
noncomputable section

theorem mertens_exp_neg_integrable (a : ℝ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x)) (Ioi a) := by
  simpa only [neg_one_mul] using exp_neg_integrableOn_Ioi a (by norm_num : (0:ℝ)<1)

/-- The logarithmic moment is evaluated from the proved Gamma derivative. -/
theorem mertens_log_exp_integral :
    (∫ x : ℝ in Ioi 0, Real.log x * Real.exp (-x)) = -Real.eulerMascheroniConstant := by
  have he : Complex.Gamma =ᶠ[𝓝 (1:ℂ)] Complex.GammaIntegral := by
    filter_upwards [(Complex.continuous_re.tendsto 1).eventually
      (lt_mem_nhds (by norm_num : (0:ℝ)<(1:ℂ).re))] with s hs
    exact Complex.Gamma_eq_integral hs
  have hd := (Complex.hasDerivAt_GammaIntegral (by norm_num : (0:ℝ)<(1:ℂ).re)).congr_of_eventuallyEq he
  have hv := hd.unique Complex.hasDerivAt_Gamma_one
  simp only [sub_self, Complex.cpow_zero, one_mul] at hv
  simp_rw [← Complex.ofReal_mul] at hv
  have hi : (∫ t : ℝ in Ioi 0, ((Real.log t * Real.exp (-t) : ℝ) : ℂ)) =
      ((∫ t : ℝ in Ioi 0, Real.log t * Real.exp (-t) : ℝ) : ℂ) := integral_ofReal
  rw [hi] at hv
  exact_mod_cast hv

theorem mertens_log_exp_integrable :
    IntegrableOn (fun x : ℝ => Real.log x * Real.exp (-x)) (Ioi 0) := by
  by_contra h
  have hz := integral_undef h
  rw [mertens_log_exp_integral] at hz
  linarith [Real.one_half_lt_eulerMascheroniConstant]

/-- A reusable integrable majorant for the small-x logarithmic singularity. -/
theorem mertens_laplace_majorant_integrable (K : ℝ) :
    IntegrableOn (fun x : ℝ => (K+|Real.log x|)*Real.exp (-x)) (Ioi 0) := by
  have h := ((mertens_exp_neg_integrable 0).const_mul K).add mertens_log_exp_integrable.norm
  unfold IntegrableOn
  convert h using 1
  funext x
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), add_mul]

end
end JacobsthalFormal

end MertensSource24

/- JacobsthalFormal.MertensLaplaceIdentityV224 -/
section MertensSource25

/-! An exact exponential integral representation of the prime Dirichlet sum.
The strict harmonic cutoff matches the open exponential tails pointwise. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section

def mertensPrimeLaplaceTerm (ε : ℝ) (p : ℕ) (x : ℝ) : ℝ :=
  (Ioi (ε*Real.log p)).indicator (fun x => supportPrimeReciprocal p*Real.exp (-x)) x

theorem mertensPrimeLaplaceTerm_nonneg (ε : ℝ) (p : ℕ) (x : ℝ) :
    0 ≤ mertensPrimeLaplaceTerm ε p x := by
  unfold mertensPrimeLaplaceTerm
  apply Set.indicator_nonneg
  intro y _
  unfold supportPrimeReciprocal
  split_ifs <;> positivity

theorem mertensPrimeLaplaceTerm_integrable (ε : ℝ) (p : ℕ) :
    IntegrableOn (mertensPrimeLaplaceTerm ε p) (Ioi 0) :=
  ((mertens_exp_neg_integrable 0).const_mul (supportPrimeReciprocal p)).indicator measurableSet_Ioi

theorem mertensPrimeLaplaceTerm_integral {ε : ℝ} (hε : 0 < ε) (p : ℕ) :
    (∫ x : ℝ in Ioi 0, mertensPrimeLaplaceTerm ε p x) =
      mertensPrimeDirichletTerm (1+ε) p := by
  by_cases hp : p.Prime
  · have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
    have hp1 : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have ha : 0 ≤ ε*Real.log p := mul_nonneg hε.le (Real.log_pos hp1).le
    have he : Ioi (0:ℝ) ∩ Ioi (ε*Real.log p) = Ioi (ε*Real.log p) :=
      inter_eq_right.mpr (Ioi_subset_Ioi ha)
    simp only [mertensPrimeLaplaceTerm, setIntegral_indicator measurableSet_Ioi, he,
      MeasureTheory.integral_const_mul, integral_exp_neg_Ioi, supportPrimeReciprocal,
      mertensPrimeDirichletTerm, if_pos hp]
    have hpow : Real.exp (-(ε*Real.log p)) = (p:ℝ)^(-ε) := by
      rw [Real.rpow_def_of_pos hp0]
      congr 1
      ring
    rw [hpow, one_div, ← Real.rpow_neg_one, ← Real.rpow_add hp0]
    congr 1
    ring
  · simp [mertensPrimeLaplaceTerm, supportPrimeReciprocal, mertensPrimeDirichletTerm, hp]

private theorem threshold_iff {ε : ℝ} (hε : 0 < ε) {p : ℕ} (hp : p.Prime) (x : ℝ) :
    ε*Real.log p < x ↔ (p:ℝ) < Real.exp (x/ε) := by
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  rw [← Real.log_lt_iff_lt_exp hp0, lt_div_iff₀ hε, mul_comm]

/-- There are only finitely many nonzero prime tails at any fixed x. -/
theorem mertensPrimeLaplaceTerm_tsum {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    (∑' p, mertensPrimeLaplaceTerm ε p x) =
      mertensPrimeHarmonicBelow (Real.exp (x/ε))*Real.exp (-x) := by
  let N := Nat.ceil (Real.exp (x/ε))
  have hzero : ∀ p ∉ Finset.range N, mertensPrimeLaplaceTerm ε p x = 0 := by
    intro p hp
    by_cases hprime : p.Prime
    · have hn : ¬ (p:ℝ) < Real.exp (x/ε) := by
        simpa only [Finset.mem_range, N, Nat.lt_ceil] using hp
      have ht : x ∉ Ioi (ε*Real.log p) := by
        simpa only [mem_Ioi, threshold_iff hε hprime x] using hn
      exact Set.indicator_of_notMem ht _
    · simp [mertensPrimeLaplaceTerm, supportPrimeReciprocal, hprime]
  rw [tsum_eq_sum hzero]
  unfold mertensPrimeHarmonicBelow mertensPrimeHarmonicPrefix
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  by_cases hprime : p.Prime
  · have ht : x ∈ Ioi (ε*Real.log p) := by
      rw [mem_Ioi, threshold_iff hε hprime x]
      exact Nat.lt_ceil.mp (Finset.mem_range.mp hp)
    exact Set.indicator_of_mem ht _
  · simp [mertensPrimeLaplaceTerm, supportPrimeReciprocal, hprime]

/-- Actual prime Dirichlet sum as the integral of the actual strict harmonic sum. -/
theorem mertensPrimeDirichlet_laplace_identity {ε : ℝ} (hε : 0 < ε) :
    mertensPrimeDirichletSum (1+ε) =
      ∫ x : ℝ in Ioi 0, mertensPrimeHarmonicBelow (Real.exp (x/ε))*Real.exp (-x) := by
  have hs : Summable (fun p => ∫ x : ℝ in Ioi 0, ‖mertensPrimeLaplaceTerm ε p x‖) := by
    simp_rw [Real.norm_eq_abs, abs_of_nonneg (mertensPrimeLaplaceTerm_nonneg _ _ _),
      mertensPrimeLaplaceTerm_integral hε]
    exact mertensPrimeDirichletTerm_summable (by linarith)
  have h := integral_tsum_of_summable_integral_norm (mertensPrimeLaplaceTerm_integrable ε) hs
  simpa only [mertensPrimeLaplaceTerm_integral hε, mertensPrimeLaplaceTerm_tsum hε,
    mertensPrimeDirichletSum] using h

theorem mertensPrimeHarmonicBelow_measurable : Measurable mertensPrimeHarmonicBelow :=
  (measurable_of_countable mertensPrimeHarmonicPrefix).comp Nat.measurable_ceil

end
end JacobsthalFormal

end MertensSource25

/- JacobsthalFormal.MertensLaplaceDominationV224 -/
section MertensSource26

/-! Uniform integrable control for the Abelian comparison. The large constant
below is only an analytic majorant: no finite certificate range is enlarged. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section

theorem mertensPrimeHarmonicBelow_nonneg (u : ℝ) : 0 ≤ mertensPrimeHarmonicBelow u := by
  unfold mertensPrimeHarmonicBelow mertensPrimeHarmonicPrefix
  apply Finset.sum_nonneg
  intro p _
  unfold supportPrimeReciprocal
  split_ifs <;> positivity

theorem mertensPrimeHarmonicBelow_monotone : Monotone mertensPrimeHarmonicBelow := by
  intro a b hab
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.ceil_le_ceil hab))
  intro p _ _
  unfold supportPrimeReciprocal
  split_ifs <;> positivity

def mertensLaplaceError (ε x : ℝ) : ℝ :=
  mertensPrimeHarmonicBelow (Real.exp (x/ε))-Real.log (x/ε)-mertensHarmonicLimit

def mertensLaplaceMajorantConstant : ℝ :=
  mertensPrimeHarmonicBelow (Real.exp 36288)+|mertensHarmonicLimit|+|Real.log 36288|+2

/-- A single logarithmic majorant works for every 0<epsilon<=1 and x>0. -/
theorem mertensLaplaceError_bound {ε x : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (hx : 0 < x) :
    |mertensLaplaceError ε x| ≤ mertensLaplaceMajorantConstant+|Real.log x| := by
  have hy : 0 < x/ε := div_pos hx hε
  have hM := mertensPrimeHarmonicBelow_nonneg (Real.exp 36288)
  have hC := abs_nonneg mertensHarmonicLimit
  have hL := abs_nonneg (Real.log (36288:ℝ))
  have hX := abs_nonneg (Real.log x)
  by_cases ht : 36288 ≤ x/ε
  · have hu : 36288 < Real.exp (x/ε) := by
      have h := Real.add_one_le_exp (x/ε)
      linarith
    have h := mertensHarmonicLimit_error_below hu
    dsimp [supportPrimeErrorBelow] at h
    simp only [Real.log_exp] at h
    have hb : (151/100:ℝ)/(x/ε) ≤ 2 := (div_le_iff₀ hy).mpr (by linarith)
    have he : mertensLaplaceError ε x =
        mertensPrimeHarmonicBelow (Real.exp (x/ε))-(Real.log (x/ε)+mertensHarmonicLimit) := by
      unfold mertensLaplaceError
      ring
    rw [he]
    exact (h.trans hb).trans (by dsimp [mertensLaplaceMajorantConstant]; linarith)
  · have hA := mertensPrimeHarmonicBelow_monotone (Real.exp_le_exp.mpr (le_of_not_ge ht))
    have hA0 := mertensPrimeHarmonicBelow_nonneg (Real.exp (x/ε))
    have hxy : x ≤ x/ε := (le_div_iff₀ hε).mpr (by nlinarith)
    have hlogL := Real.log_le_log hx hxy
    have hlogU := Real.log_le_log hy (le_of_not_ge ht)
    have hcL := neg_abs_le mertensHarmonicLimit
    have hcU := le_abs_self mertensHarmonicLimit
    have hxL := neg_abs_le (Real.log x)
    have hlU := le_abs_self (Real.log (36288:ℝ))
    apply abs_le.mpr
    dsimp [mertensLaplaceError, mertensLaplaceMajorantConstant]
    constructor <;> linarith

theorem mertensLaplaceError_measurable (ε : ℝ) : Measurable (mertensLaplaceError ε) := by
  have hd : Measurable (fun x : ℝ => x/ε) := measurable_id.div_const ε
  exact ((mertensPrimeHarmonicBelow_measurable.comp (Real.measurable_exp.comp hd)).sub
    (Real.measurable_log.comp hd)).sub measurable_const

theorem mertensLaplaceError_integrable {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    IntegrableOn (fun x : ℝ => mertensLaplaceError ε x*Real.exp (-x)) (Ioi 0) := by
  apply (mertens_laplace_majorant_integrable mertensLaplaceMajorantConstant).mono'
    ((mertensLaplaceError_measurable ε).mul (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
  change ‖mertensLaplaceError ε x*Real.exp (-x)‖ ≤ _
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_right (mertensLaplaceError_bound hε hε1 hx) (Real.exp_pos _).le

/-- For each positive x, the sampled harmonic error vanishes at epsilon=0+. -/
theorem mertensLaplaceError_tendsto {x : ℝ} (hx : 0 < x) :
    Tendsto (fun ε : ℝ => mertensLaplaceError ε x) (𝓝[>] 0) (𝓝 0) := by
  have hy : Tendsto (fun ε : ℝ => x/ε) (𝓝[>] 0) atTop := by
    simpa only [div_eq_mul_inv] using tendsto_inv_nhdsGT_zero.const_mul_atTop hx
  have hu := Real.tendsto_exp_atTop.comp hy
  have h := (mertensCenteredHarmonicBelow_tendsto.comp hu).sub_const mertensHarmonicLimit
  simpa only [Function.comp_def, mertensLaplaceError, Real.log_exp, sub_self] using h

/-- Dominated convergence justifies the Abelian error limit. -/
theorem mertensLaplaceError_integral_tendsto :
    Tendsto (fun ε : ℝ => ∫ x : ℝ in Ioi 0, mertensLaplaceError ε x*Real.exp (-x))
      (𝓝[>] 0) (𝓝 0) := by
  have hmeas : ∀ ε : ℝ, AEStronglyMeasurable
      (fun x => mertensLaplaceError ε x*Real.exp (-x)) (volume.restrict (Ioi 0)) := by
    intro ε
    exact ((mertensLaplaceError_measurable ε).mul
      (Real.measurable_exp.comp measurable_neg)).aestronglyMeasurable
  have hbound : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      ‖mertensLaplaceError ε x*Real.exp (-x)‖ ≤
        (mertensLaplaceMajorantConstant+|Real.log x|)*Real.exp (-x) := by
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with ε hε hε1
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_right (mertensLaplaceError_bound hε (le_of_lt hε1) hx)
      (Real.exp_pos _).le
  have hlim : ∀ᵐ x ∂(volume.restrict (Ioi 0)),
      Tendsto (fun ε : ℝ => mertensLaplaceError ε x*Real.exp (-x)) (𝓝[>] 0) (𝓝 (0:ℝ)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    simpa only [zero_mul] using (mertensLaplaceError_tendsto hx).mul_const (Real.exp (-x))
  simpa only [integral_zero] using tendsto_integral_filter_of_dominated_convergence
    (fun x : ℝ => (mertensLaplaceMajorantConstant+|Real.log x|)*Real.exp (-x))
    (Eventually.of_forall hmeas) hbound
    (mertens_laplace_majorant_integrable mertensLaplaceMajorantConstant) hlim

end
end JacobsthalFormal

end MertensSource26

/- JacobsthalFormal.MertensProductConvergenceV224 -/
section MertensSource27

/-! Consequences for the actual Euler product. Its limit coefficient is stated
with the still-unidentified difference C-B visible. The classical coefficient
exp(gamma) is not asserted without proving C=B. -/
set_option autoImplicit false
namespace JacobsthalFormal
open Filter
open scoped Topology
noncomputable section

/-- The entire uncomputed correction tail vanishes at real cutoffs. -/
theorem mertensPrimeCorrectionTail_tendsto_zero :
    Tendsto (fun u : ℝ => mertensPrimeCorrectionTail ⌈u⌉₊) atTop (𝓝 0) := by
  have hbudget : Tendsto (fun u : ℝ => 1/u) atTop (𝓝 0) :=
    tendsto_id.const_div_atTop (1:ℝ)
  apply squeeze_zero'
    ((eventually_ge_atTop (2:ℝ)).mono (fun u hu => (mertensPrimeCorrectionTail_real hu).1))
    ((eventually_ge_atTop (2:ℝ)).mono (fun u hu => ?_))
    hbudget
  exact (mertensPrimeCorrectionTail_real hu).2.trans
    (one_div_le_one_div_of_le (by linarith) (by linarith))

/-- The normalized logarithmic product has a limit with its coefficient explicit. -/
theorem mertensPrime_log_normalized_tendsto :
    Tendsto (fun u : ℝ => Real.log (mertensPrimeEulerBelow u)-Real.log (Real.log u))
      atTop (𝓝 (mertensHarmonicLimit + Real.eulerMascheroniConstant - mertensPrimeConstant)) := by
  have h := ((mertensCenteredHarmonicBelow_tendsto.add_const Real.eulerMascheroniConstant).sub_const
    mertensPrimeConstant).sub mertensPrimeCorrectionTail_tendsto_zero
  convert h using 1
  · funext u
    have he := mertensPrime_error_identity u
    dsimp [mertensPrimeErrorBelow] at he
    linarith
  · ring

/-- This is the actual finite Euler product, divided by log of its cutoff. -/
theorem mertensPrime_normalized_product_tendsto :
    Tendsto (fun u : ℝ => mertensPrimeEulerBelow u / Real.log u) atTop
      (𝓝 (Real.exp (mertensHarmonicLimit + Real.eulerMascheroniConstant - mertensPrimeConstant))) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp mertensPrime_log_normalized_tendsto
  apply h.congr'
  filter_upwards [eventually_ge_atTop (2:ℝ)] with u hu
  dsimp only [Function.comp_def]
  rw [Real.exp_sub, Real.exp_log (show 0 < mertensPrimeEulerBelow u from mertensPrimeEulerPrefix_pos ⌈u⌉₊),
    Real.exp_log (Real.log_pos (by linarith))]

/-- A quantitative form retaining the complete correction-tail cost. -/
theorem mertensPrime_log_normalized_error {u : ℝ} (hu : 36288 < u) :
    |(Real.log (mertensPrimeEulerBelow u)-Real.log (Real.log u)) -
      (mertensHarmonicLimit+Real.eulerMascheroniConstant-mertensPrimeConstant)| ≤
        (151/100)/Real.log u + 1/(2*(u-1)) := by
  have hH := abs_le.mp (mertensHarmonicLimit_error_below hu)
  have hT := mertensPrimeCorrectionTail_real (show 2 ≤ u by linarith)
  have he := mertensPrime_error_identity u
  dsimp [supportPrimeErrorBelow, mertensPrimeErrorBelow] at hH he
  apply abs_le.mpr
  constructor <;> linarith

/-- Exact remaining normalization theorem, equivalent to the constant identification. -/
theorem mertensPrime_normalization_iff_constant :
    Tendsto (fun u : ℝ => mertensPrimeEulerBelow u / Real.log u) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant)) ↔
        mertensHarmonicLimit = mertensPrimeConstant := by
  constructor
  · intro h
    have he := Real.exp_injective (tendsto_nhds_unique mertensPrime_normalized_product_tendsto h)
    linarith
  · intro h
    have he : mertensHarmonicLimit+Real.eulerMascheroniConstant-mertensPrimeConstant =
        Real.eulerMascheroniConstant := by rw [h]; ring
    simpa only [he] using mertensPrime_normalized_product_tendsto

end
end JacobsthalFormal

end MertensSource27

/- JacobsthalFormal.MertensConstantIdentificationV224 -/
section MertensSource28

/-! Identification of the actual harmonic limit with the correction-series
constant. The two evaluations of the Dirichlet boundary are independent. -/
set_option autoImplicit false
namespace JacobsthalFormal
open MeasureTheory Set Filter
open scoped BigOperators Topology
noncomputable section

/-- Exact decomposition into the limiting constant and an integrable error. -/
theorem mertensPrimeDirichlet_laplace_centered {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    mertensPrimeDirichletSum (1+ε)+Real.log ε =
      (∫ x : ℝ in Ioi 0, mertensLaplaceError ε x*Real.exp (-x)) +
        (mertensHarmonicLimit-Real.eulerMascheroniConstant) := by
  have herr := mertensLaplaceError_integrable hε hε1
  have hc := (mertens_exp_neg_integrable 0).const_mul (mertensHarmonicLimit-Real.log ε)
  have he : (fun x : ℝ => mertensPrimeHarmonicBelow (Real.exp (x/ε))*Real.exp (-x)) =ᵐ[
      volume.restrict (Ioi 0)] (fun x => mertensLaplaceError ε x*Real.exp (-x) +
      Real.log x*Real.exp (-x) + (mertensHarmonicLimit-Real.log ε)*Real.exp (-x)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx0 : x ≠ 0 := ne_of_gt hx
    dsimp [mertensLaplaceError]
    rw [Real.log_div hx0 hε.ne']
    ring
  have hi := integral_congr_ae he
  have hsum : IntegrableOn (fun x : ℝ => mertensLaplaceError ε x*Real.exp (-x) +
      Real.log x*Real.exp (-x)) (Ioi 0) := herr.add mertens_log_exp_integrable
  rw [integral_add hsum hc,
    integral_add herr mertens_log_exp_integrable,
    MeasureTheory.integral_const_mul, integral_exp_neg_Ioi_zero, mertens_log_exp_integral,
    ← mertensPrimeDirichlet_laplace_identity hε] at hi
  linarith

/-- Abelian comparison: the harmonic limit fixes the smoothed constant. -/
theorem mertensPrimeDirichlet_boundary_from_harmonic :
    Tendsto (fun ε : ℝ => mertensPrimeDirichletSum (1+ε)+Real.log ε) (𝓝[>] 0)
      (𝓝 (mertensHarmonicLimit-Real.eulerMascheroniConstant)) := by
  have h := mertensLaplaceError_integral_tendsto.add_const
    (mertensHarmonicLimit-Real.eulerMascheroniConstant)
  simp only [zero_add] at h
  apply h.congr'
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with ε hε hε1
  exact (mertensPrimeDirichlet_laplace_centered hε (le_of_lt hε1)).symm

/-- The independently defined constants are equal. No asymptotic is assumed. -/
theorem mertensHarmonicLimit_eq_primeConstant :
    mertensHarmonicLimit = mertensPrimeConstant :=
  mertensPrimeDirichlet_harmonic_limit_iff.mp mertensPrimeDirichlet_boundary_from_harmonic

/-- Inclusive prime harmonic asymptotic for the exact series-defined B. -/
theorem mertensPrimeConstant_harmonic_tendsto :
    Tendsto (fun t : ℝ => supportPrimeHarmonic t-Real.log (Real.log t)) atTop
      (𝓝 mertensPrimeConstant) := by
  change Tendsto mertensCenteredHarmonic atTop (𝓝 mertensPrimeConstant)
  rw [← mertensHarmonicLimit_eq_primeConstant]
  exact mertensCenteredHarmonic_tendsto

theorem mertensPrimeConstant_harmonic_error_tendsto :
    Tendsto (supportPrimeError mertensPrimeConstant) atTop (𝓝 0) :=
  mertensPrimeConstant_limit_iff.mpr mertensHarmonicLimit_eq_primeConstant

/-- The explicit error estimate now has the canonical center B. -/
theorem mertensPrimeConstant_harmonic_error_numeric {t : ℝ} (ht : 36288 ≤ t) :
    |supportPrimeHarmonic t-(Real.log (Real.log t)+mertensPrimeConstant)| ≤
      (151/100)/Real.log t := by
  simpa only [mertensHarmonicLimit_eq_primeConstant] using mertensHarmonicLimit_error_numeric ht

theorem mertensPrimeConstant_harmonic_error_below {u : ℝ} (hu : 36288 < u) :
    |supportPrimeErrorBelow mertensPrimeConstant u| ≤ (151/100)/Real.log u := by
  simpa only [mertensHarmonicLimit_eq_primeConstant] using mertensHarmonicLimit_error_below hu

/-- Classical Mertens normalization for the actual strict Euler product. -/
theorem mertensPrime_classical_product_tendsto :
    Tendsto (fun u : ℝ => mertensPrimeEulerBelow u/Real.log u) atTop
      (𝓝 (Real.exp Real.eulerMascheroniConstant)) :=
  mertensPrime_normalization_iff_constant.mpr mertensHarmonicLimit_eq_primeConstant

theorem mertensPrime_classical_log_product_tendsto :
    Tendsto (fun u : ℝ => Real.log (mertensPrimeEulerBelow u)-Real.log (Real.log u))
      atTop (𝓝 Real.eulerMascheroniConstant) := by
  simpa only [mertensHarmonicLimit_eq_primeConstant, add_sub_cancel_left] using
    mertensPrime_log_normalized_tendsto

/-- A coarse explicit global tail bound; the sharper RS/BJS rates are separate. -/
theorem mertensPrime_classical_log_product_error {u : ℝ} (hu : 36288 < u) :
    |Real.log (mertensPrimeEulerBelow u)-Real.log (Real.log u)-Real.eulerMascheroniConstant| ≤
      (151/100)/Real.log u + 1/(2*(u-1)) := by
  simpa only [mertensHarmonicLimit_eq_primeConstant, add_sub_cancel_left] using
    mertensPrime_log_normalized_error hu

end
end JacobsthalFormal

end MertensSource28

/- ProductTail -/
section MertensSource29

namespace ExplicitMertensDag.CoarseTail

open FiniteArithmetic JacobsthalFormal

private theorem eulerBelow_nat_succ (N : ℕ) :
    mertensPrimeEulerBelow ((N + 1 : ℕ) : ℝ) = (primeProduct (N + 1))⁻¹ := by
  rw [mertensPrimeEulerBelow_eq, prefix_eq_locked, ← Finset.prod_inv_distrib]
  congr 1
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Nat.ceil_natCast, Finset.mem_Icc, Nat.cast_lt]
  exact ⟨fun ⟨_, hp, hlt⟩ => ⟨⟨hp.two_le, by omega⟩, hp⟩,
    fun ⟨⟨_, hle⟩, hp⟩ => ⟨by omega, hp, by omega⟩⟩

/-- The exact product inequality above the archived coarse log-error
cutoff, using the inclusive prime product at the integer endpoint. -/
theorem product_tail (N : ℕ) (hN : 36288 ≤ N) :
    |primeProduct (N + 1) - Real.exp (-Real.eulerMascheroniConstant)/Real.log N| ≤ 1/(Real.log N)^2 := by
  let x : ℝ := N
  let u : ℝ := ((N + 1 : ℕ) : ℝ)
  let L := Real.log x
  let M := Real.log u
  have hx : (36288 : ℝ) ≤ x := by
    dsimp [x]
    exact_mod_cast hN
  have hx0 : 0 < x := by linarith
  have hue : u = x + 1 := by simp [u, x]
  have hxu : x ≤ u := by linarith
  have hu : (36288 : ℝ) < u := by linarith
  have hL : 10 ≤ L := by
    apply (Real.le_log_iff_exp_le hx0).mpr
    calc
      Real.exp 10 = (Real.exp 1)^10 := by rw [← Real.exp_nat_mul]; norm_num
      _ ≤ (11/4 : ℝ)^10 := by
        gcongr
        linarith only [Real.exp_one_lt_d9]
      _ ≤ x := by linarith only [hx]
  have hLp : 0 < L := by linarith
  have hLM : L ≤ M := Real.log_le_log hx0 hxu
  have hMp : 0 < M := hLp.trans_le hLM
  have hLupper : L ≤ x/500 := by
    have hlog : L = Real.log (x/1024) + 10*Real.log 2 := by
      dsimp [L]
      rw [Real.log_div hx0.ne' (by norm_num), show (1024 : ℝ) = 2^10 by norm_num, Real.log_pow]
      ring
    have hlog' := Real.log_le_sub_one_of_pos (show 0 < x/1024 by positivity)
    linarith only [hlog, hlog', Real.log_two_lt_d9, hx]
  have hML : M - L ≤ 1/x := by
    dsimp [M, L]
    rw [← Real.log_div (by linarith : u ≠ 0) hx0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos (hx0.trans_le hxu) hx0)
    convert h using 1
    rw [hue]
    field_simp
    ring
  have hLL : Real.log M - Real.log L ≤ 1/(x*L) := by
    rw [← Real.log_div hMp.ne' hLp.ne']
    refine (Real.log_le_sub_one_of_pos (div_pos hMp hLp)).trans ?_
    rw [show M/L - 1 = (M-L)/L by field_simp]
    convert div_le_div_of_nonneg_right hML hLp.le using 1
    ring
  have hshift : |Real.log L - Real.log M| ≤ (1/1000)/L := by
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hLp hLM))]
    refine hLL.trans ?_
    have hR : 1/x ≤ (1/1000 : ℝ) := by
      apply (div_le_iff₀ hx0).mpr
      linarith
    convert div_le_div_of_nonneg_right hR hLp.le using 1
    ring
  have htail : 1/(2*x) ≤ (1/1000)/L := by
    apply (div_le_div_iff₀ (mul_pos (by norm_num) hx0) hLp).mpr
    linarith
  have hraw := mertensPrime_classical_log_product_error hu
  change |Real.log (mertensPrimeEulerBelow u) - Real.log M - Real.eulerMascheroniConstant|
    ≤ (151/100)/M + 1/(2*(u-1)) at hraw
  rw [show mertensPrimeEulerBelow u = (primeProduct (N+1))⁻¹ from eulerBelow_nat_succ N,
    Real.log_inv, show u - 1 = x by linarith] at hraw
  set P := primeProduct (N + 1)
  have habs : |Real.log P + Real.eulerMascheroniConstant + Real.log M|
      ≤ (151/100)/M + 1/(2*x) := by
    convert hraw using 1
    rw [← abs_neg]
    congr 1
    ring
  apply perturbation L P hL (prefix_pos _)
  calc
    _ = |(Real.log P + Real.eulerMascheroniConstant + Real.log M) +
        (Real.log L - Real.log M)| := by congr 1 <;> ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ ((151/100)/M + 1/(2*x)) + (1/1000)/L := add_le_add habs hshift
    _ ≤ ((151/100)/L + (1/1000)/L) + (1/1000)/L := by
      exact add_le_add
        (add_le_add (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 151/100) hLp hLM) htail)
        le_rfl
    _ = _ := by ring

#print axioms product_tail

end ExplicitMertensDag.CoarseTail

end MertensSource29

/- FiniteProductIntervals -/
section MertensSource30

namespace ExplicitMertensDag.FiniteArithmetic

open CoarseTail

def ProductBoundAt (n : ℕ) : Prop :=
  |primeProduct (n + 1) - Real.exp (-Real.eulerMascheroniConstant)/Real.log n| ≤ 1/(Real.log n)^2

/-- The product is antitone and the logarithm is monotone. Endpoint
certificates therefore suffice for each entire interval. -/
theorem interval_product_bound {a b : ℕ} {loP hiP loL hiL : ℝ}
    (ha2 : 2 ≤ a) (hp0 : 0 ≤ loP) (hl0 : 0 ≤ loL)
    (hpLo : loP ≤ primeProduct (b + 1)) (hpHi : primeProduct (a + 1) ≤ hiP)
    (hlLo : loL ≤ Real.log a) (hlHi : Real.log b ≤ hiL)
    (hupper : hiP * hiL^2 - (11/20) * loL ≤ 1)
    (hlower : (4/7) * hiL - loP * loL^2 ≤ 1) :
    ∀ n, a ≤ n → n ≤ b → ProductBoundAt n := by
  intro n hna hnb
  let logN := Real.log (n : ℝ)
  let prodN := primeProduct (n + 1)
  let G := Real.exp (-Real.eulerMascheroniConstant)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by omega)
  have hn0 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hL : 0 < logN := Real.log_pos hn0
  have hP : 0 ≤ prodN := (prefix_pos _).le
  have hpLo' : loP ≤ prodN := hpLo.trans (prefix_antitone (by omega))
  have hpHi' : prodN ≤ hiP := (prefix_antitone (by omega)).trans hpHi
  have hiP0 : 0 ≤ hiP := hP.trans hpHi'
  have hlLo' : loL ≤ logN := hlLo.trans (Real.log_le_log ha0 (by exact_mod_cast hna))
  have hlHi' : logN ≤ hiL :=
    (Real.log_le_log (by linarith) (by exact_mod_cast hnb)).trans hlHi
  have hG : 0 ≤ G := (Real.exp_pos _).le
  have hupperP : prodN * logN^2 ≤ hiP * hiL^2 := by gcongr
  have hlowerP : loP * loL^2 ≤ prodN * logN^2 := by gcongr
  have hupperG : G * logN ≤ (4/7 : ℝ) * hiL := by
    gcongr
    exact normalized_constant_upper
  have hlowerG : (11/20 : ℝ) * loL ≤ G * logN := by
    gcongr
    exact normalized_constant_lower
  change |prodN - G/logN| ≤ 1/logN^2
  apply (le_div_iff₀ (pow_pos hL 2)).mpr
  rw [← abs_of_nonneg (sq_nonneg logN), ← abs_mul,
    show (prodN - G/logN) * logN^2 = prodN * logN^2 - G * logN by field_simp,
    abs_le]
  constructor <;> linarith only [hupper, hlower, hupperP, hlowerP, hupperG, hlowerG]

theorem extend {a b : ℕ}
    (old : ∀ n, 2 ≤ n → n ≤ a → ProductBoundAt n)
    (new : ∀ n, a ≤ n → n ≤ b → ProductBoundAt n) :
    ∀ n, 2 ≤ n → n ≤ b → ProductBoundAt n := by
  intro n hn hn'
  by_cases he : n ≤ a
  · exact old n hn he
  · exact new n (by omega) hn'

#print axioms interval_product_bound

end ExplicitMertensDag.FiniteArithmetic

end MertensSource30

/- FiniteProductCertificates -/
section MertensSource31

namespace ExplicitMertensDag.FiniteArithmetic

set_option maxRecDepth 4096 in
private theorem checkpoint_3 : Certified 3 (500000000, 500000000) :=
  next_checkpoint (start := 0) (fuel := 3) (before := (1000000000, 1000000000))
    (by decide) initial (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4 : Certified 4 (333333333, 333333334) :=
  next_checkpoint (start := 3) (fuel := 1) (before := (500000000, 500000000))
    (by decide) checkpoint_3 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_5 : Certified 5 (333333333, 333333334) :=
  next_checkpoint (start := 4) (fuel := 1) (before := (333333333, 333333334))
    (by decide) checkpoint_4 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_6 : Certified 6 (266666666, 266666668) :=
  next_checkpoint (start := 5) (fuel := 1) (before := (333333333, 333333334))
    (by decide) checkpoint_5 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_7 : Certified 7 (266666666, 266666668) :=
  next_checkpoint (start := 6) (fuel := 1) (before := (266666666, 266666668))
    (by decide) checkpoint_6 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_8 : Certified 8 (228571428, 228571430) :=
  next_checkpoint (start := 7) (fuel := 1) (before := (266666666, 266666668))
    (by decide) checkpoint_7 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9 : Certified 9 (228571428, 228571430) :=
  next_checkpoint (start := 8) (fuel := 1) (before := (228571428, 228571430))
    (by decide) checkpoint_8 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_10 : Certified 10 (228571428, 228571430) :=
  next_checkpoint (start := 9) (fuel := 1) (before := (228571428, 228571430))
    (by decide) checkpoint_9 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_11 : Certified 11 (228571428, 228571430) :=
  next_checkpoint (start := 10) (fuel := 1) (before := (228571428, 228571430))
    (by decide) checkpoint_10 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_13 : Certified 13 (207792207, 207792210) :=
  next_checkpoint (start := 11) (fuel := 2) (before := (228571428, 228571430))
    (by decide) checkpoint_11 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_15 : Certified 15 (191808191, 191808194) :=
  next_checkpoint (start := 13) (fuel := 2) (before := (207792207, 207792210))
    (by decide) checkpoint_13 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_17 : Certified 17 (191808191, 191808194) :=
  next_checkpoint (start := 15) (fuel := 2) (before := (191808191, 191808194))
    (by decide) checkpoint_15 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_20 : Certified 20 (171024021, 171024026) :=
  next_checkpoint (start := 17) (fuel := 3) (before := (191808191, 191808194))
    (by decide) checkpoint_17 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_23 : Certified 23 (171024021, 171024026) :=
  next_checkpoint (start := 20) (fuel := 3) (before := (171024021, 171024026))
    (by decide) checkpoint_20 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_27 : Certified 27 (163588194, 163588199) :=
  next_checkpoint (start := 23) (fuel := 4) (before := (171024021, 171024026))
    (by decide) checkpoint_23 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_32 : Certified 32 (152852149, 152852156) :=
  next_checkpoint (start := 27) (fuel := 5) (before := (163588194, 163588199))
    (by decide) checkpoint_27 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_38 : Certified 38 (148721009, 148721017) :=
  next_checkpoint (start := 32) (fuel := 6) (before := (152852149, 152852156))
    (by decide) checkpoint_32 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_45 : Certified 45 (141719395, 141719405) :=
  next_checkpoint (start := 38) (fuel := 7) (before := (148721009, 148721017))
    (by decide) checkpoint_38 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_53 : Certified 53 (138704088, 138704099) :=
  next_checkpoint (start := 45) (fuel := 8) (before := (141719395, 141719405))
    (by decide) checkpoint_45 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_63 : Certified 63 (131587346, 131587359) :=
  next_checkpoint (start := 53) (fuel := 10) (before := (138704088, 138704099))
    (by decide) checkpoint_53 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_75 : Certified 75 (126047019, 126047035) :=
  next_checkpoint (start := 63) (fuel := 12) (before := (131587346, 131587359))
    (by decide) checkpoint_63 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_89 : Certified 89 (122952071, 122952088) :=
  next_checkpoint (start := 75) (fuel := 14) (before := (126047019, 126047035))
    (by decide) checkpoint_75 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_96 : Certified 96 (121570587, 121570604) :=
  next_checkpoint (start := 89) (fuel := 7) (before := (122952071, 122952088))
    (by decide) checkpoint_89 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_106 : Certified 106 (117969456, 117969476) :=
  next_checkpoint (start := 96) (fuel := 10) (before := (121570587, 121570604))
    (by decide) checkpoint_96 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_127 : Certified 127 (114770030, 114770053) :=
  next_checkpoint (start := 106) (fuel := 21) (before := (117969456, 117969476))
    (by decide) checkpoint_106 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_152 : Certified 152 (109885338, 109885366) :=
  next_checkpoint (start := 127) (fuel := 25) (before := (114770030, 114770053))
    (by decide) checkpoint_127 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_182 : Certified 182 (106053977, 106054009) :=
  next_checkpoint (start := 152) (fuel := 30) (before := (109885338, 109885366))
    (by decide) checkpoint_152 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_192 : Certified 192 (105498720, 105498753) :=
  next_checkpoint (start := 182) (fuel := 10) (before := (106053977, 106054009))
    (by decide) checkpoint_182 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_218 : Certified 218 (103402229, 103402266) :=
  next_checkpoint (start := 192) (fuel := 26) (before := (105498720, 105498753))
    (by decide) checkpoint_192 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_261 : Certified 261 (99962794, 99962838) :=
  next_checkpoint (start := 218) (fuel := 43) (before := (103402229, 103402266))
    (by decide) checkpoint_218 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_288 : Certified 288 (97792287, 97792336) :=
  next_checkpoint (start := 261) (fuel := 27) (before := (99962794, 99962838))
    (by decide) checkpoint_261 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_313 : Certified 313 (96828718, 96828770) :=
  next_checkpoint (start := 288) (fuel := 25) (before := (97792287, 97792336))
    (by decide) checkpoint_288 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_375 : Certified 375 (94046722, 94046783) :=
  next_checkpoint (start := 313) (fuel := 62) (before := (96828718, 96828770))
    (by decide) checkpoint_313 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_384 : Certified 384 (93553672, 93553734) :=
  next_checkpoint (start := 375) (fuel := 9) (before := (94046722, 94046783))
    (by decide) checkpoint_375 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_449 : Certified 449 (91336574, 91336645) :=
  next_checkpoint (start := 384) (fuel := 65) (before := (93553672, 93553734))
    (by decide) checkpoint_384 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_480 : Certified 480 (90158011, 90158087) :=
  next_checkpoint (start := 449) (fuel := 31) (before := (91336574, 91336645))
    (by decide) checkpoint_449 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_538 : Certified 538 (88914193, 88914276) :=
  next_checkpoint (start := 480) (fuel := 58) (before := (90158011, 90158087))
    (by decide) checkpoint_480 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_576 : Certified 576 (87962025, 87962114) :=
  next_checkpoint (start := 538) (fuel := 38) (before := (88914193, 88914276))
    (by decide) checkpoint_538 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_645 : Certified 645 (86247193, 86247294) :=
  next_checkpoint (start := 576) (fuel := 69) (before := (87962025, 87962114))
    (by decide) checkpoint_576 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_672 : Certified 672 (85721658, 85721763) :=
  next_checkpoint (start := 645) (fuel := 27) (before := (86247193, 86247294))
    (by decide) checkpoint_645 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_768 : Certified 768 (84064491, 84064607) :=
  next_checkpoint (start := 672) (fuel := 96) (before := (85721658, 85721763))
    (by decide) checkpoint_672 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_773 : Certified 773 (83955174, 83955291) :=
  next_checkpoint (start := 768) (fuel := 5) (before := (84064491, 84064607))
    (by decide) checkpoint_768 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_864 : Certified 864 (82539909, 82540037) :=
  next_checkpoint (start := 773) (fuel := 91) (before := (83955174, 83955291))
    (by decide) checkpoint_773 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_927 : Certified 927 (81896307, 81896441) :=
  next_checkpoint (start := 864) (fuel := 63) (before := (82539909, 82540037))
    (by decide) checkpoint_864 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_960 : Certified 960 (81462224, 81462363) :=
  next_checkpoint (start := 927) (fuel := 33) (before := (81896307, 81896441))
    (by decide) checkpoint_927 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1056 : Certified 1056 (80259952, 80260102) :=
  next_checkpoint (start := 960) (fuel := 96) (before := (81462224, 81462363))
    (by decide) checkpoint_960 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1112 : Certified 1112 (79597033, 79597192) :=
  next_checkpoint (start := 1056) (fuel := 56) (before := (80259952, 80260102))
    (by decide) checkpoint_1056 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1152 : Certified 1152 (79315609, 79315772) :=
  next_checkpoint (start := 1112) (fuel := 40) (before := (79597033, 79597192))
    (by decide) checkpoint_1112 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1248 : Certified 1248 (78460160, 78460334) :=
  next_checkpoint (start := 1152) (fuel := 96) (before := (79315609, 79315772))
    (by decide) checkpoint_1152 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1334 : Certified 1334 (77614638, 77614825) :=
  next_checkpoint (start := 1248) (fuel := 86) (before := (78460160, 78460334))
    (by decide) checkpoint_1248 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1344 : Certified 1344 (77614638, 77614825) :=
  next_checkpoint (start := 1334) (fuel := 10) (before := (77614638, 77614825))
    (by decide) checkpoint_1334 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1440 : Certified 1440 (77008350, 77008547) :=
  next_checkpoint (start := 1344) (fuel := 96) (before := (77614638, 77614825))
    (by decide) checkpoint_1344 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1536 : Certified 1536 (76284881, 76285090) :=
  next_checkpoint (start := 1440) (fuel := 96) (before := (77008350, 77008547))
    (by decide) checkpoint_1440 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1600 : Certified 1600 (75847743, 75847960) :=
  next_checkpoint (start := 1536) (fuel := 64) (before := (76284881, 76285090))
    (by decide) checkpoint_1536 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1632 : Certified 1632 (75519358, 75519578) :=
  next_checkpoint (start := 1600) (fuel := 32) (before := (75847743, 75847960))
    (by decide) checkpoint_1600 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1728 : Certified 1728 (75027682, 75027913) :=
  next_checkpoint (start := 1632) (fuel := 96) (before := (75519358, 75519578))
    (by decide) checkpoint_1632 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1824 : Certified 1824 (74521989, 74522231) :=
  next_checkpoint (start := 1728) (fuel := 96) (before := (75027682, 75027913))
    (by decide) checkpoint_1728 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1919 : Certified 1919 (74046704, 74046958) :=
  next_checkpoint (start := 1824) (fuel := 95) (before := (74521989, 74522231))
    (by decide) checkpoint_1824 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_1920 : Certified 1920 (74046704, 74046958) :=
  next_checkpoint (start := 1919) (fuel := 1) (before := (74046704, 74046958))
    (by decide) checkpoint_1919 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2016 : Certified 2016 (73598076, 73598341) :=
  next_checkpoint (start := 1920) (fuel := 96) (before := (74046704, 74046958))
    (by decide) checkpoint_1920 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2112 : Certified 2112 (73136029, 73136305) :=
  next_checkpoint (start := 2016) (fuel := 96) (before := (73598076, 73598341))
    (by decide) checkpoint_2016 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2208 : Certified 2208 (72763380, 72763666) :=
  next_checkpoint (start := 2112) (fuel := 96) (before := (73136029, 73136305))
    (by decide) checkpoint_2112 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2302 : Certified 2302 (72345749, 72346044) :=
  next_checkpoint (start := 2208) (fuel := 94) (before := (72763380, 72763666))
    (by decide) checkpoint_2208 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2304 : Certified 2304 (72345749, 72346044) :=
  next_checkpoint (start := 2302) (fuel := 2) (before := (72345749, 72346044))
    (by decide) checkpoint_2302 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2400 : Certified 2400 (71886968, 71887276) :=
  next_checkpoint (start := 2304) (fuel := 96) (before := (72345749, 72346044))
    (by decide) checkpoint_2304 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2496 : Certified 2496 (71593486, 71593802) :=
  next_checkpoint (start := 2400) (fuel := 96) (before := (71886968, 71887276))
    (by decide) checkpoint_2400 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2592 : Certified 2592 (71312796, 71313120) :=
  next_checkpoint (start := 2496) (fuel := 96) (before := (71593486, 71593802))
    (by decide) checkpoint_2496 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2688 : Certified 2688 (70963370, 70963703) :=
  next_checkpoint (start := 2592) (fuel := 96) (before := (71312796, 71313120))
    (by decide) checkpoint_2592 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2762 : Certified 2762 (70650847, 70651191) :=
  next_checkpoint (start := 2688) (fuel := 74) (before := (70963370, 70963703))
    (by decide) checkpoint_2688 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2784 : Certified 2784 (70599880, 70600226) :=
  next_checkpoint (start := 2762) (fuel := 22) (before := (70650847, 70651191))
    (by decide) checkpoint_2762 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2880 : Certified 2880 (70275960, 70276319) :=
  next_checkpoint (start := 2784) (fuel := 96) (before := (70599880, 70600226))
    (by decide) checkpoint_2784 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_2976 : Certified 2976 (69988907, 69989277) :=
  next_checkpoint (start := 2880) (fuel := 96) (before := (70275960, 70276319))
    (by decide) checkpoint_2880 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_3072 : Certified 3072 (69758305, 69758684) :=
  next_checkpoint (start := 2976) (fuel := 96) (before := (69988907, 69989277))
    (by decide) checkpoint_2976 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_3168 : Certified 3168 (69557219, 69557607) :=
  next_checkpoint (start := 3072) (fuel := 96) (before := (69758305, 69758684))
    (by decide) checkpoint_3072 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_3264 : Certified 3264 (69276670, 69277070) :=
  next_checkpoint (start := 3168) (fuel := 96) (before := (69557219, 69557607))
    (by decide) checkpoint_3168 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_3314 : Certified 3314 (69171707, 69172112) :=
  next_checkpoint (start := 3264) (fuel := 50) (before := (69276670, 69277070))
    (by decide) checkpoint_3264 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_3360 : Certified 3360 (69026681, 69027092) :=
  next_checkpoint (start := 3314) (fuel := 46) (before := (69171707, 69172112))
    (by decide) checkpoint_3314 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_3456 : Certified 3456 (68844084, 68844504) :=
  next_checkpoint (start := 3360) (fuel := 96) (before := (69026681, 69027092))
    (by decide) checkpoint_3360 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_3552 : Certified 3552 (68549882, 68550316) :=
  next_checkpoint (start := 3456) (fuel := 96) (before := (68844084, 68844504))
    (by decide) checkpoint_3456 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_3648 : Certified 3648 (68302810, 68303257) :=
  next_checkpoint (start := 3552) (fuel := 96) (before := (68549882, 68550316))
    (by decide) checkpoint_3552 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_3744 : Certified 3744 (68081579, 68082037) :=
  next_checkpoint (start := 3648) (fuel := 96) (before := (68302810, 68303257))
    (by decide) checkpoint_3648 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_3840 : Certified 3840 (67902364, 67902830) :=
  next_checkpoint (start := 3744) (fuel := 96) (before := (68081579, 68082037))
    (by decide) checkpoint_3744 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_3936 : Certified 3936 (67658543, 67659019) :=
  next_checkpoint (start := 3840) (fuel := 96) (before := (67902364, 67902830))
    (by decide) checkpoint_3840 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_3976 : Certified 3976 (67607198, 67607677) :=
  next_checkpoint (start := 3936) (fuel := 40) (before := (67658543, 67659019))
    (by decide) checkpoint_3936 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4032 : Certified 4032 (67472433, 67472919) :=
  next_checkpoint (start := 3976) (fuel := 56) (before := (67607198, 67607677))
    (by decide) checkpoint_3976 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4128 : Certified 4128 (67307353, 67307846) :=
  next_checkpoint (start := 4032) (fuel := 96) (before := (67472433, 67472919))
    (by decide) checkpoint_4032 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4224 : Certified 4224 (67130096, 67130599) :=
  next_checkpoint (start := 4128) (fuel := 96) (before := (67307353, 67307846))
    (by decide) checkpoint_4128 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4320 : Certified 4320 (66941267, 66941781) :=
  next_checkpoint (start := 4224) (fuel := 96) (before := (67130096, 67130599))
    (by decide) checkpoint_4224 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4416 : Certified 4416 (66788028, 66788551) :=
  next_checkpoint (start := 4320) (fuel := 96) (before := (66941267, 66941781))
    (by decide) checkpoint_4320 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4512 : Certified 4512 (66623501, 66624034) :=
  next_checkpoint (start := 4416) (fuel := 96) (before := (66788028, 66788551))
    (by decide) checkpoint_4416 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4608 : Certified 4608 (66448213, 66448756) :=
  next_checkpoint (start := 4512) (fuel := 96) (before := (66623501, 66624034))
    (by decide) checkpoint_4512 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4704 : Certified 4704 (66277251, 66277804) :=
  next_checkpoint (start := 4608) (fuel := 96) (before := (66448213, 66448756))
    (by decide) checkpoint_4608 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4771 : Certified 4771 (66193325, 66193883) :=
  next_checkpoint (start := 4704) (fuel := 67) (before := (66277251, 66277804))
    (by decide) checkpoint_4704 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4800 : Certified 4800 (66124259, 66124822) :=
  next_checkpoint (start := 4771) (fuel := 29) (before := (66193325, 66193883))
    (by decide) checkpoint_4771 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4896 : Certified 4896 (66015146, 66015716) :=
  next_checkpoint (start := 4800) (fuel := 96) (before := (66124259, 66124822))
    (by decide) checkpoint_4800 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_4992 : Certified 4992 (65841781, 65842361) :=
  next_checkpoint (start := 4896) (fuel := 96) (before := (66015146, 66015716))
    (by decide) checkpoint_4896 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_5088 : Certified 5088 (65671966, 65672558) :=
  next_checkpoint (start := 4992) (fuel := 96) (before := (65841781, 65842361))
    (by decide) checkpoint_4992 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_5184 : Certified 5184 (65544192, 65544794) :=
  next_checkpoint (start := 5088) (fuel := 96) (before := (65671966, 65672558))
    (by decide) checkpoint_5088 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_5280 : Certified 5280 (65419052, 65419664) :=
  next_checkpoint (start := 5184) (fuel := 96) (before := (65544192, 65544794))
    (by decide) checkpoint_5184 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_5376 : Certified 5376 (65320700, 65321319) :=
  next_checkpoint (start := 5280) (fuel := 96) (before := (65419052, 65419664))
    (by decide) checkpoint_5280 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_5472 : Certified 5472 (65152183, 65152815) :=
  next_checkpoint (start := 5376) (fuel := 96) (before := (65320700, 65321319))
    (by decide) checkpoint_5376 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_5568 : Certified 5568 (65010524, 65011168) :=
  next_checkpoint (start := 5472) (fuel := 96) (before := (65152183, 65152815))
    (by decide) checkpoint_5472 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_5664 : Certified 5664 (64871926, 64872582) :=
  next_checkpoint (start := 5568) (fuel := 96) (before := (65010524, 65011168))
    (by decide) checkpoint_5568 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_5725 : Certified 5725 (64792220, 64792883) :=
  next_checkpoint (start := 5664) (fuel := 61) (before := (64871926, 64872582))
    (by decide) checkpoint_5664 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_5760 : Certified 5760 (64747098, 64747764) :=
  next_checkpoint (start := 5725) (fuel := 35) (before := (64792220, 64792883))
    (by decide) checkpoint_5725 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_5856 : Certified 5856 (64613648, 64614325) :=
  next_checkpoint (start := 5760) (fuel := 96) (before := (64747098, 64747764))
    (by decide) checkpoint_5760 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_5952 : Certified 5952 (64493096, 64493783) :=
  next_checkpoint (start := 5856) (fuel := 96) (before := (64613648, 64614325))
    (by decide) checkpoint_5856 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_6048 : Certified 6048 (64396583, 64397277) :=
  next_checkpoint (start := 5952) (fuel := 96) (before := (64493096, 64493783))
    (by decide) checkpoint_5952 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_6144 : Certified 6144 (64269997, 64270701) :=
  next_checkpoint (start := 6048) (fuel := 96) (before := (64396583, 64397277))
    (by decide) checkpoint_6048 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_6240 : Certified 6240 (64166344, 64167058) :=
  next_checkpoint (start := 6144) (fuel := 96) (before := (64269997, 64270701))
    (by decide) checkpoint_6144 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_6336 : Certified 6336 (64033813, 64034540) :=
  next_checkpoint (start := 6240) (fuel := 96) (before := (64166344, 64167058))
    (by decide) checkpoint_6240 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_6432 : Certified 6432 (63913383, 63914120) :=
  next_checkpoint (start := 6336) (fuel := 96) (before := (64033813, 64034540))
    (by decide) checkpoint_6336 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_6528 : Certified 6528 (63844331, 63845074) :=
  next_checkpoint (start := 6432) (fuel := 96) (before := (63913383, 63914120))
    (by decide) checkpoint_6432 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_6624 : Certified 6624 (63727849, 63728603) :=
  next_checkpoint (start := 6528) (fuel := 96) (before := (63844331, 63845074))
    (by decide) checkpoint_6528 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_6720 : Certified 6720 (63613475, 63614239) :=
  next_checkpoint (start := 6624) (fuel := 96) (before := (63727849, 63728603))
    (by decide) checkpoint_6624 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_6816 : Certified 6816 (63528966, 63529738) :=
  next_checkpoint (start := 6720) (fuel := 96) (before := (63613475, 63614239))
    (by decide) checkpoint_6720 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_6869 : Certified 6869 (63463964, 63464743) :=
  next_checkpoint (start := 6816) (fuel := 53) (before := (63528966, 63529738))
    (by decide) checkpoint_6816 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_6912 : Certified 6912 (63408714, 63409498) :=
  next_checkpoint (start := 6869) (fuel := 43) (before := (63463964, 63464743))
    (by decide) checkpoint_6869 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_7008 : Certified 7008 (63299597, 63300392) :=
  next_checkpoint (start := 6912) (fuel := 96) (before := (63408714, 63409498))
    (by decide) checkpoint_6912 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_7104 : Certified 7104 (63218828, 63219630) :=
  next_checkpoint (start := 7008) (fuel := 96) (before := (63299597, 63300392))
    (by decide) checkpoint_7008 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_7200 : Certified 7200 (63139294, 63140105) :=
  next_checkpoint (start := 7104) (fuel := 96) (before := (63218828, 63219630))
    (by decide) checkpoint_7104 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_7296 : Certified 7296 (63052063, 63052884) :=
  next_checkpoint (start := 7200) (fuel := 96) (before := (63139294, 63140105))
    (by decide) checkpoint_7200 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_7392 : Certified 7392 (62974679, 62975508) :=
  next_checkpoint (start := 7296) (fuel := 96) (before := (63052063, 63052884))
    (by decide) checkpoint_7296 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_7488 : Certified 7488 (62890155, 62890992) :=
  next_checkpoint (start := 7392) (fuel := 96) (before := (62974679, 62975508))
    (by decide) checkpoint_7392 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_7584 : Certified 7584 (62765139, 62765989) :=
  next_checkpoint (start := 7488) (fuel := 96) (before := (62890155, 62890992))
    (by decide) checkpoint_7488 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_7680 : Certified 7680 (62682902, 62683762) :=
  next_checkpoint (start := 7584) (fuel := 96) (before := (62765139, 62765989))
    (by decide) checkpoint_7584 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_7776 : Certified 7776 (62585526, 62586398) :=
  next_checkpoint (start := 7680) (fuel := 96) (before := (62682902, 62683762))
    (by decide) checkpoint_7680 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_7872 : Certified 7872 (62521577, 62522455) :=
  next_checkpoint (start := 7776) (fuel := 96) (before := (62585526, 62586398))
    (by decide) checkpoint_7776 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_7968 : Certified 7968 (62418959, 62419850) :=
  next_checkpoint (start := 7872) (fuel := 96) (before := (62521577, 62522455))
    (by decide) checkpoint_7872 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_8064 : Certified 8064 (62364535, 62365432) :=
  next_checkpoint (start := 7968) (fuel := 96) (before := (62418959, 62419850))
    (by decide) checkpoint_7968 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_8160 : Certified 8160 (62287597, 62288501) :=
  next_checkpoint (start := 8064) (fuel := 96) (before := (62364535, 62365432))
    (by decide) checkpoint_8064 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_8242 : Certified 8242 (62204102, 62205016) :=
  next_checkpoint (start := 8160) (fuel := 82) (before := (62287597, 62288501))
    (by decide) checkpoint_8160 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_8256 : Certified 8256 (62196555, 62197470) :=
  next_checkpoint (start := 8242) (fuel := 14) (before := (62204102, 62205016))
    (by decide) checkpoint_8242 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_8352 : Certified 8352 (62121590, 62122515) :=
  next_checkpoint (start := 8256) (fuel := 96) (before := (62196555, 62197470))
    (by decide) checkpoint_8256 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_8448 : Certified 8448 (62032920, 62033856) :=
  next_checkpoint (start := 8352) (fuel := 96) (before := (62121590, 62122515))
    (by decide) checkpoint_8352 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_8544 : Certified 8544 (61967357, 61968302) :=
  next_checkpoint (start := 8448) (fuel := 96) (before := (62032920, 62033856))
    (by decide) checkpoint_8448 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_8640 : Certified 8640 (61902534, 61903487) :=
  next_checkpoint (start := 8544) (fuel := 96) (before := (61967357, 61968302))
    (by decide) checkpoint_8544 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_8736 : Certified 8736 (61809952, 61810917) :=
  next_checkpoint (start := 8640) (fuel := 96) (before := (61902534, 61903487))
    (by decide) checkpoint_8640 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_8832 : Certified 8832 (61725538, 61726514) :=
  next_checkpoint (start := 8736) (fuel := 96) (before := (61809952, 61810917))
    (by decide) checkpoint_8736 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_8928 : Certified 8928 (61662923, 61663906) :=
  next_checkpoint (start := 8832) (fuel := 96) (before := (61725538, 61726514))
    (by decide) checkpoint_8832 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9024 : Certified 9024 (61580511, 61581504) :=
  next_checkpoint (start := 8928) (fuel := 96) (before := (61662923, 61663906))
    (by decide) checkpoint_8928 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9120 : Certified 9120 (61519399, 61520399) :=
  next_checkpoint (start := 9024) (fuel := 96) (before := (61580511, 61581504))
    (by decide) checkpoint_9024 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9216 : Certified 9216 (61438918, 61439930) :=
  next_checkpoint (start := 9120) (fuel := 96) (before := (61519399, 61520399))
    (by decide) checkpoint_9120 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9312 : Certified 9312 (61372617, 61373638) :=
  next_checkpoint (start := 9216) (fuel := 96) (before := (61438918, 61439930))
    (by decide) checkpoint_9216 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9408 : Certified 9408 (61300517, 61301547) :=
  next_checkpoint (start := 9312) (fuel := 96) (before := (61372617, 61373638))
    (by decide) checkpoint_9312 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9504 : Certified 9504 (61209772, 61210816) :=
  next_checkpoint (start := 9408) (fuel := 96) (before := (61300517, 61301547))
    (by decide) checkpoint_9408 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9600 : Certified 9600 (61164876, 61165927) :=
  next_checkpoint (start := 9504) (fuel := 96) (before := (61209772, 61210816))
    (by decide) checkpoint_9504 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9696 : Certified 9696 (61088797, 61089859) :=
  next_checkpoint (start := 9600) (fuel := 96) (before := (61164876, 61165927))
    (by decide) checkpoint_9600 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9792 : Certified 9792 (61013644, 61014717) :=
  next_checkpoint (start := 9696) (fuel := 96) (before := (61088797, 61089859))
    (by decide) checkpoint_9696 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9888 : Certified 9888 (60939310, 60940394) :=
  next_checkpoint (start := 9792) (fuel := 96) (before := (61013644, 61014717))
    (by decide) checkpoint_9792 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9890 : Certified 9890 (60939310, 60940394) :=
  next_checkpoint (start := 9888) (fuel := 2) (before := (60939310, 60940394))
    (by decide) checkpoint_9888 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_9984 : Certified 9984 (60884128, 60885220) :=
  next_checkpoint (start := 9890) (fuel := 94) (before := (60939310, 60940394))
    (by decide) checkpoint_9890 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_10080 : Certified 10080 (60835656, 60836755) :=
  next_checkpoint (start := 9984) (fuel := 96) (before := (60884128, 60885220))
    (by decide) checkpoint_9984 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_10176 : Certified 10176 (60763619, 60764728) :=
  next_checkpoint (start := 10080) (fuel := 96) (before := (60835656, 60836755))
    (by decide) checkpoint_10080 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_10272 : Certified 10272 (60698303, 60699423) :=
  next_checkpoint (start := 10176) (fuel := 96) (before := (60763619, 60764728))
    (by decide) checkpoint_10176 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_10368 : Certified 10368 (60633620, 60634749) :=
  next_checkpoint (start := 10272) (fuel := 96) (before := (60698303, 60699423))
    (by decide) checkpoint_10272 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_10464 : Certified 10464 (60575495, 60576633) :=
  next_checkpoint (start := 10368) (fuel := 96) (before := (60633620, 60634749))
    (by decide) checkpoint_10368 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_10560 : Certified 10560 (60529407, 60530552) :=
  next_checkpoint (start := 10464) (fuel := 96) (before := (60575495, 60576633))
    (by decide) checkpoint_10464 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_10656 : Certified 10656 (60472388, 60473542) :=
  next_checkpoint (start := 10560) (fuel := 96) (before := (60529407, 60530552))
    (by decide) checkpoint_10560 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_10752 : Certified 10752 (60410248, 60411412) :=
  next_checkpoint (start := 10656) (fuel := 96) (before := (60472388, 60473542))
    (by decide) checkpoint_10656 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_10848 : Certified 10848 (60365515, 60366684) :=
  next_checkpoint (start := 10752) (fuel := 96) (before := (60410248, 60411412))
    (by decide) checkpoint_10752 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_10944 : Certified 10944 (60304562, 60305741) :=
  next_checkpoint (start := 10848) (fuel := 96) (before := (60365515, 60366684))
    (by decide) checkpoint_10848 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_11040 : Certified 11040 (60260648, 60261835) :=
  next_checkpoint (start := 10944) (fuel := 96) (before := (60304562, 60305741))
    (by decide) checkpoint_10944 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_11136 : Certified 11136 (60195452, 60196650) :=
  next_checkpoint (start := 11040) (fuel := 96) (before := (60260648, 60261835))
    (by decide) checkpoint_11040 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_11232 : Certified 11232 (60152368, 60153573) :=
  next_checkpoint (start := 11136) (fuel := 96) (before := (60195452, 60196650))
    (by decide) checkpoint_11136 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_11328 : Certified 11328 (60088390, 60089606) :=
  next_checkpoint (start := 11232) (fuel := 96) (before := (60152368, 60153573))
    (by decide) checkpoint_11232 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_11424 : Certified 11424 (60040878, 60042101) :=
  next_checkpoint (start := 11328) (fuel := 96) (before := (60088390, 60089606))
    (by decide) checkpoint_11328 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_11520 : Certified 11520 (59983352, 59984586) :=
  next_checkpoint (start := 11424) (fuel := 96) (before := (60040878, 60042101))
    (by decide) checkpoint_11424 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_11616 : Certified 11616 (59947064, 59948304) :=
  next_checkpoint (start := 11520) (fuel := 96) (before := (59983352, 59984586))
    (by decide) checkpoint_11520 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_11712 : Certified 11712 (59900818, 59902067) :=
  next_checkpoint (start := 11616) (fuel := 96) (before := (59947064, 59948304))
    (by decide) checkpoint_11616 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_11808 : Certified 11808 (59849915, 59851173) :=
  next_checkpoint (start := 11712) (fuel := 96) (before := (59900818, 59902067))
    (by decide) checkpoint_11712 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_11867 : Certified 11867 (59814513, 59815778) :=
  next_checkpoint (start := 11808) (fuel := 59) (before := (59849915, 59851173))
    (by decide) checkpoint_11808 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_11904 : Certified 11904 (59794389, 59795657) :=
  next_checkpoint (start := 11867) (fuel := 37) (before := (59814513, 59815778))
    (by decide) checkpoint_11867 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_12000 : Certified 12000 (59734363, 59735641) :=
  next_checkpoint (start := 11904) (fuel := 96) (before := (59794389, 59795657))
    (by decide) checkpoint_11904 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_12096 : Certified 12096 (59694686, 59695971) :=
  next_checkpoint (start := 12000) (fuel := 96) (before := (59734363, 59735641))
    (by decide) checkpoint_12000 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_12192 : Certified 12192 (59640565, 59641861) :=
  next_checkpoint (start := 12096) (fuel := 96) (before := (59694686, 59695971))
    (by decide) checkpoint_12096 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_12288 : Certified 12288 (59582128, 59583433) :=
  next_checkpoint (start := 12192) (fuel := 96) (before := (59640565, 59641861))
    (by decide) checkpoint_12192 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_12384 : Certified 12384 (59538681, 59539995) :=
  next_checkpoint (start := 12288) (fuel := 96) (before := (59582128, 59583433))
    (by decide) checkpoint_12288 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_12480 : Certified 12480 (59486022, 59487344) :=
  next_checkpoint (start := 12384) (fuel := 96) (before := (59538681, 59539995))
    (by decide) checkpoint_12384 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_12576 : Certified 12576 (59429041, 59430374) :=
  next_checkpoint (start := 12480) (fuel := 96) (before := (59486022, 59487344))
    (by decide) checkpoint_12480 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_12672 : Certified 12672 (59367860, 59369204) :=
  next_checkpoint (start := 12576) (fuel := 96) (before := (59429041, 59430374))
    (by decide) checkpoint_12576 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_12768 : Certified 12768 (59325880, 59327233) :=
  next_checkpoint (start := 12672) (fuel := 96) (before := (59367860, 59369204))
    (by decide) checkpoint_12672 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_12864 : Certified 12864 (59284229, 59285591) :=
  next_checkpoint (start := 12768) (fuel := 96) (before := (59325880, 59327233))
    (by decide) checkpoint_12768 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_12960 : Certified 12960 (59233765, 59235138) :=
  next_checkpoint (start := 12864) (fuel := 96) (before := (59284229, 59285591))
    (by decide) checkpoint_12864 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_13056 : Certified 13056 (59179134, 59180518) :=
  next_checkpoint (start := 12960) (fuel := 96) (before := (59233765, 59235138))
    (by decide) checkpoint_12960 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_13152 : Certified 13152 (59138522, 59139914) :=
  next_checkpoint (start := 13056) (fuel := 96) (before := (59179134, 59180518))
    (by decide) checkpoint_13056 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_13248 : Certified 13248 (59093712, 59095112) :=
  next_checkpoint (start := 13152) (fuel := 96) (before := (59138522, 59139914))
    (by decide) checkpoint_13152 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_13344 : Certified 13344 (59044857, 59046268) :=
  next_checkpoint (start := 13248) (fuel := 96) (before := (59093712, 59095112))
    (by decide) checkpoint_13248 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_13440 : Certified 13440 (59014013, 59015431) :=
  next_checkpoint (start := 13344) (fuel := 96) (before := (59044857, 59046268))
    (by decide) checkpoint_13344 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_13536 : Certified 13536 (58970236, 58971664) :=
  next_checkpoint (start := 13440) (fuel := 96) (before := (59014013, 59015431))
    (by decide) checkpoint_13440 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_13632 : Certified 13632 (58931182, 58932616) :=
  next_checkpoint (start := 13536) (fuel := 96) (before := (58970236, 58971664))
    (by decide) checkpoint_13536 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_13728 : Certified 13728 (58875231, 58876676) :=
  next_checkpoint (start := 13632) (fuel := 96) (before := (58931182, 58932616))
    (by decide) checkpoint_13632 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_13824 : Certified 13824 (58836758, 58838212) :=
  next_checkpoint (start := 13728) (fuel := 96) (before := (58875231, 58876676))
    (by decide) checkpoint_13728 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_13920 : Certified 13920 (58785885, 58787350) :=
  next_checkpoint (start := 13824) (fuel := 96) (before := (58836758, 58838212))
    (by decide) checkpoint_13824 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_14016 : Certified 14016 (58748019, 58749493) :=
  next_checkpoint (start := 13920) (fuel := 96) (before := (58785885, 58787350))
    (by decide) checkpoint_13920 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_14112 : Certified 14112 (58710437, 58711919) :=
  next_checkpoint (start := 14016) (fuel := 96) (before := (58748019, 58749493))
    (by decide) checkpoint_14016 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_14208 : Certified 14208 (58677294, 58678784) :=
  next_checkpoint (start := 14112) (fuel := 96) (before := (58710437, 58711919))
    (by decide) checkpoint_14112 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_14240 : Certified 14240 (58673167, 58674658) :=
  next_checkpoint (start := 14208) (fuel := 32) (before := (58677294, 58678784))
    (by decide) checkpoint_14208 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_14304 : Certified 14304 (58648499, 58649996) :=
  next_checkpoint (start := 14240) (fuel := 64) (before := (58673167, 58674658))
    (by decide) checkpoint_14240 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_14400 : Certified 14400 (58615809, 58617312) :=
  next_checkpoint (start := 14304) (fuel := 96) (before := (58648499, 58649996))
    (by decide) checkpoint_14304 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_14496 : Certified 14496 (58567103, 58568617) :=
  next_checkpoint (start := 14400) (fuel := 96) (before := (58615809, 58617312))
    (by decide) checkpoint_14400 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_14592 : Certified 14592 (58522822, 58524345) :=
  next_checkpoint (start := 14496) (fuel := 96) (before := (58567103, 58568617))
    (by decide) checkpoint_14496 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_14688 : Certified 14688 (58482855, 58484387) :=
  next_checkpoint (start := 14592) (fuel := 96) (before := (58522822, 58524345))
    (by decide) checkpoint_14592 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_14784 : Certified 14784 (58427343, 58428886) :=
  next_checkpoint (start := 14688) (fuel := 96) (before := (58482855, 58484387))
    (by decide) checkpoint_14688 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_14880 : Certified 14880 (58387977, 58389530) :=
  next_checkpoint (start := 14784) (fuel := 96) (before := (58427343, 58428886))
    (by decide) checkpoint_14784 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_14976 : Certified 14976 (58348874, 58350435) :=
  next_checkpoint (start := 14880) (fuel := 96) (before := (58387977, 58389530))
    (by decide) checkpoint_14880 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_15072 : Certified 15072 (58325575, 58327142) :=
  next_checkpoint (start := 14976) (fuel := 96) (before := (58348874, 58350435))
    (by decide) checkpoint_14976 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_15168 : Certified 15168 (58279277, 58280855) :=
  next_checkpoint (start := 15072) (fuel := 96) (before := (58325575, 58327142))
    (by decide) checkpoint_15072 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_15264 : Certified 15264 (58240989, 58242576) :=
  next_checkpoint (start := 15168) (fuel := 96) (before := (58279277, 58280855))
    (by decide) checkpoint_15168 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_15360 : Certified 15360 (58191540, 58193140) :=
  next_checkpoint (start := 15264) (fuel := 96) (before := (58240989, 58242576))
    (by decide) checkpoint_15264 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_15456 : Certified 15456 (58149996, 58151605) :=
  next_checkpoint (start := 15360) (fuel := 96) (before := (58191540, 58193140))
    (by decide) checkpoint_15360 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_15552 : Certified 15552 (58116240, 58117858) :=
  next_checkpoint (start := 15456) (fuel := 96) (before := (58149996, 58151605))
    (by decide) checkpoint_15456 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_15648 : Certified 15648 (58075287, 58076916) :=
  next_checkpoint (start := 15552) (fuel := 96) (before := (58116240, 58117858))
    (by decide) checkpoint_15552 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_15744 : Certified 15744 (58034597, 58036237) :=
  next_checkpoint (start := 15648) (fuel := 96) (before := (58075287, 58076916))
    (by decide) checkpoint_15648 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_15840 : Certified 15840 (57994171, 57995820) :=
  next_checkpoint (start := 15744) (fuel := 96) (before := (58034597, 58036237))
    (by decide) checkpoint_15744 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_15936 : Certified 15936 (57957691, 57959350) :=
  next_checkpoint (start := 15840) (fuel := 96) (before := (57994171, 57995820))
    (by decide) checkpoint_15840 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_16032 : Certified 16032 (57932300, 57933965) :=
  next_checkpoint (start := 15936) (fuel := 96) (before := (57957691, 57959350))
    (by decide) checkpoint_15936 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_16128 : Certified 16128 (57885476, 57887152) :=
  next_checkpoint (start := 16032) (fuel := 96) (before := (57932300, 57933965))
    (by decide) checkpoint_16032 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_16224 : Certified 16224 (57856864, 57858548) :=
  next_checkpoint (start := 16128) (fuel := 96) (before := (57885476, 57887152))
    (by decide) checkpoint_16128 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_16320 : Certified 16320 (57828409, 57830100) :=
  next_checkpoint (start := 16224) (fuel := 96) (before := (57856864, 57858548))
    (by decide) checkpoint_16224 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_16416 : Certified 16416 (57800139, 57801837) :=
  next_checkpoint (start := 16320) (fuel := 96) (before := (57828409, 57830100))
    (by decide) checkpoint_16320 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_16512 : Certified 16512 (57761503, 57763212) :=
  next_checkpoint (start := 16416) (fuel := 96) (before := (57800139, 57801837))
    (by decide) checkpoint_16416 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_16608 : Certified 16608 (57730118, 57731835) :=
  next_checkpoint (start := 16512) (fuel := 96) (before := (57761503, 57763212))
    (by decide) checkpoint_16512 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_16704 : Certified 16704 (57688551, 57690279) :=
  next_checkpoint (start := 16608) (fuel := 96) (before := (57730118, 57731835))
    (by decide) checkpoint_16608 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_16800 : Certified 16800 (57667892, 57669626) :=
  next_checkpoint (start := 16704) (fuel := 96) (before := (57688551, 57690279))
    (by decide) checkpoint_16704 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_16896 : Certified 16896 (57637094, 57638836) :=
  next_checkpoint (start := 16800) (fuel := 96) (before := (57667892, 57669626))
    (by decide) checkpoint_16800 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_16992 : Certified 16992 (57599678, 57601431) :=
  next_checkpoint (start := 16896) (fuel := 96) (before := (57637094, 57638836))
    (by decide) checkpoint_16896 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_17087 : Certified 17087 (57565866, 57567629) :=
  next_checkpoint (start := 16992) (fuel := 95) (before := (57599678, 57601431))
    (by decide) checkpoint_16992 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_17088 : Certified 17088 (57565866, 57567629) :=
  next_checkpoint (start := 17087) (fuel := 1) (before := (57565866, 57567629))
    (by decide) checkpoint_17087 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_17184 : Certified 17184 (57535627, 57537398) :=
  next_checkpoint (start := 17088) (fuel := 96) (before := (57565866, 57567629))
    (by decide) checkpoint_17088 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_17280 : Certified 17280 (57508891, 57510670) :=
  next_checkpoint (start := 17184) (fuel := 96) (before := (57535627, 57537398))
    (by decide) checkpoint_17184 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_17376 : Certified 17376 (57475696, 57477483) :=
  next_checkpoint (start := 17280) (fuel := 96) (before := (57508891, 57510670))
    (by decide) checkpoint_17280 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_17472 : Certified 17472 (57432805, 57434605) :=
  next_checkpoint (start := 17376) (fuel := 96) (before := (57475696, 57477483))
    (by decide) checkpoint_17376 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_17568 : Certified 17568 (57403281, 57405089) :=
  next_checkpoint (start := 17472) (fuel := 96) (before := (57432805, 57434605))
    (by decide) checkpoint_17472 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_17664 : Certified 17664 (57367422, 57369240) :=
  next_checkpoint (start := 17568) (fuel := 96) (before := (57403281, 57405089))
    (by decide) checkpoint_17568 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_17760 : Certified 17760 (57338276, 57340102) :=
  next_checkpoint (start := 17664) (fuel := 96) (before := (57367422, 57369240))
    (by decide) checkpoint_17664 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_17856 : Certified 17856 (57309302, 57311136) :=
  next_checkpoint (start := 17760) (fuel := 96) (before := (57338276, 57340102))
    (by decide) checkpoint_17760 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_17952 : Certified 17952 (57277301, 57279145) :=
  next_checkpoint (start := 17856) (fuel := 96) (before := (57309302, 57311136))
    (by decide) checkpoint_17856 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_18048 : Certified 18048 (57242297, 57244150) :=
  next_checkpoint (start := 17952) (fuel := 96) (before := (57277301, 57279145))
    (by decide) checkpoint_17952 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_18144 : Certified 18144 (57204351, 57206216) :=
  next_checkpoint (start := 18048) (fuel := 96) (before := (57242297, 57244150))
    (by decide) checkpoint_18048 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_18240 : Certified 18240 (57172923, 57174796) :=
  next_checkpoint (start := 18144) (fuel := 96) (before := (57204351, 57206216))
    (by decide) checkpoint_18144 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_18336 : Certified 18336 (57138538, 57140420) :=
  next_checkpoint (start := 18240) (fuel := 96) (before := (57172923, 57174796))
    (by decide) checkpoint_18240 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_18432 : Certified 18432 (57110565, 57112455) :=
  next_checkpoint (start := 18336) (fuel := 96) (before := (57138538, 57140420))
    (by decide) checkpoint_18336 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_18528 : Certified 18528 (57073478, 57075380) :=
  next_checkpoint (start := 18432) (fuel := 96) (before := (57110565, 57112455))
    (by decide) checkpoint_18432 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_18624 : Certified 18624 (57051969, 57053876) :=
  next_checkpoint (start := 18528) (fuel := 96) (before := (57073478, 57075380))
    (by decide) checkpoint_18528 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_18720 : Certified 18720 (57027542, 57029456) :=
  next_checkpoint (start := 18624) (fuel := 96) (before := (57051969, 57053876))
    (by decide) checkpoint_18624 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_18816 : Certified 18816 (57000200, 57002123) :=
  next_checkpoint (start := 18720) (fuel := 96) (before := (57027542, 57029456))
    (by decide) checkpoint_18720 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_18912 : Certified 18912 (56985100, 56987028) :=
  next_checkpoint (start := 18816) (fuel := 96) (before := (57000200, 57002123))
    (by decide) checkpoint_18816 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_19008 : Certified 19008 (56961044, 56962979) :=
  next_checkpoint (start := 18912) (fuel := 96) (before := (56985100, 56987028))
    (by decide) checkpoint_18912 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_19104 : Certified 19104 (56931151, 56933095) :=
  next_checkpoint (start := 19008) (fuel := 96) (before := (56961044, 56962979))
    (by decide) checkpoint_19008 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_19200 : Certified 19200 (56910346, 56912296) :=
  next_checkpoint (start := 19104) (fuel := 96) (before := (56931151, 56933095))
    (by decide) checkpoint_19104 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_19296 : Certified 19296 (56877815, 56879775) :=
  next_checkpoint (start := 19200) (fuel := 96) (before := (56910346, 56912296))
    (by decide) checkpoint_19200 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_19392 : Certified 19392 (56851366, 56853334) :=
  next_checkpoint (start := 19296) (fuel := 96) (before := (56877815, 56879775))
    (by decide) checkpoint_19296 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_19488 : Certified 19488 (56807517, 56809498) :=
  next_checkpoint (start := 19392) (fuel := 96) (before := (56851366, 56853334))
    (by decide) checkpoint_19392 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_19584 : Certified 19584 (56775542, 56777533) :=
  next_checkpoint (start := 19488) (fuel := 96) (before := (56807517, 56809498))
    (by decide) checkpoint_19488 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_19680 : Certified 19680 (56763963, 56765958) :=
  next_checkpoint (start := 19584) (fuel := 96) (before := (56775542, 56777533))
    (by decide) checkpoint_19584 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_19776 : Certified 19776 (56729430, 56731437) :=
  next_checkpoint (start := 19680) (fuel := 96) (before := (56763963, 56765958))
    (by decide) checkpoint_19680 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_19872 : Certified 19872 (56700819, 56702835) :=
  next_checkpoint (start := 19776) (fuel := 96) (before := (56729430, 56731437))
    (by decide) checkpoint_19776 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_19968 : Certified 19968 (56675211, 56677236) :=
  next_checkpoint (start := 19872) (fuel := 96) (before := (56700819, 56702835))
    (by decide) checkpoint_19872 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_20064 : Certified 20064 (56641235, 56643271) :=
  next_checkpoint (start := 19968) (fuel := 96) (before := (56675211, 56677236))
    (by decide) checkpoint_19968 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_20160 : Certified 20160 (56610267, 56612312) :=
  next_checkpoint (start := 20064) (fuel := 96) (before := (56641235, 56643271))
    (by decide) checkpoint_20064 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_20256 : Certified 20256 (56585049, 56587101) :=
  next_checkpoint (start := 20160) (fuel := 96) (before := (56610267, 56612312))
    (by decide) checkpoint_20160 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_20352 : Certified 20352 (56559975, 56562034) :=
  next_checkpoint (start := 20256) (fuel := 96) (before := (56585049, 56587101))
    (by decide) checkpoint_20256 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_20448 : Certified 20448 (56526702, 56528771) :=
  next_checkpoint (start := 20352) (fuel := 96) (before := (56559975, 56562034))
    (by decide) checkpoint_20352 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_20504 : Certified 20504 (56518420, 56520492) :=
  next_checkpoint (start := 20448) (fuel := 56) (before := (56526702, 56528771))
    (by decide) checkpoint_20448 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_20544 : Certified 20544 (56504649, 56506725) :=
  next_checkpoint (start := 20504) (fuel := 40) (before := (56518420, 56520492))
    (by decide) checkpoint_20504 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_20640 : Certified 20640 (56482697, 56484781) :=
  next_checkpoint (start := 20544) (fuel := 96) (before := (56504649, 56506725))
    (by decide) checkpoint_20544 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_20736 : Certified 20736 (56460861, 56462953) :=
  next_checkpoint (start := 20640) (fuel := 96) (before := (56482697, 56484781))
    (by decide) checkpoint_20640 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_20832 : Certified 20832 (56433678, 56435778) :=
  next_checkpoint (start := 20736) (fuel := 96) (before := (56460861, 56462953))
    (by decide) checkpoint_20736 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_20928 : Certified 20928 (56409360, 56411468) :=
  next_checkpoint (start := 20832) (fuel := 96) (before := (56433678, 56435778))
    (by decide) checkpoint_20832 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_21024 : Certified 21024 (56374416, 56376536) :=
  next_checkpoint (start := 20928) (fuel := 96) (before := (56409360, 56411468))
    (by decide) checkpoint_20928 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_21120 : Certified 21120 (56355689, 56357816) :=
  next_checkpoint (start := 21024) (fuel := 96) (before := (56374416, 56376536))
    (by decide) checkpoint_21024 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_21216 : Certified 21216 (56323741, 56325878) :=
  next_checkpoint (start := 21120) (fuel := 96) (before := (56355689, 56357816))
    (by decide) checkpoint_21120 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_21312 : Certified 21312 (56307840, 56309983) :=
  next_checkpoint (start := 21216) (fuel := 96) (before := (56323741, 56325878))
    (by decide) checkpoint_21216 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_21408 : Certified 21408 (56273576, 56275728) :=
  next_checkpoint (start := 21312) (fuel := 96) (before := (56307840, 56309983))
    (by decide) checkpoint_21312 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_21504 : Certified 21504 (56249991, 56252152) :=
  next_checkpoint (start := 21408) (fuel := 96) (before := (56273576, 56275728))
    (by decide) checkpoint_21408 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_21600 : Certified 21600 (56218682, 56220852) :=
  next_checkpoint (start := 21504) (fuel := 96) (before := (56249991, 56252152))
    (by decide) checkpoint_21504 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_21696 : Certified 21696 (56195300, 56197478) :=
  next_checkpoint (start := 21600) (fuel := 96) (before := (56218682, 56220852))
    (by decide) checkpoint_21600 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_21792 : Certified 21792 (56169458, 56171644) :=
  next_checkpoint (start := 21696) (fuel := 96) (before := (56195300, 56197478))
    (by decide) checkpoint_21696 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_21888 : Certified 21888 (56141169, 56143366) :=
  next_checkpoint (start := 21792) (fuel := 96) (before := (56169458, 56171644))
    (by decide) checkpoint_21792 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_21984 : Certified 21984 (56123253, 56125456) :=
  next_checkpoint (start := 21888) (fuel := 96) (before := (56141169, 56143366))
    (by decide) checkpoint_21888 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_22080 : Certified 22080 (56090145, 56092361) :=
  next_checkpoint (start := 21984) (fuel := 96) (before := (56123253, 56125456))
    (by decide) checkpoint_21984 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_22176 : Certified 22176 (56059733, 56061960) :=
  next_checkpoint (start := 22080) (fuel := 96) (before := (56090145, 56092361))
    (by decide) checkpoint_22080 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_22272 : Certified 22272 (56044602, 56046835) :=
  next_checkpoint (start := 22176) (fuel := 96) (before := (56059733, 56061960))
    (by decide) checkpoint_22176 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_22368 : Certified 22368 (56019479, 56021722) :=
  next_checkpoint (start := 22272) (fuel := 96) (before := (56044602, 56046835))
    (by decide) checkpoint_22272 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_22464 : Certified 22464 (55996985, 55999237) :=
  next_checkpoint (start := 22368) (fuel := 96) (before := (56019479, 56021722))
    (by decide) checkpoint_22368 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_22560 : Certified 22560 (55974597, 55976858) :=
  next_checkpoint (start := 22464) (fuel := 96) (before := (55996985, 55999237))
    (by decide) checkpoint_22464 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_22656 : Certified 22656 (55949844, 55952113) :=
  next_checkpoint (start := 22560) (fuel := 96) (before := (55974597, 55976858))
    (by decide) checkpoint_22560 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_22752 : Certified 22752 (55920283, 55922562) :=
  next_checkpoint (start := 22656) (fuel := 96) (before := (55949844, 55952113))
    (by decide) checkpoint_22656 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_22848 : Certified 22848 (55903108, 55905392) :=
  next_checkpoint (start := 22752) (fuel := 96) (before := (55920283, 55922562))
    (by decide) checkpoint_22752 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_22944 : Certified 22944 (55878688, 55880981) :=
  next_checkpoint (start := 22848) (fuel := 96) (before := (55903108, 55905392))
    (by decide) checkpoint_22848 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_23040 : Certified 23040 (55851968, 55854271) :=
  next_checkpoint (start := 22944) (fuel := 96) (before := (55878688, 55880981))
    (by decide) checkpoint_22944 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_23136 : Certified 23136 (55825345, 55827659) :=
  next_checkpoint (start := 23040) (fuel := 96) (before := (55851968, 55854271))
    (by decide) checkpoint_23040 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_23232 : Certified 23232 (55801268, 55803591) :=
  next_checkpoint (start := 23136) (fuel := 96) (before := (55825345, 55827659))
    (by decide) checkpoint_23136 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_23328 : Certified 23328 (55779707, 55782037) :=
  next_checkpoint (start := 23232) (fuel := 96) (before := (55801268, 55803591))
    (by decide) checkpoint_23232 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_23424 : Certified 23424 (55762998, 55765334) :=
  next_checkpoint (start := 23328) (fuel := 96) (before := (55779707, 55782037))
    (by decide) checkpoint_23328 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_23520 : Certified 23520 (55748741, 55751083) :=
  next_checkpoint (start := 23424) (fuel := 96) (before := (55762998, 55765334))
    (by decide) checkpoint_23424 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_23616 : Certified 23616 (55717990, 55720345) :=
  next_checkpoint (start := 23520) (fuel := 96) (before := (55748741, 55751083))
    (by decide) checkpoint_23520 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_23712 : Certified 23712 (55694436, 55696801) :=
  next_checkpoint (start := 23616) (fuel := 96) (before := (55717990, 55720345))
    (by decide) checkpoint_23616 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_23808 : Certified 23808 (55670993, 55673368) :=
  next_checkpoint (start := 23712) (fuel := 96) (before := (55694436, 55696801))
    (by decide) checkpoint_23712 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_23904 : Certified 23904 (55642990, 55645377) :=
  next_checkpoint (start := 23808) (fuel := 96) (before := (55670993, 55673368))
    (by decide) checkpoint_23808 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_24000 : Certified 24000 (55622078, 55624473) :=
  next_checkpoint (start := 23904) (fuel := 96) (before := (55642990, 55645377))
    (by decide) checkpoint_23904 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_24096 : Certified 24096 (55594321, 55596726) :=
  next_checkpoint (start := 24000) (fuel := 96) (before := (55622078, 55624473))
    (by decide) checkpoint_24000 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_24192 : Certified 24192 (55566676, 55569092) :=
  next_checkpoint (start := 24096) (fuel := 96) (before := (55594321, 55596726))
    (by decide) checkpoint_24096 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_24288 : Certified 24288 (55548331, 55550755) :=
  next_checkpoint (start := 24192) (fuel := 96) (before := (55566676, 55569092))
    (by decide) checkpoint_24192 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_24384 : Certified 24384 (55532362, 55534791) :=
  next_checkpoint (start := 24288) (fuel := 96) (before := (55548331, 55550755))
    (by decide) checkpoint_24288 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_24480 : Certified 24480 (55511904, 55514342) :=
  next_checkpoint (start := 24384) (fuel := 96) (before := (55532362, 55534791))
    (by decide) checkpoint_24384 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_24576 : Certified 24576 (55491534, 55493979) :=
  next_checkpoint (start := 24480) (fuel := 96) (before := (55511904, 55514342))
    (by decide) checkpoint_24480 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_24604 : Certified 24604 (55489277, 55491723) :=
  next_checkpoint (start := 24576) (fuel := 28) (before := (55491534, 55493979))
    (by decide) checkpoint_24576 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_24672 : Certified 24672 (55478016, 55480466) :=
  next_checkpoint (start := 24604) (fuel := 68) (before := (55489277, 55491723))
    (by decide) checkpoint_24604 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_24768 : Certified 24768 (55457815, 55460274) :=
  next_checkpoint (start := 24672) (fuel := 96) (before := (55478016, 55480466))
    (by decide) checkpoint_24672 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_24864 : Certified 24864 (55437706, 55440171) :=
  next_checkpoint (start := 24768) (fuel := 96) (before := (55457815, 55460274))
    (by decide) checkpoint_24768 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_24960 : Certified 24960 (55419904, 55422376) :=
  next_checkpoint (start := 24864) (fuel := 96) (before := (55437706, 55440171))
    (by decide) checkpoint_24864 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_25056 : Certified 25056 (55399951, 55402432) :=
  next_checkpoint (start := 24960) (fuel := 96) (before := (55419904, 55422376))
    (by decide) checkpoint_24960 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_25152 : Certified 25152 (55380088, 55382577) :=
  next_checkpoint (start := 25056) (fuel := 96) (before := (55399951, 55402432))
    (by decide) checkpoint_25056 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_25248 : Certified 25248 (55355914, 55358414) :=
  next_checkpoint (start := 25152) (fuel := 96) (before := (55380088, 55382577))
    (by decide) checkpoint_25152 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_25344 : Certified 25344 (55336223, 55338732) :=
  next_checkpoint (start := 25248) (fuel := 96) (before := (55355914, 55358414))
    (by decide) checkpoint_25248 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_25440 : Certified 25440 (55316606, 55319123) :=
  next_checkpoint (start := 25344) (fuel := 96) (before := (55336223, 55338732))
    (by decide) checkpoint_25344 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_25536 : Certified 25536 (55301401, 55303925) :=
  next_checkpoint (start := 25440) (fuel := 96) (before := (55316606, 55319123))
    (by decide) checkpoint_25440 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_25632 : Certified 25632 (55277621, 55280156) :=
  next_checkpoint (start := 25536) (fuel := 96) (before := (55301401, 55303925))
    (by decide) checkpoint_25536 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_25728 : Certified 25728 (55256087, 55258630) :=
  next_checkpoint (start := 25632) (fuel := 96) (before := (55277621, 55280156))
    (by decide) checkpoint_25632 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_25824 : Certified 25824 (55234647, 55237198) :=
  next_checkpoint (start := 25728) (fuel := 96) (before := (55256087, 55258630))
    (by decide) checkpoint_25728 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_25920 : Certified 25920 (55215436, 55217994) :=
  next_checkpoint (start := 25824) (fuel := 96) (before := (55234647, 55237198))
    (by decide) checkpoint_25824 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_26016 : Certified 26016 (55194168, 55196736) :=
  next_checkpoint (start := 25920) (fuel := 96) (before := (55215436, 55217994))
    (by decide) checkpoint_25920 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_26112 : Certified 26112 (55175105, 55177682) :=
  next_checkpoint (start := 26016) (fuel := 96) (before := (55194168, 55196736))
    (by decide) checkpoint_26016 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_26208 : Certified 26208 (55154014, 55156599) :=
  next_checkpoint (start := 26112) (fuel := 96) (before := (55175105, 55177682))
    (by decide) checkpoint_26112 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_26304 : Certified 26304 (55133007, 55135600) :=
  next_checkpoint (start := 26208) (fuel := 96) (before := (55154014, 55156599))
    (by decide) checkpoint_26208 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_26400 : Certified 26400 (55112086, 55114688) :=
  next_checkpoint (start := 26304) (fuel := 96) (before := (55133007, 55135600))
    (by decide) checkpoint_26304 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_26496 : Certified 26496 (55093327, 55095937) :=
  next_checkpoint (start := 26400) (fuel := 96) (before := (55112086, 55114688))
    (by decide) checkpoint_26400 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_26592 : Certified 26592 (55076720, 55079338) :=
  next_checkpoint (start := 26496) (fuel := 96) (before := (55093327, 55095937))
    (by decide) checkpoint_26496 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_26688 : Certified 26688 (55058120, 55060747) :=
  next_checkpoint (start := 26592) (fuel := 96) (before := (55076720, 55079338))
    (by decide) checkpoint_26592 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_26784 : Certified 26784 (55031341, 55033981) :=
  next_checkpoint (start := 26688) (fuel := 96) (before := (55058120, 55060747))
    (by decide) checkpoint_26688 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_26880 : Certified 26880 (55012885, 55015534) :=
  next_checkpoint (start := 26784) (fuel := 96) (before := (55031341, 55033981))
    (by decide) checkpoint_26784 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_26976 : Certified 26976 (54992450, 54995108) :=
  next_checkpoint (start := 26880) (fuel := 96) (before := (55012885, 55015534))
    (by decide) checkpoint_26880 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_27072 : Certified 27072 (54972098, 54974766) :=
  next_checkpoint (start := 26976) (fuel := 96) (before := (54992450, 54995108))
    (by decide) checkpoint_26976 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_27168 : Certified 27168 (54955869, 54958545) :=
  next_checkpoint (start := 27072) (fuel := 96) (before := (54972098, 54974766))
    (by decide) checkpoint_27072 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_27264 : Certified 27264 (54939715, 54942398) :=
  next_checkpoint (start := 27168) (fuel := 96) (before := (54955869, 54958545))
    (by decide) checkpoint_27168 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_27360 : Certified 27360 (54925624, 54928313) :=
  next_checkpoint (start := 27264) (fuel := 96) (before := (54939715, 54942398))
    (by decide) checkpoint_27264 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_27456 : Certified 27456 (54907588, 54910285) :=
  next_checkpoint (start := 27360) (fuel := 96) (before := (54925624, 54928313))
    (by decide) checkpoint_27360 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_27552 : Certified 27552 (54887626, 54890333) :=
  next_checkpoint (start := 27456) (fuel := 96) (before := (54907588, 54910285))
    (by decide) checkpoint_27456 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_27648 : Certified 27648 (54875697, 54878409) :=
  next_checkpoint (start := 27552) (fuel := 96) (before := (54887626, 54890333))
    (by decide) checkpoint_27552 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_27744 : Certified 27744 (54855889, 54858609) :=
  next_checkpoint (start := 27648) (fuel := 96) (before := (54875697, 54878409))
    (by decide) checkpoint_27648 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_27840 : Certified 27840 (54828253, 54830987) :=
  next_checkpoint (start := 27744) (fuel := 96) (before := (54855889, 54858609))
    (by decide) checkpoint_27744 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_27936 : Certified 27936 (54814489, 54817229) :=
  next_checkpoint (start := 27840) (fuel := 96) (before := (54828253, 54830987))
    (by decide) checkpoint_27840 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_28032 : Certified 28032 (54790979, 54793731) :=
  next_checkpoint (start := 27936) (fuel := 96) (before := (54814489, 54817229))
    (by decide) checkpoint_27936 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_28128 : Certified 28128 (54771472, 54774233) :=
  next_checkpoint (start := 28032) (fuel := 96) (before := (54790979, 54793731))
    (by decide) checkpoint_28032 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_28224 : Certified 28224 (54757868, 54760635) :=
  next_checkpoint (start := 28128) (fuel := 96) (before := (54771472, 54774233))
    (by decide) checkpoint_28128 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_28320 : Certified 28320 (54740444, 54743220) :=
  next_checkpoint (start := 28224) (fuel := 96) (before := (54757868, 54760635))
    (by decide) checkpoint_28224 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_28416 : Certified 28416 (54726943, 54729725) :=
  next_checkpoint (start := 28320) (fuel := 96) (before := (54740444, 54743220))
    (by decide) checkpoint_28320 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_28512 : Certified 28512 (54711557, 54714347) :=
  next_checkpoint (start := 28416) (fuel := 96) (before := (54726943, 54729725))
    (by decide) checkpoint_28416 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_28608 : Certified 28608 (54684740, 54687542) :=
  next_checkpoint (start := 28512) (fuel := 96) (before := (54711557, 54714347))
    (by decide) checkpoint_28512 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_28704 : Certified 28704 (54659932, 54662746) :=
  next_checkpoint (start := 28608) (fuel := 96) (before := (54684740, 54687542))
    (by decide) checkpoint_28608 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_28800 : Certified 28800 (54642822, 54645643) :=
  next_checkpoint (start := 28704) (fuel := 96) (before := (54659932, 54662746))
    (by decide) checkpoint_28704 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_28896 : Certified 28896 (54625769, 54628599) :=
  next_checkpoint (start := 28800) (fuel := 96) (before := (54642822, 54645643))
    (by decide) checkpoint_28800 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_28992 : Certified 28992 (54610664, 54613502) :=
  next_checkpoint (start := 28896) (fuel := 96) (before := (54625769, 54628599))
    (by decide) checkpoint_28896 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_29088 : Certified 29088 (54593736, 54596581) :=
  next_checkpoint (start := 28992) (fuel := 96) (before := (54610664, 54613502))
    (by decide) checkpoint_28992 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_29184 : Certified 29184 (54575001, 54577856) :=
  next_checkpoint (start := 29088) (fuel := 96) (before := (54593736, 54596581))
    (by decide) checkpoint_29088 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_29280 : Certified 29280 (54558192, 54561056) :=
  next_checkpoint (start := 29184) (fuel := 96) (before := (54575001, 54577856))
    (by decide) checkpoint_29184 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_29376 : Certified 29376 (54541444, 54544317) :=
  next_checkpoint (start := 29280) (fuel := 96) (before := (54558192, 54561056))
    (by decide) checkpoint_29280 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_29472 : Certified 29472 (54521045, 54523928) :=
  next_checkpoint (start := 29376) (fuel := 96) (before := (54541444, 54544317))
    (by decide) checkpoint_29376 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_29524 : Certified 29524 (54515497, 54518382) :=
  next_checkpoint (start := 29472) (fuel := 52) (before := (54521045, 54523928))
    (by decide) checkpoint_29472 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_29568 : Certified 29568 (54508114, 54511002) :=
  next_checkpoint (start := 29524) (fuel := 44) (before := (54515497, 54518382))
    (by decide) checkpoint_29524 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_29664 : Certified 29664 (54489700, 54492598) :=
  next_checkpoint (start := 29568) (fuel := 96) (before := (54508114, 54511002))
    (by decide) checkpoint_29568 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_29760 : Certified 29760 (54475027, 54477933) :=
  next_checkpoint (start := 29664) (fuel := 96) (before := (54489700, 54492598))
    (by decide) checkpoint_29664 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_29856 : Certified 29856 (54462235, 54465148) :=
  next_checkpoint (start := 29760) (fuel := 96) (before := (54475027, 54477933))
    (by decide) checkpoint_29760 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_29952 : Certified 29952 (54445837, 54448759) :=
  next_checkpoint (start := 29856) (fuel := 96) (before := (54462235, 54465148))
    (by decide) checkpoint_29856 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_30048 : Certified 30048 (54433133, 54436062) :=
  next_checkpoint (start := 29952) (fuel := 96) (before := (54445837, 54448759))
    (by decide) checkpoint_29952 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_30144 : Certified 30144 (54411435, 54414374) :=
  next_checkpoint (start := 30048) (fuel := 96) (before := (54433133, 54436062))
    (by decide) checkpoint_30048 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_30240 : Certified 30240 (54397015, 54399961) :=
  next_checkpoint (start := 30144) (fuel := 96) (before := (54411435, 54414374))
    (by decide) checkpoint_30144 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_30336 : Certified 30336 (54379051, 54382006) :=
  next_checkpoint (start := 30240) (fuel := 96) (before := (54397015, 54399961))
    (by decide) checkpoint_30240 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_30432 : Certified 30432 (54364732, 54367695) :=
  next_checkpoint (start := 30336) (fuel := 96) (before := (54379051, 54382006))
    (by decide) checkpoint_30336 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_30528 : Certified 30528 (54350463, 54353434) :=
  next_checkpoint (start := 30432) (fuel := 96) (before := (54364732, 54367695))
    (by decide) checkpoint_30432 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_30624 : Certified 30624 (54338010, 54340988) :=
  next_checkpoint (start := 30528) (fuel := 96) (before := (54350463, 54353434))
    (by decide) checkpoint_30528 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_30720 : Certified 30720 (54316751, 54319737) :=
  next_checkpoint (start := 30624) (fuel := 96) (before := (54338010, 54340988))
    (by decide) checkpoint_30624 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_30816 : Certified 30816 (54304394, 54307385) :=
  next_checkpoint (start := 30720) (fuel := 96) (before := (54316751, 54319737))
    (by decide) checkpoint_30720 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_30912 : Certified 30912 (54283276, 54286277) :=
  next_checkpoint (start := 30816) (fuel := 96) (before := (54304394, 54307385))
    (by decide) checkpoint_30816 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_31008 : Certified 31008 (54270999, 54274006) :=
  next_checkpoint (start := 30912) (fuel := 96) (before := (54283276, 54286277))
    (by decide) checkpoint_30912 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_31104 : Certified 31104 (54253521, 54256537) :=
  next_checkpoint (start := 31008) (fuel := 96) (before := (54270999, 54274006))
    (by decide) checkpoint_31008 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_31200 : Certified 31200 (54232625, 54235652) :=
  next_checkpoint (start := 31104) (fuel := 96) (before := (54253521, 54256537))
    (by decide) checkpoint_31104 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_31296 : Certified 31296 (54213532, 54216568) :=
  next_checkpoint (start := 31200) (fuel := 96) (before := (54232625, 54235652))
    (by decide) checkpoint_31200 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_31392 : Certified 31392 (54196235, 54199280) :=
  next_checkpoint (start := 31296) (fuel := 96) (before := (54213532, 54216568))
    (by decide) checkpoint_31296 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_31488 : Certified 31488 (54187614, 54190664) :=
  next_checkpoint (start := 31392) (fuel := 96) (before := (54196235, 54199280))
    (by decide) checkpoint_31392 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_31584 : Certified 31584 (54168711, 54171772) :=
  next_checkpoint (start := 31488) (fuel := 96) (before := (54187614, 54190664))
    (by decide) checkpoint_31488 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_31680 : Certified 31680 (54155012, 54158081) :=
  next_checkpoint (start := 31584) (fuel := 96) (before := (54168711, 54171772))
    (by decide) checkpoint_31584 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_31776 : Certified 31776 (54137942, 54141020) :=
  next_checkpoint (start := 31680) (fuel := 96) (before := (54155012, 54158081))
    (by decide) checkpoint_31680 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_31872 : Certified 31872 (54127734, 54130818) :=
  next_checkpoint (start := 31776) (fuel := 96) (before := (54137942, 54141020))
    (by decide) checkpoint_31776 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_31968 : Certified 31968 (54117554, 54120644) :=
  next_checkpoint (start := 31872) (fuel := 96) (before := (54127734, 54130818))
    (by decide) checkpoint_31872 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_32064 : Certified 32064 (54098961, 54102062) :=
  next_checkpoint (start := 31968) (fuel := 96) (before := (54117554, 54120644))
    (by decide) checkpoint_31968 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_32160 : Certified 32160 (54082110, 54085220) :=
  next_checkpoint (start := 32064) (fuel := 96) (before := (54098961, 54102062))
    (by decide) checkpoint_32064 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_32256 : Certified 32256 (54066995, 54070113) :=
  next_checkpoint (start := 32160) (fuel := 96) (before := (54082110, 54085220))
    (by decide) checkpoint_32160 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_32352 : Certified 32352 (54050255, 54053382) :=
  next_checkpoint (start := 32256) (fuel := 96) (before := (54066995, 54070113))
    (by decide) checkpoint_32256 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_32448 : Certified 32448 (54026893, 54030034) :=
  next_checkpoint (start := 32352) (fuel := 96) (before := (54050255, 54053382))
    (by decide) checkpoint_32352 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_32544 : Certified 32544 (54011930, 54015080) :=
  next_checkpoint (start := 32448) (fuel := 96) (before := (54026893, 54030034))
    (by decide) checkpoint_32448 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_32640 : Certified 32640 (53993698, 53996858) :=
  next_checkpoint (start := 32544) (fuel := 96) (before := (54011930, 54015080))
    (by decide) checkpoint_32544 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_32736 : Certified 32736 (53980483, 53983651) :=
  next_checkpoint (start := 32640) (fuel := 96) (before := (53993698, 53996858))
    (by decide) checkpoint_32640 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_32832 : Certified 32832 (53965663, 53968840) :=
  next_checkpoint (start := 32736) (fuel := 96) (before := (53980483, 53983651))
    (by decide) checkpoint_32736 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_32928 : Certified 32928 (53952528, 53955713) :=
  next_checkpoint (start := 32832) (fuel := 96) (before := (53965663, 53968840))
    (by decide) checkpoint_32832 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_33024 : Certified 33024 (53932892, 53936088) :=
  next_checkpoint (start := 32928) (fuel := 96) (before := (53952528, 53955713))
    (by decide) checkpoint_32928 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_33120 : Certified 33120 (53914954, 53918159) :=
  next_checkpoint (start := 33024) (fuel := 96) (before := (53932892, 53936088))
    (by decide) checkpoint_33024 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_33216 : Certified 33216 (53900327, 53903541) :=
  next_checkpoint (start := 33120) (fuel := 96) (before := (53914954, 53918159))
    (by decide) checkpoint_33120 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_33312 : Certified 33312 (53890605, 53893825) :=
  next_checkpoint (start := 33216) (fuel := 96) (before := (53900327, 53903541))
    (by decide) checkpoint_33216 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_33408 : Certified 33408 (53872830, 53876061) :=
  next_checkpoint (start := 33312) (fuel := 96) (before := (53890605, 53893825))
    (by decide) checkpoint_33312 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_33504 : Certified 33504 (53856726, 53859967) :=
  next_checkpoint (start := 33408) (fuel := 96) (before := (53872830, 53876061))
    (by decide) checkpoint_33408 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_33600 : Certified 33600 (53839072, 53842322) :=
  next_checkpoint (start := 33504) (fuel := 96) (before := (53856726, 53859967))
    (by decide) checkpoint_33504 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_33696 : Certified 33696 (53823059, 53826319) :=
  next_checkpoint (start := 33600) (fuel := 96) (before := (53839072, 53842322))
    (by decide) checkpoint_33600 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_33792 : Certified 33792 (53805512, 53808782) :=
  next_checkpoint (start := 33696) (fuel := 96) (before := (53823059, 53826319))
    (by decide) checkpoint_33696 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_33888 : Certified 33888 (53791196, 53794474) :=
  next_checkpoint (start := 33792) (fuel := 96) (before := (53805512, 53808782))
    (by decide) checkpoint_33792 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_33984 : Certified 33984 (53776923, 53780210) :=
  next_checkpoint (start := 33888) (fuel := 96) (before := (53791196, 53794474))
    (by decide) checkpoint_33888 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_34080 : Certified 34080 (53765860, 53769154) :=
  next_checkpoint (start := 33984) (fuel := 96) (before := (53776923, 53780210))
    (by decide) checkpoint_33984 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_34176 : Certified 34176 (53753260, 53756562) :=
  next_checkpoint (start := 34080) (fuel := 96) (before := (53765860, 53769154))
    (by decide) checkpoint_34080 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_34272 : Certified 34272 (53739124, 53742435) :=
  next_checkpoint (start := 34176) (fuel := 96) (before := (53753260, 53756562))
    (by decide) checkpoint_34176 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_34368 : Certified 34368 (53720331, 53723652) :=
  next_checkpoint (start := 34272) (fuel := 96) (before := (53739124, 53742435))
    (by decide) checkpoint_34272 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_34464 : Certified 34464 (53709401, 53712729) :=
  next_checkpoint (start := 34368) (fuel := 96) (before := (53720331, 53723652))
    (by decide) checkpoint_34368 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_34560 : Certified 34560 (53690719, 53694059) :=
  next_checkpoint (start := 34464) (fuel := 96) (before := (53709401, 53712729))
    (by decide) checkpoint_34464 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_34656 : Certified 34656 (53676754, 53680102) :=
  next_checkpoint (start := 34560) (fuel := 96) (before := (53690719, 53694059))
    (by decide) checkpoint_34560 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_34752 : Certified 34752 (53661283, 53664641) :=
  next_checkpoint (start := 34656) (fuel := 96) (before := (53676754, 53680102))
    (by decide) checkpoint_34656 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_34848 : Certified 34848 (53647405, 53650770) :=
  next_checkpoint (start := 34752) (fuel := 96) (before := (53661283, 53664641))
    (by decide) checkpoint_34752 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_34944 : Certified 34944 (53635101, 53638474) :=
  next_checkpoint (start := 34848) (fuel := 96) (before := (53647405, 53650770))
    (by decide) checkpoint_34848 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_35040 : Certified 35040 (53625899, 53629277) :=
  next_checkpoint (start := 34944) (fuel := 96) (before := (53635101, 53638474))
    (by decide) checkpoint_34944 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_35136 : Certified 35136 (53607555, 53610943) :=
  next_checkpoint (start := 35040) (fuel := 96) (before := (53625899, 53629277))
    (by decide) checkpoint_35040 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_35232 : Certified 35232 (53595361, 53598757) :=
  next_checkpoint (start := 35136) (fuel := 96) (before := (53607555, 53610943))
    (by decide) checkpoint_35136 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_35328 : Certified 35328 (53580171, 53583575) :=
  next_checkpoint (start := 35232) (fuel := 96) (before := (53595361, 53598757))
    (by decide) checkpoint_35232 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_35424 : Certified 35424 (53566539, 53569952) :=
  next_checkpoint (start := 35328) (fuel := 96) (before := (53580171, 53583575))
    (by decide) checkpoint_35328 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_35428 : Certified 35428 (53566539, 53569952) :=
  next_checkpoint (start := 35424) (fuel := 4) (before := (53566539, 53569952))
    (by decide) checkpoint_35424 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_35520 : Certified 35520 (53555964, 53559384) :=
  next_checkpoint (start := 35428) (fuel := 92) (before := (53566539, 53569952))
    (by decide) checkpoint_35428 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_35616 : Certified 35616 (53537887, 53541319) :=
  next_checkpoint (start := 35520) (fuel := 96) (before := (53555964, 53559384))
    (by decide) checkpoint_35520 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_35712 : Certified 35712 (53533381, 53536816) :=
  next_checkpoint (start := 35616) (fuel := 96) (before := (53537887, 53541319))
    (by decide) checkpoint_35616 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_35808 : Certified 35808 (53519906, 53523350) :=
  next_checkpoint (start := 35712) (fuel := 96) (before := (53533381, 53536816))
    (by decide) checkpoint_35712 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_35904 : Certified 35904 (53504977, 53508431) :=
  next_checkpoint (start := 35808) (fuel := 96) (before := (53519906, 53523350))
    (by decide) checkpoint_35808 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_36000 : Certified 36000 (53490096, 53493556) :=
  next_checkpoint (start := 35904) (fuel := 96) (before := (53504977, 53508431))
    (by decide) checkpoint_35904 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_36096 : Certified 36096 (53476734, 53480203) :=
  next_checkpoint (start := 36000) (fuel := 96) (before := (53490096, 53493556))
    (by decide) checkpoint_36000 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_36192 : Certified 36192 (53463414, 53466891) :=
  next_checkpoint (start := 36096) (fuel := 96) (before := (53476734, 53480203))
    (by decide) checkpoint_36096 (by rfl)

set_option maxRecDepth 4096 in
private theorem checkpoint_36288 : Certified 36288 (53451610, 53455095) :=
  next_checkpoint (start := 36192) (fuel := 96) (before := (53463414, 53466891))
    (by decide) checkpoint_36192 (by rfl)

private theorem log_2 : (693146/1000000 : ℝ) ≤ Real.log 2 ∧
    Real.log 2 ≤ (693149/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (0/1 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (0/1 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(0/1 : ℝ))/(1-(0/1 : ℝ)) = (2 : ℝ)/2^1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_3 : (1098611/1000000 : ℝ) ≤ Real.log 3 ∧
    Real.log 3 ≤ (1098614/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(1/5 : ℝ))/(1-(1/5 : ℝ)) = (3 : ℝ)/2^1 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_4 : (1386293/1000000 : ℝ) ≤ Real.log 4 ∧
    Real.log 4 ≤ (1386296/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (0/1 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (0/1 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(0/1 : ℝ))/(1-(0/1 : ℝ)) = (4 : ℝ)/2^2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_5 : (1609436/1000000 : ℝ) ≤ Real.log 5 ∧
    Real.log 5 ≤ (1609439/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1/9 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (1/9 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(1/9 : ℝ))/(1-(1/9 : ℝ)) = (5 : ℝ)/2^2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_6 : (1791758/1000000 : ℝ) ≤ Real.log 6 ∧
    Real.log 6 ≤ (1791761/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(1/5 : ℝ))/(1-(1/5 : ℝ)) = (6 : ℝ)/2^2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_7 : (1945909/1000000 : ℝ) ≤ Real.log 7 ∧
    Real.log 7 ≤ (1945912/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (3/11 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (3/11 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(3/11 : ℝ))/(1-(3/11 : ℝ)) = (7 : ℝ)/2^2 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_8 : (2079440/1000000 : ℝ) ≤ Real.log 8 ∧
    Real.log 8 ≤ (2079443/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (0/1 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (0/1 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(0/1 : ℝ))/(1-(0/1 : ℝ)) = (8 : ℝ)/2^3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_9 : (2197223/1000000 : ℝ) ≤ Real.log 9 ∧
    Real.log 9 ≤ (2197226/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1/17 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (1/17 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(1/17 : ℝ))/(1-(1/17 : ℝ)) = (9 : ℝ)/2^3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_10 : (2302584/1000000 : ℝ) ≤ Real.log 10 ∧
    Real.log 10 ≤ (2302587/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1/9 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (1/9 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(1/9 : ℝ))/(1-(1/9 : ℝ)) = (10 : ℝ)/2^3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_12 : (2484905/1000000 : ℝ) ≤ Real.log 12 ∧
    Real.log 12 ≤ (2484908/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (1/5 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(1/5 : ℝ))/(1-(1/5 : ℝ)) = (12 : ℝ)/2^3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_14 : (2639056/1000000 : ℝ) ≤ Real.log 14 ∧
    Real.log 14 ≤ (2639059/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (3/11 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (3/11 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(3/11 : ℝ))/(1-(3/11 : ℝ)) = (14 : ℝ)/2^3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_16 : (2772587/1000000 : ℝ) ≤ Real.log 16 ∧
    Real.log 16 ≤ (2772590/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (0/1 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (0/1 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(0/1 : ℝ))/(1-(0/1 : ℝ)) = (16 : ℝ)/2^4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_19 : (2944437/1000000 : ℝ) ≤ Real.log 19 ∧
    Real.log 19 ≤ (2944440/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (3/35 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (3/35 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(3/35 : ℝ))/(1-(3/35 : ℝ)) = (19 : ℝ)/2^4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_22 : (3091041/1000000 : ℝ) ≤ Real.log 22 ∧
    Real.log 22 ≤ (3091044/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (3/19 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (3/19 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(3/19 : ℝ))/(1-(3/19 : ℝ)) = (22 : ℝ)/2^4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_26 : (3258095/1000000 : ℝ) ≤ Real.log 26 ∧
    Real.log 26 ≤ (3258098/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (5/21 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (5/21 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(5/21 : ℝ))/(1-(5/21 : ℝ)) = (26 : ℝ)/2^4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_31 : (3433986/1000000 : ℝ) ≤ Real.log 31 ∧
    Real.log 31 ≤ (3433989/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (15/47 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (15/47 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(15/47 : ℝ))/(1-(15/47 : ℝ)) = (31 : ℝ)/2^4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_37 : (3610916/1000000 : ℝ) ≤ Real.log 37 ∧
    Real.log 37 ≤ (3610919/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (5/69 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (5/69 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(5/69 : ℝ))/(1-(5/69 : ℝ)) = (37 : ℝ)/2^5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_44 : (3784188/1000000 : ℝ) ≤ Real.log 44 ∧
    Real.log 44 ≤ (3784191/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (3/19 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (3/19 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(3/19 : ℝ))/(1-(3/19 : ℝ)) = (44 : ℝ)/2^5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_52 : (3951242/1000000 : ℝ) ≤ Real.log 52 ∧
    Real.log 52 ≤ (3951245/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (5/21 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (5/21 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(5/21 : ℝ))/(1-(5/21 : ℝ)) = (52 : ℝ)/2^5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_62 : (4127133/1000000 : ℝ) ≤ Real.log 62 ∧
    Real.log 62 ≤ (4127136/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (15/47 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (15/47 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(15/47 : ℝ))/(1-(15/47 : ℝ)) = (62 : ℝ)/2^5 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_74 : (4304064/1000000 : ℝ) ≤ Real.log 74 ∧
    Real.log 74 ≤ (4304067/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (5/69 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (5/69 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(5/69 : ℝ))/(1-(5/69 : ℝ)) = (74 : ℝ)/2^6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_88 : (4477335/1000000 : ℝ) ≤ Real.log 88 ∧
    Real.log 88 ≤ (4477338/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (3/19 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (3/19 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(3/19 : ℝ))/(1-(3/19 : ℝ)) = (88 : ℝ)/2^6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_105 : (4653959/1000000 : ℝ) ≤ Real.log 105 ∧
    Real.log 105 ≤ (4653962/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (41/169 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (41/169 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(41/169 : ℝ))/(1-(41/169 : ℝ)) = (105 : ℝ)/2^6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_126 : (4836280/1000000 : ℝ) ≤ Real.log 126 ∧
    Real.log 126 ≤ (4836283/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (31/95 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (31/95 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(31/95 : ℝ))/(1-(31/95 : ℝ)) = (126 : ℝ)/2^6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_151 : (5017278/1000000 : ℝ) ≤ Real.log 151 ∧
    Real.log 151 ≤ (5017281/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (23/279 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (23/279 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(23/279 : ℝ))/(1-(23/279 : ℝ)) = (151 : ℝ)/2^7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_181 : (5198496/1000000 : ℝ) ≤ Real.log 181 ∧
    Real.log 181 ≤ (5198499/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (53/309 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (53/309 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(53/309 : ℝ))/(1-(53/309 : ℝ)) = (181 : ℝ)/2^7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_217 : (5379896/1000000 : ℝ) ≤ Real.log 217 ∧
    Real.log 217 ≤ (5379899/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (89/345 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (89/345 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(89/345 : ℝ))/(1-(89/345 : ℝ)) = (217 : ℝ)/2^7 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_260 : (5560680/1000000 : ℝ) ≤ Real.log 260 ∧
    Real.log 260 ≤ (5560683/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1/129 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (1/129 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(1/129 : ℝ))/(1-(1/129 : ℝ)) = (260 : ℝ)/2^8 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_312 : (5743002/1000000 : ℝ) ≤ Real.log 312 ∧
    Real.log 312 ≤ (5743005/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (7/71 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (7/71 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(7/71 : ℝ))/(1-(7/71 : ℝ)) = (312 : ℝ)/2^8 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_374 : (5924254/1000000 : ℝ) ≤ Real.log 374 ∧
    Real.log 374 ≤ (5924257/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (59/315 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (59/315 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(59/315 : ℝ))/(1-(59/315 : ℝ)) = (374 : ℝ)/2^8 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_448 : (6104792/1000000 : ℝ) ≤ Real.log 448 ∧
    Real.log 448 ≤ (6104795/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (3/11 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (3/11 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(3/11 : ℝ))/(1-(3/11 : ℝ)) = (448 : ℝ)/2^8 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_537 : (6285997/1000000 : ℝ) ≤ Real.log 537 ∧
    Real.log 537 ≤ (6286000/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (25/1049 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (25/1049 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(25/1049 : ℝ))/(1-(25/1049 : ℝ)) = (537 : ℝ)/2^9 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_644 : (6467697/1000000 : ℝ) ≤ Real.log 644 ∧
    Real.log 644 ≤ (6467700/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (33/289 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (33/289 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(33/289 : ℝ))/(1-(33/289 : ℝ)) = (644 : ℝ)/2^9 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_772 : (6648983/1000000 : ℝ) ≤ Real.log 772 ∧
    Real.log 772 ≤ (6648986/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (65/321 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (65/321 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(65/321 : ℝ))/(1-(65/321 : ℝ)) = (772 : ℝ)/2^9 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_926 : (6830873/1000000 : ℝ) ≤ Real.log 926 ∧
    Real.log 926 ≤ (6830876/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (207/719 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (207/719 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(207/719 : ℝ))/(1-(207/719 : ℝ)) = (926 : ℝ)/2^9 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_1111 : (7013014/1000000 : ℝ) ≤ Real.log 1111 ∧
    Real.log 1111 ≤ (7013017/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (87/2135 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (87/2135 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(87/2135 : ℝ))/(1-(87/2135 : ℝ)) = (1111 : ℝ)/2^10 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_1333 : (7195186/1000000 : ℝ) ≤ Real.log 1333 ∧
    Real.log 1333 ≤ (7195189/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (309/2357 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (309/2357 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(309/2357 : ℝ))/(1-(309/2357 : ℝ)) = (1333 : ℝ)/2^10 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_1599 : (7377132/1000000 : ℝ) ≤ Real.log 1599 ∧
    Real.log 1599 ≤ (7377135/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (575/2623 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (575/2623 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(575/2623 : ℝ))/(1-(575/2623 : ℝ)) = (1599 : ℝ)/2^10 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_1918 : (7559037/1000000 : ℝ) ≤ Real.log 1918 ∧
    Real.log 1918 ≤ (7559040/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (447/1471 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (447/1471 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(447/1471 : ℝ))/(1-(447/1471 : ℝ)) = (1918 : ℝ)/2^10 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_2301 : (7741098/1000000 : ℝ) ≤ Real.log 2301 ∧
    Real.log 2301 ≤ (7741101/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (253/4349 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (253/4349 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(253/4349 : ℝ))/(1-(253/4349 : ℝ)) = (2301 : ℝ)/2^11 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_2761 : (7923347/1000000 : ℝ) ≤ Real.log 2761 ∧
    Real.log 2761 ≤ (7923350/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (713/4809 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (713/4809 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(713/4809 : ℝ))/(1-(713/4809 : ℝ)) = (2761 : ℝ)/2^11 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_3313 : (8105608/1000000 : ℝ) ≤ Real.log 3313 ∧
    Real.log 3313 ≤ (8105611/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1265/5361 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (1265/5361 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(1265/5361 : ℝ))/(1-(1265/5361 : ℝ)) = (3313 : ℝ)/2^11 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_3975 : (8287779/1000000 : ℝ) ≤ Real.log 3975 ∧
    Real.log 3975 ≤ (8287782/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1927/6023 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (1927/6023 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(1927/6023 : ℝ))/(1-(1927/6023 : ℝ)) = (3975 : ℝ)/2^11 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_4770 : (8470100/1000000 : ℝ) ≤ Real.log 4770 ∧
    Real.log 4770 ≤ (8470103/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (337/4433 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (337/4433 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(337/4433 : ℝ))/(1-(337/4433 : ℝ)) = (4770 : ℝ)/2^12 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_5724 : (8652422/1000000 : ℝ) ≤ Real.log 5724 ∧
    Real.log 5724 ≤ (8652425/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (407/2455 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (407/2455 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(407/2455 : ℝ))/(1-(407/2455 : ℝ)) = (5724 : ℝ)/2^12 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_6868 : (8834627/1000000 : ℝ) ≤ Real.log 6868 ∧
    Real.log 6868 ≤ (8834630/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (693/2741 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (693/2741 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(693/2741 : ℝ))/(1-(693/2741 : ℝ)) = (6868 : ℝ)/2^12 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_8241 : (9016875/1000000 : ℝ) ≤ Real.log 8241 ∧
    Real.log 8241 ≤ (9016878/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (49/16433 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (49/16433 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(49/16433 : ℝ))/(1-(49/16433 : ℝ)) = (8241 : ℝ)/2^13 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_9889 : (9199177/1000000 : ℝ) ≤ Real.log 9889 ∧
    Real.log 9889 ≤ (9199180/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1697/18081 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (1697/18081 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(1697/18081 : ℝ))/(1-(1697/18081 : ℝ)) = (9889 : ℝ)/2^13 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_11866 : (9381431/1000000 : ℝ) ≤ Real.log 11866 ∧
    Real.log 11866 ≤ (9381434/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (1837/10029 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (1837/10029 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(1837/10029 : ℝ))/(1-(1837/10029 : ℝ)) = (11866 : ℝ)/2^13 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_14239 : (9563738/1000000 : ℝ) ≤ Real.log 14239 ∧
    Real.log 14239 ≤ (9563741/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (6047/22431 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (6047/22431 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(6047/22431 : ℝ))/(1-(6047/22431 : ℝ)) = (14239 : ℝ)/2^13 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_17086 : (9746013/1000000 : ℝ) ≤ Real.log 17086 ∧
    Real.log 17086 ≤ (9746016/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (351/16735 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (351/16735 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(351/16735 : ℝ))/(1-(351/16735 : ℝ)) = (17086 : ℝ)/2^14 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_20503 : (9928325/1000000 : ℝ) ≤ Real.log 20503 ∧
    Real.log 20503 ≤ (9928328/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (4119/36887 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (4119/36887 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(4119/36887 : ℝ))/(1-(4119/36887 : ℝ)) = (20503 : ℝ)/2^14 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_24603 : (10110622/1000000 : ℝ) ≤ Real.log 24603 ∧
    Real.log 24603 ≤ (10110625/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (8219/40987 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (8219/40987 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(8219/40987 : ℝ))/(1-(8219/40987 : ℝ)) = (24603 : ℝ)/2^14 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_29523 : (10292923/1000000 : ℝ) ≤ Real.log 29523 ∧
    Real.log 29523 ≤ (10292926/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (13139/45907 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (13139/45907 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(13139/45907 : ℝ))/(1-(13139/45907 : ℝ)) = (29523 : ℝ)/2^14 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_35427 : (10475228/1000000 : ℝ) ≤ Real.log 35427 ∧
    Real.log 35427 ≤ (10475231/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (2659/68195 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (2659/68195 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(2659/68195 : ℝ))/(1-(2659/68195 : ℝ)) = (35427 : ℝ)/2^15 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem log_36287 : (10499213/1000000 : ℝ) ≤ Real.log 36287 ∧
    Real.log 36287 ≤ (10499216/1000000 : ℝ) := by
  have hlo := Real.sum_range_le_log_div (x := (3519/69055 : ℝ)) (by norm_num) (by norm_num) 8
  have hhi := Real.log_div_le_sum_range_add (x := (3519/69055 : ℝ)) (by norm_num) (by norm_num) 8
  rw [show (1+(3519/69055 : ℝ))/(1-(3519/69055 : ℝ)) = (36287 : ℝ)/2^15 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at hlo hhi
  norm_num [Finset.sum_range_succ] at hlo hhi
  constructor
  · linarith only [hlo, Real.log_two_gt_d9]
  · linarith only [hhi, Real.log_two_lt_d9]

private theorem band_0 : ∀ n, 2 ≤ n → n ≤ 3 → ProductBoundAt n :=
  interval_product_bound (loP := 333333333/1000000000) (hiP := 500000000/1000000000)
    (loL := 693146/1000000) (hiL := 1098614/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_4.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_3.2)
    log_2.1 log_3.2 (by norm_num) (by norm_num)

private theorem covered_0 : ∀ n, 2 ≤ n → n ≤ 3 → ProductBoundAt n := band_0

private theorem band_1 : ∀ n, 3 ≤ n → n ≤ 4 → ProductBoundAt n :=
  interval_product_bound (loP := 333333333/1000000000) (hiP := 333333334/1000000000)
    (loL := 1098611/1000000) (hiL := 1386296/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_5.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_4.2)
    log_3.1 log_4.2 (by norm_num) (by norm_num)

private theorem covered_1 : ∀ n, 2 ≤ n → n ≤ 4 → ProductBoundAt n := extend covered_0 band_1

private theorem band_2 : ∀ n, 4 ≤ n → n ≤ 5 → ProductBoundAt n :=
  interval_product_bound (loP := 266666666/1000000000) (hiP := 333333334/1000000000)
    (loL := 1386293/1000000) (hiL := 1609439/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_6.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_5.2)
    log_4.1 log_5.2 (by norm_num) (by norm_num)

private theorem covered_2 : ∀ n, 2 ≤ n → n ≤ 5 → ProductBoundAt n := extend covered_1 band_2

private theorem band_3 : ∀ n, 5 ≤ n → n ≤ 6 → ProductBoundAt n :=
  interval_product_bound (loP := 266666666/1000000000) (hiP := 266666668/1000000000)
    (loL := 1609436/1000000) (hiL := 1791761/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_7.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_6.2)
    log_5.1 log_6.2 (by norm_num) (by norm_num)

private theorem covered_3 : ∀ n, 2 ≤ n → n ≤ 6 → ProductBoundAt n := extend covered_2 band_3

private theorem band_4 : ∀ n, 6 ≤ n → n ≤ 7 → ProductBoundAt n :=
  interval_product_bound (loP := 228571428/1000000000) (hiP := 266666668/1000000000)
    (loL := 1791758/1000000) (hiL := 1945912/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_8.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_7.2)
    log_6.1 log_7.2 (by norm_num) (by norm_num)

private theorem covered_4 : ∀ n, 2 ≤ n → n ≤ 7 → ProductBoundAt n := extend covered_3 band_4

private theorem band_5 : ∀ n, 7 ≤ n → n ≤ 8 → ProductBoundAt n :=
  interval_product_bound (loP := 228571428/1000000000) (hiP := 228571430/1000000000)
    (loL := 1945909/1000000) (hiL := 2079443/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_9.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_8.2)
    log_7.1 log_8.2 (by norm_num) (by norm_num)

private theorem covered_5 : ∀ n, 2 ≤ n → n ≤ 8 → ProductBoundAt n := extend covered_4 band_5

private theorem band_6 : ∀ n, 8 ≤ n → n ≤ 9 → ProductBoundAt n :=
  interval_product_bound (loP := 228571428/1000000000) (hiP := 228571430/1000000000)
    (loL := 2079440/1000000) (hiL := 2197226/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_10.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_9.2)
    log_8.1 log_9.2 (by norm_num) (by norm_num)

private theorem covered_6 : ∀ n, 2 ≤ n → n ≤ 9 → ProductBoundAt n := extend covered_5 band_6

private theorem band_7 : ∀ n, 9 ≤ n → n ≤ 10 → ProductBoundAt n :=
  interval_product_bound (loP := 228571428/1000000000) (hiP := 228571430/1000000000)
    (loL := 2197223/1000000) (hiL := 2302587/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_11.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_10.2)
    log_9.1 log_10.2 (by norm_num) (by norm_num)

private theorem covered_7 : ∀ n, 2 ≤ n → n ≤ 10 → ProductBoundAt n := extend covered_6 band_7

private theorem band_8 : ∀ n, 10 ≤ n → n ≤ 12 → ProductBoundAt n :=
  interval_product_bound (loP := 207792207/1000000000) (hiP := 228571430/1000000000)
    (loL := 2302584/1000000) (hiL := 2484908/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_13.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_11.2)
    log_10.1 log_12.2 (by norm_num) (by norm_num)

private theorem covered_8 : ∀ n, 2 ≤ n → n ≤ 12 → ProductBoundAt n := extend covered_7 band_8

private theorem band_9 : ∀ n, 12 ≤ n → n ≤ 14 → ProductBoundAt n :=
  interval_product_bound (loP := 191808191/1000000000) (hiP := 207792210/1000000000)
    (loL := 2484905/1000000) (hiL := 2639059/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_15.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_13.2)
    log_12.1 log_14.2 (by norm_num) (by norm_num)

private theorem covered_9 : ∀ n, 2 ≤ n → n ≤ 14 → ProductBoundAt n := extend covered_8 band_9

private theorem band_10 : ∀ n, 14 ≤ n → n ≤ 16 → ProductBoundAt n :=
  interval_product_bound (loP := 191808191/1000000000) (hiP := 191808194/1000000000)
    (loL := 2639056/1000000) (hiL := 2772590/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_17.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_15.2)
    log_14.1 log_16.2 (by norm_num) (by norm_num)

private theorem covered_10 : ∀ n, 2 ≤ n → n ≤ 16 → ProductBoundAt n := extend covered_9 band_10

private theorem band_11 : ∀ n, 16 ≤ n → n ≤ 19 → ProductBoundAt n :=
  interval_product_bound (loP := 171024021/1000000000) (hiP := 191808194/1000000000)
    (loL := 2772587/1000000) (hiL := 2944440/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_20.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_17.2)
    log_16.1 log_19.2 (by norm_num) (by norm_num)

private theorem covered_11 : ∀ n, 2 ≤ n → n ≤ 19 → ProductBoundAt n := extend covered_10 band_11

private theorem band_12 : ∀ n, 19 ≤ n → n ≤ 22 → ProductBoundAt n :=
  interval_product_bound (loP := 171024021/1000000000) (hiP := 171024026/1000000000)
    (loL := 2944437/1000000) (hiL := 3091044/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_23.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_20.2)
    log_19.1 log_22.2 (by norm_num) (by norm_num)

private theorem covered_12 : ∀ n, 2 ≤ n → n ≤ 22 → ProductBoundAt n := extend covered_11 band_12

private theorem band_13 : ∀ n, 22 ≤ n → n ≤ 26 → ProductBoundAt n :=
  interval_product_bound (loP := 163588194/1000000000) (hiP := 171024026/1000000000)
    (loL := 3091041/1000000) (hiL := 3258098/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_27.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_23.2)
    log_22.1 log_26.2 (by norm_num) (by norm_num)

private theorem covered_13 : ∀ n, 2 ≤ n → n ≤ 26 → ProductBoundAt n := extend covered_12 band_13

private theorem band_14 : ∀ n, 26 ≤ n → n ≤ 31 → ProductBoundAt n :=
  interval_product_bound (loP := 152852149/1000000000) (hiP := 163588199/1000000000)
    (loL := 3258095/1000000) (hiL := 3433989/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_32.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_27.2)
    log_26.1 log_31.2 (by norm_num) (by norm_num)

private theorem covered_14 : ∀ n, 2 ≤ n → n ≤ 31 → ProductBoundAt n := extend covered_13 band_14

private theorem band_15 : ∀ n, 31 ≤ n → n ≤ 37 → ProductBoundAt n :=
  interval_product_bound (loP := 148721009/1000000000) (hiP := 152852156/1000000000)
    (loL := 3433986/1000000) (hiL := 3610919/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_38.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_32.2)
    log_31.1 log_37.2 (by norm_num) (by norm_num)

private theorem covered_15 : ∀ n, 2 ≤ n → n ≤ 37 → ProductBoundAt n := extend covered_14 band_15

private theorem band_16 : ∀ n, 37 ≤ n → n ≤ 44 → ProductBoundAt n :=
  interval_product_bound (loP := 141719395/1000000000) (hiP := 148721017/1000000000)
    (loL := 3610916/1000000) (hiL := 3784191/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_45.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_38.2)
    log_37.1 log_44.2 (by norm_num) (by norm_num)

private theorem covered_16 : ∀ n, 2 ≤ n → n ≤ 44 → ProductBoundAt n := extend covered_15 band_16

private theorem band_17 : ∀ n, 44 ≤ n → n ≤ 52 → ProductBoundAt n :=
  interval_product_bound (loP := 138704088/1000000000) (hiP := 141719405/1000000000)
    (loL := 3784188/1000000) (hiL := 3951245/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_53.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_45.2)
    log_44.1 log_52.2 (by norm_num) (by norm_num)

private theorem covered_17 : ∀ n, 2 ≤ n → n ≤ 52 → ProductBoundAt n := extend covered_16 band_17

private theorem band_18 : ∀ n, 52 ≤ n → n ≤ 62 → ProductBoundAt n :=
  interval_product_bound (loP := 131587346/1000000000) (hiP := 138704099/1000000000)
    (loL := 3951242/1000000) (hiL := 4127136/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_63.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_53.2)
    log_52.1 log_62.2 (by norm_num) (by norm_num)

private theorem covered_18 : ∀ n, 2 ≤ n → n ≤ 62 → ProductBoundAt n := extend covered_17 band_18

private theorem band_19 : ∀ n, 62 ≤ n → n ≤ 74 → ProductBoundAt n :=
  interval_product_bound (loP := 126047019/1000000000) (hiP := 131587359/1000000000)
    (loL := 4127133/1000000) (hiL := 4304067/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_75.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_63.2)
    log_62.1 log_74.2 (by norm_num) (by norm_num)

private theorem covered_19 : ∀ n, 2 ≤ n → n ≤ 74 → ProductBoundAt n := extend covered_18 band_19

private theorem band_20 : ∀ n, 74 ≤ n → n ≤ 88 → ProductBoundAt n :=
  interval_product_bound (loP := 122952071/1000000000) (hiP := 126047035/1000000000)
    (loL := 4304064/1000000) (hiL := 4477338/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_89.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_75.2)
    log_74.1 log_88.2 (by norm_num) (by norm_num)

private theorem covered_20 : ∀ n, 2 ≤ n → n ≤ 88 → ProductBoundAt n := extend covered_19 band_20

private theorem band_21 : ∀ n, 88 ≤ n → n ≤ 105 → ProductBoundAt n :=
  interval_product_bound (loP := 117969456/1000000000) (hiP := 122952088/1000000000)
    (loL := 4477335/1000000) (hiL := 4653962/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_106.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_89.2)
    log_88.1 log_105.2 (by norm_num) (by norm_num)

private theorem covered_21 : ∀ n, 2 ≤ n → n ≤ 105 → ProductBoundAt n := extend covered_20 band_21

private theorem band_22 : ∀ n, 105 ≤ n → n ≤ 126 → ProductBoundAt n :=
  interval_product_bound (loP := 114770030/1000000000) (hiP := 117969476/1000000000)
    (loL := 4653959/1000000) (hiL := 4836283/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_127.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_106.2)
    log_105.1 log_126.2 (by norm_num) (by norm_num)

private theorem covered_22 : ∀ n, 2 ≤ n → n ≤ 126 → ProductBoundAt n := extend covered_21 band_22

private theorem band_23 : ∀ n, 126 ≤ n → n ≤ 151 → ProductBoundAt n :=
  interval_product_bound (loP := 109885338/1000000000) (hiP := 114770053/1000000000)
    (loL := 4836280/1000000) (hiL := 5017281/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_152.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_127.2)
    log_126.1 log_151.2 (by norm_num) (by norm_num)

private theorem covered_23 : ∀ n, 2 ≤ n → n ≤ 151 → ProductBoundAt n := extend covered_22 band_23

private theorem band_24 : ∀ n, 151 ≤ n → n ≤ 181 → ProductBoundAt n :=
  interval_product_bound (loP := 106053977/1000000000) (hiP := 109885366/1000000000)
    (loL := 5017278/1000000) (hiL := 5198499/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_182.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_152.2)
    log_151.1 log_181.2 (by norm_num) (by norm_num)

private theorem covered_24 : ∀ n, 2 ≤ n → n ≤ 181 → ProductBoundAt n := extend covered_23 band_24

private theorem band_25 : ∀ n, 181 ≤ n → n ≤ 217 → ProductBoundAt n :=
  interval_product_bound (loP := 103402229/1000000000) (hiP := 106054009/1000000000)
    (loL := 5198496/1000000) (hiL := 5379899/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_218.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_182.2)
    log_181.1 log_217.2 (by norm_num) (by norm_num)

private theorem covered_25 : ∀ n, 2 ≤ n → n ≤ 217 → ProductBoundAt n := extend covered_24 band_25

private theorem band_26 : ∀ n, 217 ≤ n → n ≤ 260 → ProductBoundAt n :=
  interval_product_bound (loP := 99962794/1000000000) (hiP := 103402266/1000000000)
    (loL := 5379896/1000000) (hiL := 5560683/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_261.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_218.2)
    log_217.1 log_260.2 (by norm_num) (by norm_num)

private theorem covered_26 : ∀ n, 2 ≤ n → n ≤ 260 → ProductBoundAt n := extend covered_25 band_26

private theorem band_27 : ∀ n, 260 ≤ n → n ≤ 312 → ProductBoundAt n :=
  interval_product_bound (loP := 96828718/1000000000) (hiP := 99962838/1000000000)
    (loL := 5560680/1000000) (hiL := 5743005/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_313.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_261.2)
    log_260.1 log_312.2 (by norm_num) (by norm_num)

private theorem covered_27 : ∀ n, 2 ≤ n → n ≤ 312 → ProductBoundAt n := extend covered_26 band_27

private theorem band_28 : ∀ n, 312 ≤ n → n ≤ 374 → ProductBoundAt n :=
  interval_product_bound (loP := 94046722/1000000000) (hiP := 96828770/1000000000)
    (loL := 5743002/1000000) (hiL := 5924257/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_375.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_313.2)
    log_312.1 log_374.2 (by norm_num) (by norm_num)

private theorem covered_28 : ∀ n, 2 ≤ n → n ≤ 374 → ProductBoundAt n := extend covered_27 band_28

private theorem band_29 : ∀ n, 374 ≤ n → n ≤ 448 → ProductBoundAt n :=
  interval_product_bound (loP := 91336574/1000000000) (hiP := 94046783/1000000000)
    (loL := 5924254/1000000) (hiL := 6104795/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_449.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_375.2)
    log_374.1 log_448.2 (by norm_num) (by norm_num)

private theorem covered_29 : ∀ n, 2 ≤ n → n ≤ 448 → ProductBoundAt n := extend covered_28 band_29

private theorem band_30 : ∀ n, 448 ≤ n → n ≤ 537 → ProductBoundAt n :=
  interval_product_bound (loP := 88914193/1000000000) (hiP := 91336645/1000000000)
    (loL := 6104792/1000000) (hiL := 6286000/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_538.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_449.2)
    log_448.1 log_537.2 (by norm_num) (by norm_num)

private theorem covered_30 : ∀ n, 2 ≤ n → n ≤ 537 → ProductBoundAt n := extend covered_29 band_30

private theorem band_31 : ∀ n, 537 ≤ n → n ≤ 644 → ProductBoundAt n :=
  interval_product_bound (loP := 86247193/1000000000) (hiP := 88914276/1000000000)
    (loL := 6285997/1000000) (hiL := 6467700/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_645.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_538.2)
    log_537.1 log_644.2 (by norm_num) (by norm_num)

private theorem covered_31 : ∀ n, 2 ≤ n → n ≤ 644 → ProductBoundAt n := extend covered_30 band_31

private theorem band_32 : ∀ n, 644 ≤ n → n ≤ 772 → ProductBoundAt n :=
  interval_product_bound (loP := 83955174/1000000000) (hiP := 86247294/1000000000)
    (loL := 6467697/1000000) (hiL := 6648986/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_773.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_645.2)
    log_644.1 log_772.2 (by norm_num) (by norm_num)

private theorem covered_32 : ∀ n, 2 ≤ n → n ≤ 772 → ProductBoundAt n := extend covered_31 band_32

private theorem band_33 : ∀ n, 772 ≤ n → n ≤ 926 → ProductBoundAt n :=
  interval_product_bound (loP := 81896307/1000000000) (hiP := 83955291/1000000000)
    (loL := 6648983/1000000) (hiL := 6830876/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_927.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_773.2)
    log_772.1 log_926.2 (by norm_num) (by norm_num)

private theorem covered_33 : ∀ n, 2 ≤ n → n ≤ 926 → ProductBoundAt n := extend covered_32 band_33

private theorem band_34 : ∀ n, 926 ≤ n → n ≤ 1111 → ProductBoundAt n :=
  interval_product_bound (loP := 79597033/1000000000) (hiP := 81896441/1000000000)
    (loL := 6830873/1000000) (hiL := 7013017/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_1112.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_927.2)
    log_926.1 log_1111.2 (by norm_num) (by norm_num)

private theorem covered_34 : ∀ n, 2 ≤ n → n ≤ 1111 → ProductBoundAt n := extend covered_33 band_34

private theorem band_35 : ∀ n, 1111 ≤ n → n ≤ 1333 → ProductBoundAt n :=
  interval_product_bound (loP := 77614638/1000000000) (hiP := 79597192/1000000000)
    (loL := 7013014/1000000) (hiL := 7195189/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_1334.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_1112.2)
    log_1111.1 log_1333.2 (by norm_num) (by norm_num)

private theorem covered_35 : ∀ n, 2 ≤ n → n ≤ 1333 → ProductBoundAt n := extend covered_34 band_35

private theorem band_36 : ∀ n, 1333 ≤ n → n ≤ 1599 → ProductBoundAt n :=
  interval_product_bound (loP := 75847743/1000000000) (hiP := 77614825/1000000000)
    (loL := 7195186/1000000) (hiL := 7377135/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_1600.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_1334.2)
    log_1333.1 log_1599.2 (by norm_num) (by norm_num)

private theorem covered_36 : ∀ n, 2 ≤ n → n ≤ 1599 → ProductBoundAt n := extend covered_35 band_36

private theorem band_37 : ∀ n, 1599 ≤ n → n ≤ 1918 → ProductBoundAt n :=
  interval_product_bound (loP := 74046704/1000000000) (hiP := 75847960/1000000000)
    (loL := 7377132/1000000) (hiL := 7559040/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_1919.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_1600.2)
    log_1599.1 log_1918.2 (by norm_num) (by norm_num)

private theorem covered_37 : ∀ n, 2 ≤ n → n ≤ 1918 → ProductBoundAt n := extend covered_36 band_37

private theorem band_38 : ∀ n, 1918 ≤ n → n ≤ 2301 → ProductBoundAt n :=
  interval_product_bound (loP := 72345749/1000000000) (hiP := 74046958/1000000000)
    (loL := 7559037/1000000) (hiL := 7741101/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_2302.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_1919.2)
    log_1918.1 log_2301.2 (by norm_num) (by norm_num)

private theorem covered_38 : ∀ n, 2 ≤ n → n ≤ 2301 → ProductBoundAt n := extend covered_37 band_38

private theorem band_39 : ∀ n, 2301 ≤ n → n ≤ 2761 → ProductBoundAt n :=
  interval_product_bound (loP := 70650847/1000000000) (hiP := 72346044/1000000000)
    (loL := 7741098/1000000) (hiL := 7923350/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_2762.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_2302.2)
    log_2301.1 log_2761.2 (by norm_num) (by norm_num)

private theorem covered_39 : ∀ n, 2 ≤ n → n ≤ 2761 → ProductBoundAt n := extend covered_38 band_39

private theorem band_40 : ∀ n, 2761 ≤ n → n ≤ 3313 → ProductBoundAt n :=
  interval_product_bound (loP := 69171707/1000000000) (hiP := 70651191/1000000000)
    (loL := 7923347/1000000) (hiL := 8105611/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_3314.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_2762.2)
    log_2761.1 log_3313.2 (by norm_num) (by norm_num)

private theorem covered_40 : ∀ n, 2 ≤ n → n ≤ 3313 → ProductBoundAt n := extend covered_39 band_40

private theorem band_41 : ∀ n, 3313 ≤ n → n ≤ 3975 → ProductBoundAt n :=
  interval_product_bound (loP := 67607198/1000000000) (hiP := 69172112/1000000000)
    (loL := 8105608/1000000) (hiL := 8287782/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_3976.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_3314.2)
    log_3313.1 log_3975.2 (by norm_num) (by norm_num)

private theorem covered_41 : ∀ n, 2 ≤ n → n ≤ 3975 → ProductBoundAt n := extend covered_40 band_41

private theorem band_42 : ∀ n, 3975 ≤ n → n ≤ 4770 → ProductBoundAt n :=
  interval_product_bound (loP := 66193325/1000000000) (hiP := 67607677/1000000000)
    (loL := 8287779/1000000) (hiL := 8470103/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_4771.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_3976.2)
    log_3975.1 log_4770.2 (by norm_num) (by norm_num)

private theorem covered_42 : ∀ n, 2 ≤ n → n ≤ 4770 → ProductBoundAt n := extend covered_41 band_42

private theorem band_43 : ∀ n, 4770 ≤ n → n ≤ 5724 → ProductBoundAt n :=
  interval_product_bound (loP := 64792220/1000000000) (hiP := 66193883/1000000000)
    (loL := 8470100/1000000) (hiL := 8652425/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_5725.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_4771.2)
    log_4770.1 log_5724.2 (by norm_num) (by norm_num)

private theorem covered_43 : ∀ n, 2 ≤ n → n ≤ 5724 → ProductBoundAt n := extend covered_42 band_43

private theorem band_44 : ∀ n, 5724 ≤ n → n ≤ 6868 → ProductBoundAt n :=
  interval_product_bound (loP := 63463964/1000000000) (hiP := 64792883/1000000000)
    (loL := 8652422/1000000) (hiL := 8834630/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_6869.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_5725.2)
    log_5724.1 log_6868.2 (by norm_num) (by norm_num)

private theorem covered_44 : ∀ n, 2 ≤ n → n ≤ 6868 → ProductBoundAt n := extend covered_43 band_44

private theorem band_45 : ∀ n, 6868 ≤ n → n ≤ 8241 → ProductBoundAt n :=
  interval_product_bound (loP := 62204102/1000000000) (hiP := 63464743/1000000000)
    (loL := 8834627/1000000) (hiL := 9016878/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_8242.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_6869.2)
    log_6868.1 log_8241.2 (by norm_num) (by norm_num)

private theorem covered_45 : ∀ n, 2 ≤ n → n ≤ 8241 → ProductBoundAt n := extend covered_44 band_45

private theorem band_46 : ∀ n, 8241 ≤ n → n ≤ 9889 → ProductBoundAt n :=
  interval_product_bound (loP := 60939310/1000000000) (hiP := 62205016/1000000000)
    (loL := 9016875/1000000) (hiL := 9199180/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_9890.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_8242.2)
    log_8241.1 log_9889.2 (by norm_num) (by norm_num)

private theorem covered_46 : ∀ n, 2 ≤ n → n ≤ 9889 → ProductBoundAt n := extend covered_45 band_46

private theorem band_47 : ∀ n, 9889 ≤ n → n ≤ 11866 → ProductBoundAt n :=
  interval_product_bound (loP := 59814513/1000000000) (hiP := 60940394/1000000000)
    (loL := 9199177/1000000) (hiL := 9381434/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_11867.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_9890.2)
    log_9889.1 log_11866.2 (by norm_num) (by norm_num)

private theorem covered_47 : ∀ n, 2 ≤ n → n ≤ 11866 → ProductBoundAt n := extend covered_46 band_47

private theorem band_48 : ∀ n, 11866 ≤ n → n ≤ 14239 → ProductBoundAt n :=
  interval_product_bound (loP := 58673167/1000000000) (hiP := 59815778/1000000000)
    (loL := 9381431/1000000) (hiL := 9563741/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_14240.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_11867.2)
    log_11866.1 log_14239.2 (by norm_num) (by norm_num)

private theorem covered_48 : ∀ n, 2 ≤ n → n ≤ 14239 → ProductBoundAt n := extend covered_47 band_48

private theorem band_49 : ∀ n, 14239 ≤ n → n ≤ 17086 → ProductBoundAt n :=
  interval_product_bound (loP := 57565866/1000000000) (hiP := 58674658/1000000000)
    (loL := 9563738/1000000) (hiL := 9746016/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_17087.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_14240.2)
    log_14239.1 log_17086.2 (by norm_num) (by norm_num)

private theorem covered_49 : ∀ n, 2 ≤ n → n ≤ 17086 → ProductBoundAt n := extend covered_48 band_49

private theorem band_50 : ∀ n, 17086 ≤ n → n ≤ 20503 → ProductBoundAt n :=
  interval_product_bound (loP := 56518420/1000000000) (hiP := 57567629/1000000000)
    (loL := 9746013/1000000) (hiL := 9928328/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_20504.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_17087.2)
    log_17086.1 log_20503.2 (by norm_num) (by norm_num)

private theorem covered_50 : ∀ n, 2 ≤ n → n ≤ 20503 → ProductBoundAt n := extend covered_49 band_50

private theorem band_51 : ∀ n, 20503 ≤ n → n ≤ 24603 → ProductBoundAt n :=
  interval_product_bound (loP := 55489277/1000000000) (hiP := 56520492/1000000000)
    (loL := 9928325/1000000) (hiL := 10110625/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_24604.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_20504.2)
    log_20503.1 log_24603.2 (by norm_num) (by norm_num)

private theorem covered_51 : ∀ n, 2 ≤ n → n ≤ 24603 → ProductBoundAt n := extend covered_50 band_51

private theorem band_52 : ∀ n, 24603 ≤ n → n ≤ 29523 → ProductBoundAt n :=
  interval_product_bound (loP := 54515497/1000000000) (hiP := 55491723/1000000000)
    (loL := 10110622/1000000) (hiL := 10292926/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_29524.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_24604.2)
    log_24603.1 log_29523.2 (by norm_num) (by norm_num)

private theorem covered_52 : ∀ n, 2 ≤ n → n ≤ 29523 → ProductBoundAt n := extend covered_51 band_52

private theorem band_53 : ∀ n, 29523 ≤ n → n ≤ 35427 → ProductBoundAt n :=
  interval_product_bound (loP := 53566539/1000000000) (hiP := 54518382/1000000000)
    (loL := 10292923/1000000) (hiL := 10475231/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_35428.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_29524.2)
    log_29523.1 log_35427.2 (by norm_num) (by norm_num)

private theorem covered_53 : ∀ n, 2 ≤ n → n ≤ 35427 → ProductBoundAt n := extend covered_52 band_53

private theorem band_54 : ∀ n, 35427 ≤ n → n ≤ 36287 → ProductBoundAt n :=
  interval_product_bound (loP := 53451610/1000000000) (hiP := 53569952/1000000000)
    (loL := 10475228/1000000) (hiL := 10499216/1000000)
    (by decide) (by norm_num) (by norm_num)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_36288.1)
    (by simpa only [scale, Nat.cast_ofNat] using checkpoint_35428.2)
    log_35427.1 log_36287.2 (by norm_num) (by norm_num)

private theorem covered_54 : ∀ n, 2 ≤ n → n ≤ 36287 → ProductBoundAt n := extend covered_53 band_54

theorem product_through_36287 : ∀ n, 2 ≤ n → n ≤ 36287 → ProductBoundAt n :=
  covered_54

#print axioms product_through_36287

end ExplicitMertensDag.FiniteArithmetic

end MertensSource31

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-explicit-mertens-pnt`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-explicit-mertens-pnt/ (exclude .lake/) -/

namespace SharpBounds

/-- Grand Problem Specification — Explicit Mertens Third Theorem |∏_{p ≤ N} (1 − 1/p) − e^(−γ) / log N| ≤ 1 / (log N)² (`summit-explicit-mertens-pnt`):
    Build a complete, --trust=0 Lean 4 library of Rosser–Schoenfeld / Dusart / Broadbent explicit prime bounds.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-explicit-mertens-pnt/`. -/
def target_conjecture : Prop :=
  ∀ N : ℕ, 2 ≤ N → |(((Finset.Icc 2 N).filter Nat.Prime).prod (fun p => (1 : ℝ) - 1 / (p : ℝ))) - Real.exp (-Real.eulerMascheroniConstant) / Real.log (N : ℝ)| ≤ 1 / ((Real.log (N : ℝ)) ^ 2)

theorem target_theorem : target_conjecture := by
  intro N hN
  rw [← ExplicitMertensDag.FiniteArithmetic.prefix_eq_locked]
  by_cases h : N ≤ 36287
  · exact ExplicitMertensDag.FiniteArithmetic.product_through_36287 N hN h
  · exact ExplicitMertensDag.CoarseTail.product_tail N (by omega)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem

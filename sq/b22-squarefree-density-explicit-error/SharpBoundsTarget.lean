import Mathlib.Data.Nat.Factorization.Root
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.HurwitzZetaValues
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: explicit all-`x` squarefree counting error
    `|Q(x) - (6/π²) * x| ≤ C * √x` for all real `x ≥ 1`
    (Moser–MacLeod 1966: `C = 1`; global real-`x` floor `≈ 0.67909` near `x = 4⁻`). -/
def B22SquarefreeDensityExplicitErrorBound (C : ℝ) : Prop :=
  ∀ x : ℝ, 1 ≤ x →
    |(((Finset.Icc 1 (Nat.floor x)).filter Squarefree).card : ℝ) - (6 / Real.pi ^ 2) * x| ≤
      C * Real.sqrt x

end SharpBounds

namespace SharpBounds
open Finset ArithmeticFunction Filter
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta
private def powerFree (k n:ℕ) := ∀ p : ℕ, p.Prime → ¬ p^k ∣ n
private theorem powerFree_count_expansion (k N L : ℕ) (hk : 0 < k) (hNL : N < (L+1)^k) :
    (((Icc 1 N).filter (powerFree k)).card:ℤ) =
      ∑ d ∈ Icc 1 L, (ArithmeticFunction.moebius d:ℤ)*(N/(d^k):ℕ) := by
  classical
  have term (n:ℕ) (hn:n∈Icc 1 N) :
      (if powerFree k n then (1:ℤ) else 0) =
      ∑ d ∈ Icc 1 L, if d^k ∣ n then (ArithmeticFunction.moebius d:ℤ) else 0 := by
    let R := Nat.floorRoot k n
    have h := mem_Icc.mp hn
    have hr : R ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨hk.ne',by omega⟩
    have iffR : powerFree k n ↔ R=1 := by
      constructor
      · intro f; by_contra bad
        obtain ⟨p,hp,hdiv⟩ := Nat.exists_prime_and_dvd bad
        exact f p hp (Nat.pow_dvd_iff_dvd_floorRoot.mpr hdiv)
      · intro e p hp hd
        have t : p ∣ R := Nat.pow_dvd_iff_dvd_floorRoot.mp hd
        rw [e] at t
        exact hp.not_dvd_one t
    have he : (Icc 1 L).filter (fun d:ℕ=>d^k∣n) = R.divisors := by
      ext d
      rw [mem_filter,Nat.mem_divisors,mem_Icc]
      constructor
      · exact fun hd => ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp hd.2,hr⟩
      · rintro ⟨t,_⟩
        have hd : d^k∣n := Nat.pow_dvd_iff_dvd_floorRoot.mpr t
        have hd0 : 0<d := Nat.pos_of_dvd_of_pos t (Nat.pos_of_ne_zero hr)
        have ht := Nat.le_of_dvd (by omega : 0<n) hd
        have hh : d≤L := by
          by_contra! large
          have := Nat.pow_le_pow_left (show L+1≤d by omega) k
          omega
        exact ⟨⟨hd0,hh⟩,hd⟩
    rw [← Finset.sum_filter,he,iffR]
    calc
      _ = (1 : ArithmeticFunction ℤ) R := by by_cases h₁ : R=1 <;> simp [ArithmeticFunction.one_apply,h₁]
      _ = _ := by
        rw [← ArithmeticFunction.coe_zeta_mul_moebius,coe_zeta_mul_apply]
  calc
    _ = ∑ n ∈ Icc 1 N, if powerFree k n then (1:ℤ) else 0 := by rw [← Finset.sum_filter];simp
    _ = _ := by
      rw [sum_congr rfl term,sum_comm]
      apply sum_congr rfl
      intro d _
      rw [← Finset.sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      congr 1
      have he : Icc 1 N = Ioc 0 N := by ext i;simp;omega
      rw [he,Nat.Ioc_filter_dvd_card_eq_div]


open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius ArithmeticFunction.zeta

private noncomputable def densityTerm (k d : ℕ) : ℝ := (μ d : ℝ) / (d:ℝ)^k

private theorem summableDensity (k : ℕ) (hk : 1 < k) : Summable (densityTerm k) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (Real.summable_one_div_nat_pow.mpr hk)
  intro d
  have hm : |(μ d : ℝ)| ≤ 1 := by exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)
  rw [Real.norm_eq_abs,densityTerm,abs_div,abs_of_nonneg (by positivity : 0 ≤ (d:ℝ)^k)]
  exact div_le_div_of_nonneg_right hm (by positivity)

private theorem zetaDensity (k : ℕ) (hk : 1 < k) :
    (∑' d, densityTerm k d) = 1/(riemannZeta (k:ℂ)).re := by
  have hs : 1 < (k:ℂ).re := by simpa only [Complex.natCast_re, Nat.one_lt_cast] using hk
  have hm := LSeries_one_mul_Lseries_moebius hs
  rw [LSeries_one_eq_riemannZeta hs] at hm
  have hTerm (d : ℕ) : LSeries.term (fun n => (μ n : ℂ)) (k:ℂ) d =
      ((densityTerm k d : ℝ) : ℂ) := by
    by_cases hd : d = 0
    · subst d
      simp [densityTerm]
    · simp only [LSeries.term_of_ne_zero hd,Complex.cpow_natCast,densityTerm,
        Complex.ofReal_div,Complex.ofReal_intCast,Complex.ofReal_pow,Complex.ofReal_natCast]
  have hL : LSeries (fun d => (μ d : ℂ)) (k:ℂ) =
      (((∑' d, densityTerm k d) : ℝ) : ℂ) := by
    rw [LSeries, tsum_congr hTerm, ← Complex.ofReal_tsum]
  change riemannZeta (k:ℂ) * LSeries (fun d => (μ d : ℂ)) (k:ℂ) = 1 at hm
  rw [hL] at hm
  have hp : (riemannZeta (k:ℂ)).re * (∑' d, densityTerm k d) = 1 := by
    simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.one_re] using congrArg Complex.re hm
  have hz : (riemannZeta (k:ℂ)).re ≠ 0 := by
    intro he
    rw [he,zero_mul] at hp
    norm_num at hp
  exact (eq_div_iff hz).mpr (by rwa [mul_comm])

private noncomputable def countTerm (k N d : ℕ) : ℝ :=
  (μ d : ℝ) * ((N/d^k : ℕ) : ℝ)

private theorem countTermFinite (k N : ℕ) (hk : 0 < k) :
    ∀ d ∉ Finset.Icc 1 N, countTerm k N d = 0 := by
  intro d hd
  by_cases hz : d = 0
  · simp [hz,countTerm]
  · have ht : N < d := by
      by_contra! hle
      exact hd (Finset.mem_Icc.mpr ⟨by omega,hle⟩)
    have hp : d ≤ d^k := by
      obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
      rw [pow_succ]
      conv_lhs => rw [← one_mul d]
      exact Nat.mul_le_mul_right _ (Nat.one_le_pow _ _ (by omega))
    simp [countTerm,Nat.div_eq_of_lt (ht.trans_le hp)]

private theorem countTermSummable (k N : ℕ) (hk : 0 < k) : Summable (countTerm k N) :=
  summable_of_ne_finset_zero (countTermFinite k N hk)

private theorem countTsum (k N : ℕ) (hk : 0 < k) :
    (((Finset.Icc 1 N).filter (powerFree k)).card:ℝ) = ∑' d, countTerm k N d := by
  rw [tsum_eq_sum (countTermFinite k N hk)]
  have hN : N < (N+1)^k := by
    obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
    rw [pow_succ]
    have hj : 1 ≤ (N+1)^j := Nat.one_le_pow _ _ (by omega)
    have h := Nat.mul_le_mul_right (N+1) hj
    simp only [one_mul] at h
    omega
  have h := powerFree_count_expansion k N N hk hN
  simpa only [countTerm,Int.cast_sum,Int.cast_mul,Int.cast_natCast] using
    congrArg (fun i : ℤ => (i:ℝ)) h

private theorem mobiusEvenOdd (i : ℕ) : μ (2*(2*i+1)) = -μ (2*i+1) := by
  have ho : Odd (2*i+1) := ⟨i,rfl⟩
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime ho.coprime_two_left,
    ArithmeticFunction.moebius_apply_prime Nat.prime_two, neg_one_mul]

private theorem mobiusFour (i : ℕ) : μ (2*(2*i)) = 0 := by
  apply ArithmeticFunction.moebius_eq_zero_of_not_squarefree
  intro h
  exact (Nat.squarefree_iff_prime_squarefree.mp h 2 Nat.prime_two)
    ⟨i,by omega⟩

private theorem absMobius (d : ℕ) : |(μ d : ℝ)| ≤ 1 := by
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := d)

private noncomputable def floorDiscrepancy (k : ℕ) (x : ℝ) (d : ℕ) : ℝ :=
  countTerm k ⌊x⌋₊ d - x * densityTerm k d

private theorem discrepancySummable (k : ℕ) (x : ℝ) (hk : 1 < k) :
    Summable (floorDiscrepancy k x) :=
  (countTermSummable k ⌊x⌋₊ (by omega)).sub ((summableDensity k hk).mul_left x)

private theorem discrepancySum (k : ℕ) (x : ℝ) (hk : 1 < k) :
    (((Finset.Icc 1 ⌊x⌋₊).filter (powerFree k)).card:ℝ) -
      x / (riemannZeta (k:ℂ)).re = ∑' d, floorDiscrepancy k x d := by
  rw [countTsum k ⌊x⌋₊ (by omega)]
  simp only [floorDiscrepancy]
  rw [(countTermSummable k ⌊x⌋₊ (by omega)).tsum_sub
      ((summableDensity k hk).mul_left x), tsum_mul_left, zetaDensity k hk, mul_one_div]

private noncomputable def groupedDiscrepancy (k : ℕ) (x : ℝ) (i : ℕ) : ℝ :=
  floorDiscrepancy k x (2*i+1) + floorDiscrepancy k x (2*(2*i+1))

private theorem groupDiscrepancySum (k : ℕ) (x : ℝ) (hk : 1 < k) :
    (∑' d, floorDiscrepancy k x d) = ∑' i, groupedDiscrepancy k x i := by
  let f := floorDiscrepancy k x
  have hs : Summable f := discrepancySummable k x hk
  have he : Function.Injective (fun i : ℕ => 2*i) := by
    intro a b hab
    change 2*a = 2*b at hab
    omega
  have ho : Function.Injective (fun i : ℕ => 2*i+1) := by
    intro a b hab
    change 2*a+1 = 2*b+1 at hab
    omega
  have hEven : Summable (fun i => f (2*i)) := hs.comp_injective he
  have hOdd : Summable (fun i => f (2*i+1)) := hs.comp_injective ho
  have hEven₂ : Summable (fun i => f (2*(2*i))) := hEven.comp_injective he
  have hOdd₂ : Summable (fun i => f (2*(2*i+1))) := hEven.comp_injective ho
  have hz : (∑' i, f (2*(2*i))) = 0 := by
    simp [f,floorDiscrepancy,countTerm,densityTerm,mobiusFour]
  change (∑' d, f d) = ∑' i, (f (2*i+1)+f (2*(2*i+1)))
  have hE := tsum_even_add_odd (f := fun i => f (2*i)) hEven₂ hOdd₂
  rw [hz,zero_add] at hE
  calc
    _ = (∑' i, f (2*i)) + ∑' i, f (2*i+1) := (tsum_even_add_odd (f := f) hEven hOdd).symm
    _ = (∑' i, f (2*(2*i+1))) + ∑' i, f (2*i+1) :=
      congrArg (fun r : ℝ => r + ∑' i, f (2*i+1)) hE.symm
    _ = (∑' i, f (2*i+1)) + ∑' i, f (2*(2*i+1)) := add_comm _ _
    _ = _ := (hOdd.tsum_add hOdd₂).symm

private theorem floorPairError (b : ℕ) (hb : 0 < b) (y : ℝ) (hy : 0 ≤ y) :
    |(⌊y⌋₊:ℝ) - ((⌊y⌋₊/b:ℕ):ℝ) - (1-1/(b:ℝ))*y| ≤ 1-1/(b:ℝ) := by
  let n := ⌊y⌋₊
  have hbR : 0 < (b:ℝ) := by exact_mod_cast hb
  have hf : (n:ℝ) ≤ y := Nat.floor_le hy
  have hf' : y < (n:ℝ)+1 := Nat.lt_floor_add_one _
  have hRem : ((n%b:ℕ):ℝ) ≤ (b:ℝ)-1 := by
    have hn := Nat.mod_lt n hb
    have h : ((n%b:ℕ):ℝ)+1 ≤ (b:ℝ) := by exact_mod_cast (show n%b+1≤b by omega)
    linarith only [h]
  have hr0 : 0 ≤ ((n%b:ℕ):ℝ) := by positivity
  have hA : 0 ≤ 1-1/(b:ℝ) := by
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hbR).mpr
    norm_num
    exact_mod_cast (show 1 ≤ b by omega)
  have hq : ((n%b:ℕ):ℝ) + (b:ℝ)*((n/b:ℕ):ℝ) = n := by exact_mod_cast Nat.mod_add_div n b
  change |(n:ℝ) - ((n/b:ℕ):ℝ) - (1-1/(b:ℝ))*y| ≤ 1-1/(b:ℝ)
  have he : (n:ℝ) - ((n/b:ℕ):ℝ) - (1-1/(b:ℝ))*y =
      ((n%b:ℕ):ℝ)/(b:ℝ) - (1-1/(b:ℝ))*(y-(n:ℝ)) := by
    field_simp [hbR.ne']
    nlinarith only [hq]
  rw [he,abs_le]
  have hSmall : ((n%b:ℕ):ℝ)/(b:ℝ) ≤ 1-1/(b:ℝ) := by
    apply (div_le_iff₀ hbR).mpr
    field_simp [hbR.ne']
    <;> nlinarith only [hRem,hbR]
  constructor
  · have hlow := mul_le_mul_of_nonneg_left (show y-(n:ℝ) ≤ 1 by linarith) hA
    have hnon : 0 ≤ ((n%b:ℕ):ℝ)/(b:ℝ) := by positivity
    linarith only [hlow,hnon]
  · have hnon : 0 ≤ (1-1/(b:ℝ))*(y-(n:ℝ)) := mul_nonneg hA (sub_nonneg.mpr hf)
    linarith only [hSmall,hnon]

private theorem groupedFormula (k : ℕ) (x : ℝ) (i : ℕ) :
    groupedDiscrepancy k x i =
      (μ (2*i+1) : ℝ)*((⌊x / ((2*i+1:ℕ):ℝ)^k⌋₊:ℝ) -
        ((⌊x / ((2*i+1:ℕ):ℝ)^k⌋₊/(2^k):ℕ):ℝ) -
        (1-1/(2:ℝ)^k)*(x / ((2*i+1:ℕ):ℝ)^k)) := by
  have hcast : (((2*(2*i+1):ℕ):ℝ)^k) = (2:ℝ)^k * (((2*i+1:ℕ):ℝ)^k) := by
    push_cast
    rw [mul_pow]
  have h2 : (2:ℝ)^k ≠ 0 := by positivity
  have hd : (((2*i+1:ℕ):ℝ)^k) ≠ 0 := by positivity
  have hf : ⌊x / ((2*i+1:ℕ):ℝ)^k⌋₊ = ⌊x⌋₊/(2*i+1)^k := by
    rw [← Nat.cast_pow, Nat.floor_div_natCast]
  have hdiv : ⌊x⌋₊/(2*(2*i+1))^k = (⌊x⌋₊/(2*i+1)^k)/(2^k) := by
    rw [Nat.div_div_eq_div_mul,mul_pow,Nat.mul_comm (2^k)]
  simp only [groupedDiscrepancy,floorDiscrepancy,countTerm,densityTerm,mobiusEvenOdd,Int.cast_neg,
    hdiv,hcast,hf]
  field_simp [h2,hd]
  <;> ring

private noncomputable def pairWeight (k : ℕ) : ℝ := 1-1/(2:ℝ)^k

private theorem pairWeightNonneg (k : ℕ) : 0 ≤ pairWeight k := by
  apply sub_nonneg.mpr
  exact (div_le_iff₀ (by positivity : 0 < (2:ℝ)^k)).mpr
    (by simpa only [one_mul] using (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := k)))

private theorem groupedAbs (k : ℕ) (x : ℝ) (hx : 0 ≤ x) (i : ℕ) :
    |groupedDiscrepancy k x i| ≤ pairWeight k := by
  have h := floorPairError (2^k) (by positivity) (x / ((2*i+1:ℕ):ℝ)^k) (by positivity)
  rw [Nat.cast_pow,Nat.cast_ofNat] at h
  rw [groupedFormula,abs_mul]
  calc
    _ ≤ 1 * pairWeight k := mul_le_mul (absMobius _) h (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

private theorem groupedTail (k : ℕ) (z : ℝ) (hz : 1 ≤ z) (hk : 2 ≤ k)
    (i : ℕ) (hi : z < ((2*i+1:ℕ):ℝ)) :
    |groupedDiscrepancy k (z^k) i| ≤ pairWeight k * (z^2 / ((2*i+1:ℕ):ℝ)^2) := by
  let d : ℝ := ((2*i+1:ℕ):ℝ)
  have hd : 0 < d := by dsimp [d]; positivity
  have h0 : 0 ≤ z/d := by positivity
  have h1 : z/d < 1 := (div_lt_one hd).mpr hi
  have hfloor : ⌊z^k / d^k⌋₊ = 0 := by
    rw [← div_pow]
    exact Nat.floor_eq_zero.mpr ((pow_lt_pow_left₀ h1 h0 (by omega : k ≠ 0)).trans_le
      (by simp : (1:ℝ)^k ≤ 1))
  have hrest : (z/d)^(k-2) ≤ 1 := by
    simpa only [one_pow] using (pow_le_pow_left₀ h0 h1.le (k-2))
  have hpow : z^k/d^k ≤ z^2/d^2 := by
    rw [← div_pow,← div_pow,← show (k-2)+2=k by omega, pow_add]
    exact (mul_le_mul_of_nonneg_right hrest (by positivity)).trans_eq (one_mul _)
  rw [groupedFormula]
  change |(μ (2*i+1):ℝ)*((⌊z^k/d^k⌋₊:ℝ)-((⌊z^k/d^k⌋₊/(2^k):ℕ):ℝ) -
    pairWeight k*(z^k/d^k))| ≤ pairWeight k*(z^2/d^2)
  rw [hfloor]
  simp only [Nat.cast_zero, Nat.zero_div, zero_sub, neg_zero, sub_self, neg_mul, abs_mul, abs_neg,
    abs_of_nonneg (pairWeightNonneg k),abs_of_nonneg (show 0 ≤ z^k/d^k by positivity)]
  calc
    _ ≤ 1 * (pairWeight k * (z^k/d^k)) := by
      exact mul_le_mul_of_nonneg_right (absMobius _) (mul_nonneg (pairWeightNonneg k) (by positivity))
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_left hpow (pairWeightNonneg k)

private theorem telescopicMajorant (m i : ℕ) (hm : 0 < m) :
    (1:ℝ)/(((2*(m+i)+1:ℕ):ℝ)^2) ≤ 1/(4*((m+i:ℕ):ℝ))-1/(4*((m+i+1:ℕ):ℝ)) := by
  have hi : 0 < ((m+i:ℕ):ℝ) := by exact_mod_cast (show 0 < m+i by omega)
  push_cast
  have hj : 0 < (m:ℝ)+(i:ℝ) := by push_cast at hi; exact hi
  have hj' : 0 < (m:ℝ)+(i:ℝ)+1 := by positivity
  have hk : 0 < 2*((m:ℝ)+(i:ℝ))+1 := by positivity
  field_simp [hj.ne',hj'.ne',hk.ne']
  <;> nlinarith

private theorem telescopicSum (m L : ℕ) :
    (∑ i ∈ Finset.range L, ((1:ℝ)/(4*((m+i:ℕ):ℝ))-
      1/(4*((m+i+1:ℕ):ℝ)))) = 1/(4*(m:ℝ)) - 1/(4*((m+L:ℕ):ℝ)) := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [Finset.sum_range_succ,ih]
    ring

private theorem groupedBound (k : ℕ) (z : ℝ) (hz : 1 ≤ z) (hk : 2 ≤ k) :
    let m : ℕ := (⌊z⌋₊+1)/2
    |∑' i, groupedDiscrepancy k (z^k) i| ≤ pairWeight k * (z + 1/(4*(m:ℝ))) := by
  let m := (⌊z⌋₊+1)/2
  have hz0 : 0 ≤ z := by linarith
  have hm : 0 < m := by
    have hf : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz)
    dsimp [m]
    omega
  have hmR : 0 < (m:ℝ) := by exact_mod_cast hm
  have hL : 2*(m:ℝ)-1 ≤ z := by
    have hn : 2*m ≤ ⌊z⌋₊+1 := by dsimp [m]; omega
    have hR : 2*(m:ℝ) ≤ (⌊z⌋₊:ℝ)+1 := by exact_mod_cast hn
    linarith [Nat.floor_le hz0]
  have hU : z < 2*(m:ℝ)+1 := by
    have hn : ⌊z⌋₊ ≤ 2*m := by dsimp [m]; omega
    have hR : (⌊z⌋₊:ℝ) ≤ 2*(m:ℝ) := by exact_mod_cast hn
    linarith [Nat.lt_floor_add_one z]
  let g := groupedDiscrepancy k (z^k)
  have hs := discrepancySummable k (z^k) (by omega)
  have hse : Function.Injective (fun i : ℕ => 2*i+1) := by
    intro a b hab
    change 2*a+1 = 2*b+1 at hab
    omega
  have hso : Function.Injective (fun i : ℕ => 2*(2*i+1)) := by
    intro a b hab
    change 2*(2*a+1) = 2*(2*b+1) at hab
    omega
  have hg : Summable g := (hs.comp_injective hse).add (hs.comp_injective hso)
  have hAbs : |∑' i, g i| ≤ ∑' i, |g i| := by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hg.norm
  have hhead : (∑ i ∈ Finset.range m, |g i|) ≤ (m:ℝ)*pairWeight k := by
    calc
      _ ≤ ∑ i ∈ Finset.range m, pairWeight k := Finset.sum_le_sum
        (fun i _ => groupedAbs k (z^k) (by positivity) i)
      _ = _ := by simp [nsmul_eq_mul]
  have htail : (∑' i, |g (i+m)|) ≤ pairWeight k * z^2 / (4*(m:ℝ)) := by
    apply Real.tsum_le_of_sum_range_le (fun _ => abs_nonneg _)
    intro L
    calc
      _ ≤ ∑ i ∈ Finset.range L,
          pairWeight k * z^2 *
            ((1:ℝ)/(4*((m+i:ℕ):ℝ))-1/(4*((m+i+1:ℕ):ℝ))) := by
        apply Finset.sum_le_sum
        intro i hi
        have hz' : z < (((2*(i+m)+1:ℕ)):ℝ) := by
          push_cast
          linarith only [hU, (Nat.cast_nonneg i : (0:ℝ) ≤ (i:ℝ))]
        have hpart := groupedTail k z hz hk (i+m) hz'
        have hmajor := mul_le_mul_of_nonneg_left (telescopicMajorant m i hm)
          (mul_nonneg (pairWeightNonneg k) (sq_nonneg z))
        apply hpart.trans
        rw [Nat.add_comm i m]
        convert hmajor using 1
        ring
      _ = pairWeight k * z^2 *
          (1/(4*(m:ℝ))-1/(4*((m+L:ℕ):ℝ))) := by rw [← Finset.mul_sum,telescopicSum]
      _ ≤ _ := by
        calc
          _ ≤ pairWeight k * z^2 * (1/(4*(m:ℝ))) :=
            mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity))
              (mul_nonneg (pairWeightNonneg k) (sq_nonneg z))
          _ = _ := by ring
  change |∑' i, g i| ≤ pairWeight k * (z+1/(4*(m:ℝ)))
  apply hAbs.trans
  have hp := hg.norm
  simp only [Real.norm_eq_abs] at hp
  rw [← hp.sum_add_tsum_nat_add m]
  apply (add_le_add hhead htail).trans
  have he : (m:ℝ)+z^2/(4*(m:ℝ)) = z+(z-2*(m:ℝ))^2/(4*(m:ℝ)) := by
    field_simp [hmR.ne']
    <;> ring
  have hsq : (z-2*(m:ℝ))^2 ≤ 1 := by
    have hh : 0 ≤ (z-2*(m:ℝ)+1)*(2*(m:ℝ)+1-z) := mul_nonneg
      (by linarith only [hL]) (by linarith only [hU])
    nlinarith only [hh]
  calc
    _ = pairWeight k * ((m:ℝ)+z^2/(4*(m:ℝ))) := by ring
    _ ≤ _ := by
      rw [he]
      exact mul_le_mul_of_nonneg_left
        (add_le_add le_rfl (div_le_div_of_nonneg_right hsq (by positivity))) (pairWeightNonneg k)

private theorem powerFreeBound (k : ℕ) (z : ℝ) (hz : 1 ≤ z) (hk : 2 ≤ k) :
    |(((Finset.Icc 1 ⌊z^k⌋₊).filter (powerFree k)).card:ℝ) -
      z^k/(riemannZeta (k:ℂ)).re| ≤ (5/4:ℝ)*pairWeight k*z := by
  rw [discrepancySum k (z^k) (by omega),groupDiscrepancySum k (z^k) (by omega)]
  apply (groupedBound k z hz hk).trans
  let m : ℕ := (⌊z⌋₊+1)/2
  change pairWeight k*(z+1/(4*(m:ℝ))) ≤ _
  have hm : 1 ≤ m := by
    have hf : 1 ≤ ⌊z⌋₊ := Nat.le_floor (by simpa using hz)
    dsimp [m]
    omega
  have hmR : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hden : 0 < 4*(m:ℝ) := by linarith
  have hd : (1:ℝ)/(4*(m:ℝ)) ≤ z/4 := by
    apply (div_le_div_iff₀ hden (by norm_num)).mpr
    have hh := mul_le_mul hz hmR (by norm_num : (0:ℝ) ≤ 1) (by linarith : 0 ≤ z)
    norm_num at hh ⊢
    nlinarith only [hh]
  calc
    _ ≤ pairWeight k*(z+z/4) := mul_le_mul_of_nonneg_left (add_le_add le_rfl hd)
      (pairWeightNonneg k)
    _ = _ := by ring

theorem target_bound : B22SquarefreeDensityExplicitErrorBound (15/16 : ℝ) := by
  intro x hx
  have hx0 : 0 ≤ x := by linarith
  have hz : 1 ≤ Real.sqrt x := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hx
  have hf : (Finset.Icc 1 ⌊x⌋₊).filter Squarefree =
      (Finset.Icc 1 ⌊x⌋₊).filter (powerFree 2) := by
    ext n
    simp only [Finset.mem_filter, powerFree, Nat.squarefree_iff_prime_squarefree, pow_two]
  rw [hf]
  have h := powerFreeBound 2 (Real.sqrt x) hz (by decide)
  rw [Real.sq_sqrt hx0] at h
  have hp : (riemannZeta (2:ℂ)).re = Real.pi^2/6 := by
    calc
      _ = (((Real.pi^2/6 : ℝ):ℂ)).re := by rw [riemannZeta_two]; push_cast; rfl
      _ = _ := Complex.ofReal_re _
  have hd : x/(Real.pi^2/6) = (6/Real.pi^2)*x := by ring
  norm_num only [Nat.cast_ofNat] at h
  rw [hp,hd] at h
  norm_num [pairWeight] at h
  exact h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

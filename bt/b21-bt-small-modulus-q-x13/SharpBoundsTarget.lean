import Mathlib.Tactic.GCongr
import Mathlib.Data.Nat.Totient
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Field.GeomSum
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Order.Interval.Set.Disjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Spectrum
section

open Finset
open scoped Classical

namespace SharpBounds

def progressionCard (N m a : ℕ) : ℕ :=
  ((Icc 1 N).filter (fun n => n ≡ a [MOD m])).card

private theorem progression_card_shift (N m a : ℕ) (hm : 0 < m) :
    ∃ t < m, progressionCard N m a = (N + t) / m := by
  classical
  let r := a % m
  let t := if r = 0 then 0 else m - r
  have hr : r < m := Nat.mod_lt a hm
  have ht : t < m := by
    dsimp [t]
    split <;> omega
  have ha : a + t ≡ 0 [MOD m] := by
    rw [Nat.ModEq, Nat.zero_mod, Nat.add_mod a t m, Nat.mod_eq_of_lt ht]
    change (r + t) % m = 0
    by_cases h : r = 0
    · simp [t, h]
    · simp [t, h, Nat.add_sub_of_le hr.le]
  refine ⟨t, ht, ?_⟩
  unfold progressionCard
  rw [← Nat.Ioc_filter_dvd_card_eq_div (N + t) m]
  refine card_bij (fun n _ => n + t) ?_ ?_ ?_
  · intro n hn
    obtain ⟨hn, hmod⟩ := mem_filter.1 hn
    obtain ⟨hn1, hnN⟩ := mem_Icc.1 hn
    exact mem_filter.2 ⟨mem_Ioc.2 ⟨by omega, by omega⟩,
      Nat.modEq_zero_iff_dvd.1 ((hmod.add_right t).trans ha)⟩
  · intro n _ k _ he
    omega
  · intro k hk
    obtain ⟨hk, hdiv⟩ := mem_filter.1 hk
    obtain ⟨hk0, hkN⟩ := mem_Ioc.1 hk
    have hmk := Nat.le_of_dvd hk0 hdiv
    let n := k - t
    have hnt : n + t = k := Nat.sub_add_cancel (ht.le.trans hmk)
    have hmod : n + t ≡ a + t [MOD m] := by
      rw [hnt]
      exact (Nat.modEq_zero_iff_dvd.2 hdiv).trans ha.symm
    refine ⟨n, mem_filter.2 ⟨mem_Icc.2 ⟨by omega, by omega⟩,
      Nat.ModEq.add_right_cancel' t hmod⟩, hnt⟩

/-- Positive integers in one residue class have absolute counting error below one. -/
theorem progression_rounding (x : ℝ) (m a : ℕ) (hx : 0 ≤ x) (hm : 0 < m) :
    |(progressionCard (Nat.floor x) m a : ℝ) - x / m| < 1 := by
  let N := Nat.floor x
  obtain ⟨t, ht, he⟩ := progression_card_shift N m a hm
  have hNlo : (N : ℝ) ≤ x := Nat.floor_le hx
  have hNhi : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have ht0 : 0 ≤ (t : ℝ) := by positivity
  have htm : (t : ℝ) < m := by exact_mod_cast ht
  have hrem0 : 0 ≤ (((N + t) % m : ℕ) : ℝ) := by positivity
  have hrem1 : (((N + t) % m : ℕ) : ℝ) + 1 ≤ (m : ℝ) := by
    exact_mod_cast Nat.mod_lt (N + t) hm
  have hsum := congrArg (fun n : ℕ => (n : ℝ)) (Nat.div_add_mod (N + t) m)
  push_cast at hsum
  change |(progressionCard N m a : ℝ) - x / m| < 1
  rw [he, abs_lt]
  constructor
  · have hu : x / m < (((N + t) / m : ℕ) : ℝ) + 1 :=
      (div_lt_iff₀ hm').2 (by nlinarith only [hsum, hNhi, hrem1, ht0])
    linarith only [hu]
  · have hl : (((N + t) / m : ℕ) : ℝ) - 1 < x / m :=
      (lt_div_iff₀ hm').2 (by nlinarith only [hsum, hNlo, htm, hrem0])
    linarith only [hl]

/-- A coprime divisor selection has the exact main term used in a progression sieve. -/
theorem progression_crt_rounding (x : ℝ) (a q d : ℕ) (hx : 0 ≤ x)
    (hq : 0 < q) (hd : 0 < d) (hc : Nat.Coprime q d) :
    |(((Icc 1 (Nat.floor x)).filter (fun n => n ≡ a [MOD q] ∧ d ∣ n)).card : ℝ) -
      x / ((q : ℝ) * d)| < 1 := by
  classical
  let r := Nat.chineseRemainder hc a 0
  have hf : ((Icc 1 (Nat.floor x)).filter (fun n => n ≡ a [MOD q] ∧ d ∣ n)) =
      (Icc 1 (Nat.floor x)).filter (fun n => n ≡ (r : ℕ) [MOD q * d]) := by
    ext n
    simp only [mem_filter, and_congr_right_iff, ← Nat.modEq_zero_iff_dvd]
    intro _
    constructor
    · rintro ⟨h₁, h₂⟩
      exact Nat.chineseRemainder_modEq_unique hc h₁ h₂
    · intro h
      obtain ⟨h₁, h₂⟩ := (Nat.modEq_and_modEq_iff_modEq_mul hc).2 h
      exact ⟨h₁.trans r.2.1, h₂.trans r.2.2⟩
  rw [hf, ← Nat.cast_mul]
  exact progression_rounding x (q * d) r hx (Nat.mul_pos hq hd)

/-- This is the elementary prime bound in the interval and residue convention of the B21 lock. -/
theorem progression_prime_count_lt (x : ℝ) (q a : ℕ) (hx : 0 ≤ x) (hq : 0 < q) :
    (((Icc 2 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD q])).card : ℝ) <
      x / q + 1 := by
  have hsub : ((Icc 2 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD q])) ⊆
      ((Icc 1 (Nat.floor x)).filter (fun p => p ≡ a [MOD q])) := by
    intro p hp
    obtain ⟨hp, _, hmod⟩ := mem_filter.1 hp
    obtain ⟨hp2, hpN⟩ := mem_Icc.1 hp
    exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hpN⟩, hmod⟩
  have hle : (((Icc 2 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD q])).card : ℝ) ≤
      (progressionCard (Nat.floor x) q a : ℝ) := by exact_mod_cast card_le_card hsub
  have hu := (abs_lt.1 (progression_rounding x q a hx hq)).2
  linarith only [hle, hu]

#print axioms progression_rounding
#print axioms progression_crt_rounding
#print axioms progression_prime_count_lt

end SharpBounds

open scoped Classical

namespace SharpBounds

/-- Unconditional all-range Brun–Titchmarsh constant `C` (`C = 2`, Montgomery–Vaughan 1973). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ (x : ℝ) (q a : ℕ), 1 ≤ q → (q : ℝ) < x → Nat.Coprime a q →
    (((Finset.Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) <
      C * x / ((Nat.totient q : ℝ) * Real.log (x / (q : ℝ)))

/-- Airtight Mathlib-bound spec: explicit Brun-Titchmarsh theorem in range `q ≤ x^(1/3)`.
    For all `x ≥ 8`, `1 ≤ q ≤ x^(1/3)`, and `a` coprime to `q`,
    `π(x; q, a) ≤ C * x / (φ(q) * log(x / q))`. -/
def B21BtSmallModulusQX13Bound (C : ℝ) : Prop :=
  ∀ (x : ℝ) (q a : ℕ), 8 ≤ x → 1 ≤ q → (q : ℝ) ≤ x ^ ((1 : ℝ) / 3) → Nat.Coprime a q →
    (((Finset.Icc 2 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD q])).card : ℝ) ≤
      C * x / ((Nat.totient q : ℝ) * Real.log (x / (q : ℝ)))

private theorem prime_progression_endpoints (N q a : ℕ) :
    ((Icc 1 N).filter (fun p => Nat.Prime p ∧ p % q = a % q)) =
      ((Icc 2 N).filter (fun p => Nat.Prime p ∧ p ≡ a [MOD q])) := by
  apply Finset.ext
  intro p
  constructor
  · intro h
    obtain ⟨hI, hp, hm⟩ := mem_filter.1 h
    exact mem_filter.2 ⟨mem_Icc.2 ⟨hp.two_le, (mem_Icc.1 hI).2⟩, hp, hm⟩
  · intro h
    obtain ⟨hI, hp, hm⟩ := mem_filter.1 h
    obtain ⟨hp2, hN⟩ := mem_Icc.1 hI
    exact mem_filter.2 ⟨mem_Icc.2 ⟨by omega, hN⟩, hp, hm⟩

theorem b21_of_b29 {C : ℝ} (h : target_pred C) : B21BtSmallModulusQX13Bound C := by
  intro x q a hx hq hratio hc
  have hqx : (q : ℝ) < x := hratio.trans_lt
    (Real.rpow_lt_self_of_one_lt (by linarith only [hx]) (by norm_num))
  have hs := (h.2 x q a hq hqx hc).le
  simpa only [prime_progression_endpoints] using hs

private theorem log_two_le_seven_tenths : Real.log 2 ≤ (7 / 10 : ℝ) := by
  apply (Real.log_le_iff_le_exp (by norm_num : 0 < (2 : ℝ))).2
  calc
    (2 : ℝ) ≤ (1 + 7 / 500) ^ (50 : ℕ) := by norm_num
    _ ≤ (Real.exp (7 / 500)) ^ (50 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by simpa [add_comm] using Real.add_one_le_exp (7 / 500)) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

private theorem near_ratio_budget {r : ℝ} (hr : 1 < r) (h5 : r ≤ 5) :
    (r + 1) * Real.log r ≤ 2 * r := by
  have hr0 : 0 < r := by linarith only [hr]
  have hlog4 : Real.log 4 ≤ (7 / 5 : ℝ) := by
    rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith only [log_two_le_seven_tenths]
  by_cases hsmall : r ≤ 12 / 5
  · calc
      _ ≤ (r + 1) * (r - 1) :=
        mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hr0) (by positivity)
      _ ≤ _ := by
        have hm := mul_le_mul_of_nonneg_right hsmall hr0.le
        nlinarith only [hm, hsmall]
  · by_cases hfour : r ≤ 4
    · calc
        _ ≤ (r + 1) * (7 / 5) :=
          mul_le_mul_of_nonneg_left ((Real.log_le_log hr0 hfour).trans hlog4) (by positivity)
        _ ≤ _ := by linarith only [lt_of_not_ge hsmall]
    · have ha : Real.log (r / 4) + Real.log 4 = Real.log r := by
        rw [← Real.log_mul (by positivity : r / 4 ≠ 0) (by norm_num : (4 : ℝ) ≠ 0)]
        congr 1
        ring
      have he := Real.log_le_sub_one_of_pos (show 0 < r / 4 by positivity)
      have hb : Real.log r ≤ r / 4 + 2 / 5 := by linarith only [hlog4, ha, he]
      calc
        _ ≤ (r + 1) * (r / 4 + 2 / 5) := mul_le_mul_of_nonneg_left hb (by positivity)
        _ ≤ _ := by
          have hm := mul_le_mul_of_nonneg_right h5 hr0.le
          nlinarith only [hm, lt_of_not_ge hfour]

/-- The sharp constant 2 in the all-range lock holds directly for `q < x ≤ 5q`. -/
theorem b29_near_modulus_bound (x : ℝ) (q a : ℕ) (hq : 1 ≤ q)
    (hx : (q : ℝ) < x) (hnear : x ≤ 5 * q) :
    (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) <
      2 * x / ((Nat.totient q : ℝ) * Real.log (x / (q : ℝ))) := by
  let r : ℝ := x / q
  have hq0 : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hx0 : 0 < x := hqR.trans hx
  have hr : 1 < r := (lt_div_iff₀ hqR).2 (by simpa only [one_mul] using hx)
  have hR : r ≤ 5 := (div_le_iff₀ hqR).2 hnear
  have hφ : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hφ0 : 0 < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.2 hq0
  have hlog : 0 < Real.log r := Real.log_pos hr
  have hBudget : r + 1 ≤ 2 * x / ((Nat.totient q : ℝ) * Real.log r) := by
    apply (le_div_iff₀ (mul_pos hφ0 hlog)).2
    calc
      (r + 1) * ((Nat.totient q : ℝ) * Real.log r) =
          (Nat.totient q : ℝ) * ((r + 1) * Real.log r) := by ring
      _ ≤ (q : ℝ) * (2 * r) :=
        mul_le_mul hφ (near_ratio_budget hr hR) (mul_nonneg (by linarith only [hr]) hlog.le) hqR.le
      _ = 2 * x := by dsimp [r]; field_simp
  rw [prime_progression_endpoints]
  exact (progression_prime_count_lt x q a hx0.le hq0).trans_le hBudget

#print axioms b21_of_b29
#print axioms b29_near_modulus_bound

end SharpBounds


namespace SharpBounds

open Finset

private theorem log_five_lt_five_thirds : Real.log 5 < (5 / 3 : ℝ) := by
  apply (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 5)).2
  calc
    (5 : ℝ) < (1 + 1 / 30) ^ (50 : ℕ) := by norm_num
    _ ≤ (Real.exp (1 / 30)) ^ (50 : ℕ) :=
      pow_le_pow_left₀ (by norm_num) (by simpa [add_comm] using Real.add_one_le_exp (1 / 30)) _
    _ = _ := by rw [← Real.exp_nat_mul]; norm_num

private theorem log_third_of_five_le {r : ℝ} (hr : 5 ≤ r) : Real.log r < r / 3 := by
  have hp : 0 < r / 5 := by positivity
  have h := Real.log_le_sub_one_of_pos hp
  have he : Real.log (r / 5) + Real.log 5 = Real.log r := by
    rw [← Real.log_mul hp.ne' (by norm_num)]
    congr 1
    ring
  linarith only [h, he, log_five_lt_five_thirds, hr]

/-- The locked constant-2 inequality holds through the transition at six moduli. -/
theorem b29_six_moduli_bound (x : ℝ) (q a : ℕ) (hq : 1 ≤ q)
    (hx : (q : ℝ) < x) (hnear : x ≤ 6 * q) :
    (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) <
      2 * x / ((Nat.totient q : ℝ) * Real.log (x / (q : ℝ))) := by
  by_cases hl : x ≤ 5 * q
  · exact b29_near_modulus_bound x q a hq hx hl
  let r : ℝ := x / q
  have hq0 : 0 < q := by omega
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have h5 : 5 ≤ r := (le_div_iff₀ hqR).2 (le_of_lt (lt_of_not_ge hl))
  have h6 : r ≤ 6 := (div_le_iff₀ hqR).2 hnear
  have hlog : 0 < Real.log r := Real.log_pos (by linarith only [h5])
  have hφ0 : 0 < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.2 hq0
  have hφ : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
  have hcount := progression_prime_count_lt x q a (hqR.trans hx).le hq0
  rw [← prime_progression_endpoints] at hcount
  have hs : (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ)
      < (7 : ℝ) := hcount.trans_le (by linarith only [h6])
  have hcount6 : ((Icc 1 (Nat.floor x)).filter
      (fun p => Nat.Prime p ∧ p % q = a % q)).card ≤ 6 := by
    have hn : ((Icc 1 (Nat.floor x)).filter
        (fun p => Nat.Prime p ∧ p % q = a % q)).card < 7 := by exact_mod_cast hs
    omega
  apply (show _ ≤ (6 : ℝ) by exact_mod_cast hcount6).trans_lt
  apply (lt_div_iff₀ (mul_pos hφ0 hlog)).2
  calc
    _ ≤ 6 * ((q : ℝ) * Real.log r) := by gcongr
    _ < 6 * ((q : ℝ) * (r / 3)) := by gcongr; exact log_third_of_five_le h5
    _ = 2 * x := by dsimp [r]; field_simp; ring

#print axioms b29_six_moduli_bound

private theorem even_totient_le_half (q : ℕ) (hq : 0 < q) (he : Even q) :
    (Nat.totient q : ℝ) ≤ (q : ℝ) / 2 := by
  have h2 : 2 ∈ q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, he.two_dvd, hq.ne'⟩
  have hprod : (Nat.totient q : ℝ) = q * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun t : ℚ => (t : ℝ)) (Nat.totient_eq_mul_prod_factors q)
    push_cast at h
    exact h
  have htail : (∏ p ∈ q.primeFactors.erase 2, (1 - (p : ℝ)⁻¹)) ≤ 1 := by
    apply Finset.prod_le_one₀
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by
        exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le
      have hinv : (p : ℝ)⁻¹ ≤ 1 := by
        rw [← one_div]
        exact (div_le_iff₀ (by linarith only [hp2])).2 (by linarith only [hp2])
      exact sub_nonneg.mpr hinv
    · intro p _
      exact sub_le_self _ (by positivity)
  rw [hprod, ← Finset.insert_erase h2, Finset.prod_insert (Finset.notMem_erase _ _)]
  have h := mul_le_mul_of_nonneg_left htail (show 0 ≤ (q : ℝ) * (1 - (2 : ℝ)⁻¹) by positivity)
  rw [← mul_assoc]
  norm_num at h ⊢
  linarith

private theorem odd_prime_progression_le (x : ℝ) (q a : ℕ) (hq : 0 < q) (ho : Odd q)
    (hx : 0 ≤ x) :
    (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
      x / (2 * (q : ℝ)) + 3 / 2 := by
  classical
  let N := Nat.floor x
  let F := (Icc 1 N).filter (fun p => Nat.Prime p ∧ p % q = a % q)
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hq2 := ho.coprime_two_right
  change (F.card : ℝ) ≤ _
  by_cases hmem : 2 ∈ F
  · have h2N := (mem_Icc.mp (mem_filter.mp hmem).1).2
    have h2a : 2 ≡ a [MOD q] := (mem_filter.mp hmem).2.2
    let t := ((Ioc 0 (N + q - 2)).filter (fun n => 2 * q ∣ n))
    have hcard : (F.erase 2).card ≤ t.card := by
      apply Finset.card_le_card_of_injOn (fun p : ℕ => p + q - 2)
      · intro p hp
        have hp2 : p ≠ 2 := Finset.ne_of_mem_erase hp
        obtain ⟨hpI, hprime, hpmod⟩ := mem_filter.mp (Finset.mem_of_mem_erase hp)
        have hpge := hprime.two_le
        have hpN := (mem_Icc.mp hpI).2
        have hpodd := hprime.odd_of_ne_two hp2
        have hm : p ≡ 2 [MOD q] := (show p ≡ a [MOD q] from hpmod).trans h2a.symm
        have hd : q ∣ p - 2 := by
          apply Nat.modEq_zero_iff_dvd.mp
          apply Nat.ModEq.add_right_cancel' 2
          simpa only [Nat.sub_add_cancel hpge, zero_add] using hm
        have hdq : q ∣ p + q - 2 := by
          rw [show p + q - 2 = (p - 2) + q by omega]
          exact Nat.dvd_add hd dvd_rfl
        have hd2 : 2 ∣ p + q - 2 := by
          obtain ⟨k, hk⟩ := hpodd
          obtain ⟨j, hj⟩ := ho
          rw [Nat.dvd_iff_mod_eq_zero]
          omega
        change p + q - 2 ∈ t
        have hpPos : 0 < p + q - 2 := by omega
        have hpUpper : p + q - 2 ≤ N + q - 2 := by omega
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpPos, hpUpper⟩,
          hq2.symm.mul_dvd_of_dvd_of_dvd hd2 hdq⟩
      · intro p hp b hb h
        have hpge := (mem_filter.mp (Finset.mem_of_mem_erase (show p ∈ F.erase 2 from hp))).2.1.two_le
        have hbge := (mem_filter.mp (Finset.mem_of_mem_erase (show b ∈ F.erase 2 from hb))).2.1.two_le
        change p + q - 2 = b + q - 2 at h
        omega
    have hsize : t.card = (N + q - 2) / (2 * q) :=
      Nat.Ioc_filter_dvd_card_eq_div _ _
    have hF : F.card ≤ (N + q - 2) / (2 * q) + 1 := by
      rw [Finset.card_erase_of_mem hmem, hsize] at hcard
      omega
    have hquot : (((N + q - 2) / (2 * q) : ℕ) : ℝ) ≤ (x + q - 2) / (2 * (q : ℝ)) := by
      apply (le_div_iff₀ (by positivity)).2
      have hmul := Nat.div_mul_le_self (N + q - 2) (2 * q)
      have hcast : (((N + q - 2) / (2 * q) : ℕ) : ℝ) * (2 * (q : ℝ)) ≤
          (N : ℝ) + q - 2 := by
        have hcast' : (((N + q - 2) / (2 * q) : ℕ) : ℝ) * (2 * (q : ℝ)) ≤
            ((N + q - 2 : ℕ) : ℝ) := by exact_mod_cast hmul
        simpa only [Nat.cast_sub (by omega : 2 ≤ N + q), Nat.cast_add, Nat.cast_ofNat] using hcast'
      exact hcast.trans (by linarith only [Nat.floor_le hx])
    calc
      _ ≤ (((N + q - 2) / (2 * q) : ℕ) : ℝ) + 1 := by exact_mod_cast hF
      _ ≤ _ := by
        have hh : (x + q - 2) / (2 * (q : ℝ)) ≤ x / (2 * (q : ℝ)) + 1 / 2 := by
          apply (div_le_iff₀ (by positivity)).2
          have hcancel : x / (2 * (q : ℝ)) * (2 * (q : ℝ)) = x := by field_simp
          rw [add_mul, hcancel]
          linarith
        linarith
  · let b := Nat.chineseRemainder hq2 a 1
    have hsub : F ⊆ (Icc 1 N).filter (fun p => p ≡ (b : ℕ) [MOD q * 2]) := by
      intro p hp
      obtain ⟨hpI, hprime, hpa⟩ := mem_filter.mp hp
      have hne : p ≠ 2 := fun he => hmem (he ▸ hp)
      have hm : p ≡ 1 [MOD 2] := by
        obtain ⟨k, hk⟩ := hprime.odd_of_ne_two hne
        unfold Nat.ModEq
        omega
      exact mem_filter.mpr ⟨hpI, Nat.chineseRemainder_modEq_unique hq2 hpa hm⟩
    have hcard : (F.card : ℝ) ≤ (progressionCard N (q * 2) b : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hround := (abs_lt.mp (progression_rounding x (q * 2) b hx (Nat.mul_pos hq (by decide)))).2
    push_cast at hround
    rw [mul_comm (q : ℝ) 2] at hround
    linarith only [hcard, hround]

private theorem parity_ratio_budget {r : ℝ} (hr : 6 ≤ r) (hr40 : r ≤ 40) :
    (r + 3) * Real.log r < 4 * r := by
  have hr0 : 0 < r := by linarith
  have hlog12 : Real.log 12 < 5 / 2 := by
    rw [show (12 : ℝ) = 2 * (2 * 3) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9]
  have hlog40 : Real.log 40 < 37 / 10 := by
    rw [show (40 : ℝ) = 2 * (2 * (2 * 5)) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
    linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have htangent (t : ℝ) (ht : 0 < t) : Real.log r ≤ Real.log t + r / t - 1 := by
    have hp : 0 < r / t := div_pos hr0 ht
    have ht' := Real.log_le_sub_one_of_pos hp
    rw [Real.log_div hr0.ne' ht.ne'] at ht'
    linarith only [ht']
  by_cases h12 : r ≤ 12
  · have hl : Real.log r < 3 / 2 + r / 12 := by
      linarith only [htangent 12 (by norm_num), hlog12]
    apply (mul_lt_mul_of_pos_left hl (by linarith)).trans_le
    nlinarith only [mul_nonneg (show 0 ≤ r - 6 by linarith) (show 0 ≤ 12 - r by linarith), hr]
  · have hl : Real.log r < 27 / 10 + r / 40 := by
      linarith only [htangent 40 (by norm_num), hlog40]
    apply (mul_lt_mul_of_pos_left hl (by linarith)).trans_le
    nlinarith only [mul_nonneg (show 0 ≤ r - 12 by linarith) (show 0 ≤ 40 - r by linarith), hr40]

/-- The strict Brun–Titchmarsh constant 2 holds through forty moduli. -/
theorem b29_forty_moduli_bound (x : ℝ) (q a : ℕ) (hq : 1 ≤ q)
    (hx : (q : ℝ) < x) (hnear : x ≤ 40 * q) :
    (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) <
      2 * x / ((Nat.totient q : ℝ) * Real.log (x / (q : ℝ))) := by
  by_cases h6 : x ≤ 6 * q
  · exact b29_six_moduli_bound x q a hq hx h6
  let r := x / (q : ℝ)
  have hq0 : 0 < q := hq
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hx0 := hqR.trans hx
  have hr6 : 6 ≤ r := (le_div_iff₀ hqR).mpr (le_of_not_ge h6)
  have hr40 : r ≤ 40 := (div_le_iff₀ hqR).mpr hnear
  have hlog : 0 < Real.log r := Real.log_pos (by linarith only [hr6])
  have hφ0 : 0 < (Nat.totient q : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hprod : (q : ℝ) * r = x := by dsimp [r]; field_simp
  have hb := parity_ratio_budget hr6 hr40
  rcases Nat.even_or_odd q with he | ho
  · have hcount := progression_prime_count_lt x q a hx0.le hq0
    rw [← prime_progression_endpoints] at hcount
    apply hcount.trans_le
    apply (le_div_iff₀ (mul_pos hφ0 hlog)).mpr
    calc
      (r + 1) * ((Nat.totient q : ℝ) * Real.log r) =
          (Nat.totient q : ℝ) * ((r + 1) * Real.log r) := by ring
      _ ≤ ((q : ℝ) / 2) * ((r + 3) * Real.log r) := by
        exact mul_le_mul (even_totient_le_half q hq0 he)
          (mul_le_mul_of_nonneg_right (by linarith) hlog.le) (by positivity) (by positivity)
      _ ≤ ((q : ℝ) / 2) * (4 * r) := mul_le_mul_of_nonneg_left hb.le (by positivity)
      _ = 2 * x := by linarith only [hprod]
  · have hcount := odd_prime_progression_le x q a hq0 ho hx0.le
    have hφ : (Nat.totient q : ℝ) ≤ q := by exact_mod_cast Nat.totient_le q
    rw [show x / (2 * (q : ℝ)) = r / 2 by dsimp [r]; ring] at hcount
    apply hcount.trans_lt
    apply (lt_div_iff₀ (mul_pos hφ0 hlog)).mpr
    calc
      (r / 2 + 3 / 2) * ((Nat.totient q : ℝ) * Real.log r) ≤
          (q : ℝ) * ((r + 3) * Real.log r) / 2 := by
        have hm := mul_le_mul_of_nonneg_right hφ
          (show 0 ≤ (r + 3) * Real.log r from mul_nonneg (by linarith) hlog.le)
        linarith only [hm]
      _ < (q : ℝ) * (4 * r) / 2 := by
        exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hb hqR) (by norm_num)
      _ = 2 * x := by linarith only [hprod]

#print axioms b29_forty_moduli_bound

end SharpBounds
end

section

open Finset
open scoped Classical

namespace SharpBounds

private theorem prime_gt_five_coprime_of_dvd_thirty {p w : ℕ} (hp : p.Prime)
    (h5 : 5 < p) (hw : w ∣ 30) : p.Coprime w := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have h30 : p ∣ 2 * (3 * 5) := hd.trans hw
  rcases hp.dvd_mul.mp h30 with h2 | h35
  · exact (not_le_of_gt (by omega : 2 < p)) (Nat.le_of_dvd (by decide) h2)
  · rcases hp.dvd_mul.mp h35 with h3 | h5'
    · exact (not_le_of_gt (by omega : 3 < p)) (Nat.le_of_dvd (by decide) h3)
    · exact (not_le_of_gt h5) (Nat.le_of_dvd (by decide) h5')

private theorem wheel_progression_bound (x : ℝ) (q a w : ℕ) (hx : 0 ≤ x)
    (hq : 0 < q) (hw : 0 < w) (hqw : q.Coprime w) (hw30 : w ∣ 30) :
    (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
      (w.totient : ℝ) * (x / ((q : ℝ) * (w : ℝ)) + 1) + 3 := by
  let N := Nat.floor x
  let F := (Icc 1 N).filter (fun p => Nat.Prime p ∧ p % q = a % q)
  let A := F.filter (fun p => 5 < p)
  let R := (range w).filter (fun b => w.Coprime b)
  let f (p : ℕ) := p % w
  have hmap : (A : Set ℕ).MapsTo f R := by
    intro p hp
    have ⟨hpF, hp5⟩ := mem_filter.mp (show p ∈ A from hp)
    have hprime := (mem_filter.mp hpF).2.1
    have hc := prime_gt_five_coprime_of_dvd_thirty hprime hp5 hw30
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt p hw), ?_⟩
    change w.gcd (p % w) = 1
    rw [Nat.gcd_comm, ← Nat.gcd_rec w p]
    exact hc.symm
  have hfiber (b : ℕ) (hb : b ∈ R) :
      ((A.filter (fun p => f p = b)).card : ℝ) ≤ x / ((q : ℝ) * (w : ℝ)) + 1 := by
    let c := Nat.chineseRemainder hqw a b
    have hb0 : b < w := mem_range.mp (mem_filter.mp hb).1
    have hsub : A.filter (fun p => f p = b) ⊆
        (Icc 1 N).filter (fun p => p ≡ (c : ℕ) [MOD q * w]) := by
      intro p hp
      obtain ⟨hpA, hpmod⟩ := mem_filter.mp hp
      obtain ⟨hpI, _, hqa⟩ := mem_filter.mp (mem_filter.mp hpA).1
      have hwmod : p ≡ b [MOD w] := by
        change p % w = b % w
        rw [Nat.mod_eq_of_lt hb0]
        exact hpmod
      exact mem_filter.mpr ⟨hpI, Nat.chineseRemainder_modEq_unique hqw hqa hwmod⟩
    have hcard : ((A.filter (fun p => f p = b)).card : ℝ) ≤
        (progressionCard N (q*w) c : ℝ) := by
      exact_mod_cast card_le_card hsub
    have hright := (abs_lt.mp (progression_rounding x (q*w) c hx (Nat.mul_pos hq hw))).2
    push_cast at hright
    linarith only [hcard, hright]
  have hA : (A.card : ℝ) ≤ (w.totient : ℝ) * (x / ((q : ℝ) * (w : ℝ)) + 1) := by
    rw [card_eq_sum_card_fiberwise hmap]
    push_cast
    calc
      _ ≤ ∑ _b ∈ R, (x / ((q : ℝ) * (w : ℝ)) + 1) := sum_le_sum hfiber
      _ = _ := by simp [Nat.totient, R, nsmul_eq_mul, mul_add]
  have hsmall : F.filter (fun p => ¬ 5 < p) ⊆ ({2, 3, 5} : Finset ℕ) := by
    intro p hp
    obtain ⟨hpF, hp5⟩ := mem_filter.mp hp
    have hpp := (mem_filter.mp hpF).2.1
    have hp24 : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 := by
      have h := hpp.two_le
      omega
    rcases hp24 with rfl | rfl | rfl | rfl
    · simp
    · simp
    · have h := (Nat.dvd_prime hpp).mp (show 2 ∣ (4 : ℕ) by decide)
      omega
    · simp
  have hsplit : F.card ≤ A.card + 3 := by
    have h := card_le_card hsmall
    have he : A.card + (F.filter (fun p => ¬ 5 < p)).card = F.card := by
      simpa [A] using Finset.sum_filter_add_sum_filter_not F (fun p => 5 < p) (fun _ => (1 : ℕ))
    rw [show ({2, 3, 5} : Finset ℕ).card = 3 by decide] at h
    omega
  have hreal : (F.card : ℝ) ≤ (A.card : ℝ) + 3 := by exact_mod_cast hsplit
  linarith only [hA, hreal]

theorem totient_product_real (q : ℕ) :
    (q.totient : ℝ) = (q : ℝ) * ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by
  have h := congrArg (fun t : ℚ => (t : ℝ)) (Nat.totient_eq_mul_prod_factors q)
  push_cast at h
  exact h

theorem totient_ratio_mono_dvd {d q : ℕ} (hd : 0 < d) (hq : 0 < q) (hdq : d ∣ q) :
    (q.totient : ℝ) / q ≤ (d.totient : ℝ) / d := by
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
  rw [totient_product_real q, totient_product_real d, mul_div_assoc, mul_div_assoc]
  have hsub := Nat.primeFactors_mono hdq hq.ne'
  suffices hprod : (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)) ≤
      ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) by
    calc
      _ = ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹) := by field_simp
      _ ≤ ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹) := hprod
      _ = _ := by field_simp
  apply Finset.prod_le_prod_of_subset_of_le_one₀ hsub
  · intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    have hinv : (p : ℝ)⁻¹ ≤ 1 := by
      rw [← one_div]
      exact (div_le_iff₀ (by linarith only [hp2])).mpr (by linarith only [hp2])
    exact sub_nonneg.mpr hinv
  · intro p _ _
    exact sub_le_self _ (by positivity)

/-- Counting the prime progression with the wheel of thirty gives a comparison
that is uniform in the modulus, including divisors of the wheel. -/
theorem wheel_thirty_weighted_count (x : ℝ) (q a : ℕ) (hx : 0 ≤ x) (hq : 0 < q) :
    ((q.totient : ℝ) / q) *
        (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
      (4 / 15 : ℝ) * (x / q) + 11 := by
  let d := (30 : ℕ).gcd q
  let w := 30 / d
  let α := (q.totient : ℝ) / q
  let r := x / (q : ℝ)
  have h30 : Squarefree (30 : ℕ) := by
    change Squarefree (2 * (3 * 5))
    exact Nat.squarefree_mul_iff.mpr ⟨by decide, Nat.prime_two.squarefree,
      Nat.squarefree_mul_iff.mpr ⟨by decide, (by decide : Nat.Prime 3).squarefree,
        (by decide : Nat.Prime 5).squarefree⟩⟩
  have hd30 : d ∣ 30 := Nat.gcd_dvd_left _ _
  have hdq : d ∣ q := Nat.gcd_dvd_right _ _
  have hd : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero (by decide) hd30)
  have hdw : d*w = 30 := Nat.mul_div_cancel' hd30
  have hw : 0 < w := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hdw
    contradiction
  have hw30 : w ∣ 30 := ⟨d, by rw [mul_comm, hdw]⟩
  have hqw : q.Coprime w := by
    apply Nat.Coprime.symm
    apply (Nat.disjoint_primeFactors hw.ne' hq.ne').mp
    change Disjoint ((30 : ℕ) / ((30 : ℕ).gcd q)).primeFactors q.primeFactors
    rw [Nat.primeFactors_div_gcd h30 hq.ne']
    exact Finset.disjoint_left.mpr fun _ hp hq' => (Finset.mem_sdiff.mp hp).2 hq'
  have hφprod : d.totient*w.totient = 8 := by
    have hcop : d.Coprime w := Nat.coprime_of_squarefree_mul (hdw.symm ▸ h30)
    rw [← Nat.totient_mul hcop, hdw]
    decide
  have hφw : (w.totient : ℝ) ≤ 8 := by
    have hdφ := Nat.totient_pos.mpr hd
    have h := Nat.mul_le_mul_right w.totient (show 1 ≤ d.totient from hdφ)
    rw [one_mul, hφprod] at h
    exact_mod_cast h
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    apply (div_le_iff₀ hqR).mpr
    rw [one_mul]
    exact_mod_cast Nat.totient_le q
  have hratio : α * ((w.totient : ℝ) / w) ≤ 4 / 15 := by
    calc
      _ ≤ ((d.totient : ℝ) / d) * ((w.totient : ℝ) / w) :=
        mul_le_mul_of_nonneg_right (totient_ratio_mono_dvd hd hq hdq) (by positivity)
      _ = _ := by
        rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, hφprod, hdw]
        norm_num
  have hraw := wheel_progression_bound x q a w hx hq hw hqw hw30
  rw [← div_div] at hraw
  change _ ≤ (w.totient : ℝ) * (r / w + 1) + 3 at hraw
  change α * _ ≤ (4 / 15 : ℝ) * r + 11
  calc
    _ ≤ α * ((w.totient : ℝ) * (r / w + 1) + 3) := mul_le_mul_of_nonneg_left hraw hα0
    _ = (α * ((w.totient : ℝ) / w)) * r + α * ((w.totient : ℝ) + 3) := by ring
    _ ≤ _ := by
      apply add_le_add (mul_le_mul_of_nonneg_right hratio (div_nonneg hx hqR.le))
      exact (mul_le_mul_of_nonneg_right hα1 (by positivity)).trans (by linarith only [hφw])

private theorem wheel_tangent {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    Real.log r ≤ Real.log t + r / t - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hr ht)
  rw [Real.log_div hr.ne' ht.ne'] at h
  linarith only [h]

private theorem wheel_log_budget {r : ℝ} (hr : 40 ≤ r) (h1440 : r ≤ 1440) :
    ((4 / 15 : ℝ) * r + 11) * Real.log r < 2*r := by
  have hr0 : 0 < r := by linarith only [hr]
  have hfac : 0 ≤ (4 / 15 : ℝ) * r + 11 := by positivity
  have h40 : Real.log 40 ≤ 36889 / 10000 := by
    rw [show (40 : ℝ) = 2^3*5 by norm_num, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith only [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have h240 : Real.log 240 ≤ 54807 / 10000 := by
    rw [show (240 : ℝ) = 2^4*3*5 by norm_num, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  have h1200 : Real.log 1200 ≤ 70901 / 10000 := by
    rw [show (1200 : ℝ) = 2^4*3*5^2 by norm_num, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]
  by_cases h100 : r ≤ 100
  · have hl : Real.log r ≤ 36889 / 10000 + r/40 - 1 := by
      linarith only [wheel_tangent hr0 (by norm_num : 0 < (40 : ℝ)), h40]
    apply (mul_le_mul_of_nonneg_left hl hfac).trans_lt
    nlinarith only [hr, h100, mul_nonneg (show 0 ≤ r-40 by linarith) (show 0 ≤ 100-r by linarith)]
  · by_cases h500 : r ≤ 500
    · have hl : Real.log r ≤ 54807 / 10000 + r/240 - 1 := by
        linarith only [wheel_tangent hr0 (by norm_num : 0 < (240 : ℝ)), h240]
      apply (mul_le_mul_of_nonneg_left hl hfac).trans_lt
      nlinarith only [h100, h500, mul_nonneg (show 0 ≤ r-100 by linarith) (show 0 ≤ 500-r by linarith)]
    · have hl : Real.log r ≤ 70901 / 10000 + r/1200 - 1 := by
        linarith only [wheel_tangent hr0 (by norm_num : 0 < (1200 : ℝ)), h1200]
      apply (mul_le_mul_of_nonneg_left hl hfac).trans_lt
      nlinarith only [h500, h1440, mul_nonneg (show 0 ≤ r-500 by linarith)
        (show 0 ≤ 1440-r by linarith)]

/-- The strict Brun–Titchmarsh constant two through 1440 moduli. -/
theorem b29_1440_moduli_bound (x : ℝ) (q a : ℕ) (hq : 1 ≤ q)
    (hx : (q : ℝ) < x) (hnear : x ≤ 1440 * q) :
    (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) <
      2 * x / ((Nat.totient q : ℝ) * Real.log (x / (q : ℝ))) := by
  by_cases h40 : x ≤ 40 * q
  · exact b29_forty_moduli_bound x q a hq hx h40
  let r := x / (q : ℝ)
  let n : ℝ := (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℕ)
  have hq0 : 0 < q := hq
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hr40 : 40 ≤ r := (le_div_iff₀ hqR).mpr (le_of_not_ge h40)
  have hrL : r ≤ 1440 := (div_le_iff₀ hqR).mpr hnear
  have hlog : 0 < Real.log r := Real.log_pos (by linarith only [hr40])
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hw := wheel_thirty_weighted_count x q a (hqR.trans hx).le hq0
  apply (lt_div_iff₀ (mul_pos hφ hlog)).mpr
  change n * ((q.totient : ℝ) * Real.log r) < 2*x
  calc
    _ = (q : ℝ) * ((((q.totient : ℝ) / q) * n) * Real.log r) := by field_simp
    _ ≤ (q : ℝ) * (((4 / 15 : ℝ) * r + 11) * Real.log r) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw hlog.le) hqR.le
    _ < (q : ℝ) * (2*r) := mul_lt_mul_of_pos_left (wheel_log_budget hr40 hrL) hqR
    _ = _ := by dsimp [r]; field_simp

#print axioms wheel_thirty_weighted_count
#print axioms b29_1440_moduli_bound

end SharpBounds
end

section

open Finset
open scoped ArithmeticFunction.Moebius

namespace SharpBounds

private noncomputable def inverseWeight : ArithmeticFunction ℝ :=
  ⟨fun n => (n : ℝ)⁻¹, by simp⟩

private theorem inverseWeight_multiplicative : inverseWeight.IsMultiplicative := by
  constructor
  · change (1 : ℝ)⁻¹ = 1
    simp
  · intro m n _
    change ((m * n : ℕ) : ℝ)⁻¹ = (m : ℝ)⁻¹ * (n : ℝ)⁻¹
    rw [Nat.cast_mul, mul_inv]

private theorem coprime_indicator_eq_mobius (w n : ℕ) (hw : w ≠ 0) :
    (∑ d ∈ w.divisors, if d ∣ n then (μ d : ℝ) else 0) =
      if w.Coprime n then (1 : ℝ) else 0 := by
  have hg : w.gcd n ≠ 0 := Nat.gcd_ne_zero_left hw
  have he : w.divisors.filter (· ∣ n) = (w.gcd n).divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    exact ⟨fun h => ⟨Nat.dvd_gcd h.1.1 h.2, hg⟩, fun h =>
      ⟨⟨h.1.trans (Nat.gcd_dvd_left _ _), hw⟩, h.1.trans (Nat.gcd_dvd_right _ _)⟩⟩
  rw [← Finset.sum_filter, he]
  have h := congrArg (fun a : ArithmeticFunction ℝ => a (w.gcd n))
    ArithmeticFunction.coe_moebius_mul_coe_zeta
  simpa only [Nat.coprime_iff_gcd_eq_one, ArithmeticFunction.coe_mul_zeta_apply,
    ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply] using h

private theorem sum_mobius_div_eq_totient_ratio (w : ℕ) (hw : 0 < w) :
    (∑ d ∈ w.divisors, (μ d : ℝ) / d) = (w.totient : ℝ) / w := by
  have hp := (inverseWeight_multiplicative.prodPrimeFactors_one_sub inverseWeight hw.ne').symm
  change (∑ d ∈ w.divisors, (μ d : ℝ) * (d : ℝ)⁻¹) =
    ∏ p ∈ w.primeFactors, (1 - (p : ℝ)⁻¹) at hp
  have hwR : (w : ℝ) ≠ 0 := by exact_mod_cast hw.ne'
  calc
    _ = ∏ p ∈ w.primeFactors, (1 - (p : ℝ)⁻¹) := by
      simpa only [div_eq_mul_inv] using hp
    _ = _ := by
      rw [totient_product_real, mul_comm (w : ℝ), mul_div_cancel_right₀ _ hwR]

private theorem coprime_progression_count (x : ℝ) (q a w : ℕ) (hx : 0 ≤ x)
    (hq : 0 < q) (hs : Squarefree w) (hc : q.Coprime w) :
    (((Icc 1 (Nat.floor x)).filter (fun n => n ≡ a [MOD q] ∧ w.Coprime n)).card : ℝ) ≤
      (x / q) * ((w.totient : ℝ) / w) + (w.divisors.card : ℝ) := by
  let C := (Icc 1 (Nat.floor x)).filter (fun n => n ≡ a [MOD q])
  let K (d : ℕ) : ℝ := ((C.filter fun n => d ∣ n).card : ℝ)
  let M (d : ℕ) : ℝ := x / ((q : ℝ) * d)
  have hw : 0 < w := Nat.pos_of_ne_zero hs.ne_zero
  have hround (d : ℕ) (hd : d ∈ w.divisors) : |K d - M d| < 1 := by
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hd0 : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hs.ne_zero hdvd)
    have h := progression_crt_rounding x a q d hx hq hd0 (hc.coprime_dvd_right hdvd)
    simpa only [K, C, M, Finset.filter_filter] using h
  have hincl :
      (((Icc 1 (Nat.floor x)).filter (fun n => n ≡ a [MOD q] ∧ w.Coprime n)).card : ℝ) =
        ∑ d ∈ w.divisors, (μ d : ℝ) * K d := by
    calc
      _ = ∑ n ∈ C, if w.Coprime n then (1 : ℝ) else 0 := by
        rw [Finset.sum_boole]
        simp only [C, Finset.filter_filter]
      _ = ∑ n ∈ C, ∑ d ∈ w.divisors, if d ∣ n then (μ d : ℝ) else 0 :=
        sum_congr rfl fun n _ => (coprime_indicator_eq_mobius w n hs.ne_zero).symm
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro d _
        simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, K]
        ring
  calc
    _ = ∑ d ∈ w.divisors, (μ d : ℝ) * K d := hincl
    _ ≤ ∑ d ∈ w.divisors, ((μ d : ℝ) * M d + 1) := by
      apply Finset.sum_le_sum
      intro d hd
      have hμ : |(μ d : ℝ)| = 1 := by
        exact_mod_cast ArithmeticFunction.abs_moebius_eq_one_of_squarefree
          (Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd) hs)
      have hrem : (μ d : ℝ) * (K d - M d) ≤ 1 := by
        calc
          _ ≤ |(μ d : ℝ) * (K d - M d)| := le_abs_self _
          _ = |K d - M d| := by rw [abs_mul, hμ, one_mul]
          _ ≤ 1 := (hround d hd).le
      linarith only [hrem]
    _ = (x / q) * (∑ d ∈ w.divisors, (μ d : ℝ) / d) + (w.divisors.card : ℝ) := by
      rw [sum_add_distrib, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro d _
        dsimp only [M]
        rw [← div_div]
        ring
      · simp
    _ = _ := by rw [sum_mobius_div_eq_totient_ratio w hw]

private def wheelProduct (T : Finset ℕ) : ℕ := ∏ p ∈ T, p

/-- A squarefree wheel gives an upper bound for a prime progression using the
local CRT rounding errors. The additive term depends on the number of wheel
primes, even for moduli sharing some of those primes. -/
theorem mobius_wheel_weighted_count (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime)
    (x : ℝ) (q a : ℕ) (hx : 0 ≤ x) (hq : 0 < q) :
    ((q.totient : ℝ) / q) *
        (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
      ((wheelProduct T).totient : ℝ) / wheelProduct T * (x / q) +
        ((2 ^ T.card : ℕ) : ℝ) + (T.card : ℝ) := by
  let W := wheelProduct T
  let d := W.gcd q
  let w := W / d
  let α := (q.totient : ℝ) / q
  let r := x / (q : ℝ)
  have hW : Squarefree W := by
    apply squarefree_prod_of_pairwise_isCoprime
    · intro p hp l hl hne
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hT p hp) (hT l hl)).mpr hne)
    · intro p hp
      exact (hT p hp).squarefree
  have hF : W.primeFactors = T := Nat.primeFactors_prod hT
  have hdW : d ∣ W := Nat.gcd_dvd_left _ _
  have hdq : d ∣ q := Nat.gcd_dvd_right _ _
  have hd : 0 < d := Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hW.ne_zero hdW)
  have hmul : d * w = W := Nat.mul_div_cancel' hdW
  have hwW : w ∣ W := ⟨d, by rw [mul_comm, hmul]⟩
  have hws := Squarefree.squarefree_of_dvd hwW hW
  have hw := Nat.pos_of_ne_zero hws.ne_zero
  have hqw : q.Coprime w := by
    apply Nat.Coprime.symm
    apply (Nat.disjoint_primeFactors hw.ne' hq.ne').mp
    change Disjoint (W / W.gcd q).primeFactors q.primeFactors
    rw [Nat.primeFactors_div_gcd hW hq.ne']
    exact Finset.disjoint_left.mpr fun _ hp hq' => (Finset.mem_sdiff.mp hp).2 hq'
  have hdw : d.Coprime w := Nat.coprime_of_squarefree_mul (hmul.symm ▸ hW)
  have hφprod : d.totient * w.totient = W.totient := by rw [← Nat.totient_mul hdw, hmul]
  have hdiv : w.divisors.card ≤ 2 ^ T.card := by
    apply (card_le_card (Nat.divisors_subset_of_dvd hW.ne_zero hwW)).trans
    rw [Nat.card_divisors hW.ne_zero, hF]
    calc
      _ ≤ ∏ p ∈ T, (2 : ℕ) :=
        Finset.prod_le_prod fun p hp => Nat.succ_le_succ (hW.natFactorization_le_one p)
      _ = _ := prod_const _
  let F := (Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)
  let S := (Icc 1 (Nat.floor x)).filter (fun p => p ≡ a [MOD q] ∧ w.Coprime p)
  have hsub : F ⊆ T ∪ S := by
    intro p hp
    have ⟨hpI, hprime, hmod⟩ := mem_filter.mp hp
    by_cases hpT : p ∈ T
    · exact mem_union_left _ hpT
    · apply mem_union_right
      refine mem_filter.mpr ⟨hpI, hmod, Nat.Coprime.symm ?_⟩
      apply hprime.coprime_iff_not_dvd.mpr
      intro h
      have hm : p ∈ W.primeFactors := Nat.mem_primeFactors.mpr
        ⟨hprime, h.trans hwW, hW.ne_zero⟩
      exact hpT (hF ▸ hm)
  have hcount : (F.card : ℝ) ≤ (T.card : ℝ) + S.card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le T S)
  have hcrt := coprime_progression_count x q a w hx hq hws hqw
  have hraw : (F.card : ℝ) ≤ r * ((w.totient : ℝ) / w) + (w.divisors.card : ℝ) + (T.card : ℝ) := by
    change (S.card : ℝ) ≤ r * ((w.totient : ℝ) / w) + (w.divisors.card : ℝ) at hcrt
    linarith only [hcount, hcrt]
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := by
    apply (div_le_iff₀ hqR).mpr
    rw [one_mul]
    exact_mod_cast Nat.totient_le q
  have hratio : α * ((w.totient : ℝ) / w) ≤ (W.totient : ℝ) / W := by
    calc
      _ ≤ ((d.totient : ℝ) / d) * ((w.totient : ℝ) / w) :=
        mul_le_mul_of_nonneg_right (totient_ratio_mono_dvd hd hq hdq) (by positivity)
      _ = _ := by rw [div_mul_div_comm, ← Nat.cast_mul, ← Nat.cast_mul, hφprod, hmul]
  change α * (F.card : ℝ) ≤ _
  calc
    _ ≤ α * (r * ((w.totient : ℝ) / w) + (w.divisors.card : ℝ) + (T.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hraw hα0
    _ = (α * ((w.totient : ℝ) / w)) * r + α * (w.divisors.card : ℝ) + α * (T.card : ℝ) := by ring
    _ ≤ _ := by
      apply add_le_add (add_le_add (mul_le_mul_of_nonneg_right hratio (div_nonneg hx hqR.le)) ?_) ?_
      · exact (mul_le_mul_of_nonneg_right hα1 (by positivity)).trans (by
          rw [one_mul]
          exact_mod_cast hdiv)
      · simpa only [one_mul] using mul_le_mul_of_nonneg_right hα1 (show 0 ≤ (T.card : ℝ) by positivity)

#print axioms mobius_wheel_weighted_count

private def wheelPrimes (k : ℕ) : Finset ℕ :=
  ([2,3,5,7,11,13,17,19,23,29,31].take k).toFinset

private theorem wheelPrimes_prime (k p : ℕ) (hp : p ∈ wheelPrimes k) : p.Prime := by
  have hm : p ∈ ([2,3,5,7,11,13,17,19,23,29,31] : List ℕ) :=
    List.mem_of_mem_take (List.mem_toFinset.mp hp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem wheel_numeric_count (k : ℕ) (A B : ℝ)
    (hA : (∏ p ∈ wheelPrimes k, (1 - (p : ℝ)⁻¹)) = A)
    (hB : ((2 ^ (wheelPrimes k).card : ℕ) : ℝ) + ((wheelPrimes k).card : ℝ) = B)
    (x : ℝ) (q a : ℕ) (hx : 0 ≤ x) (hq : 0 < q) :
    ((q.totient : ℝ) / q) *
        (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
      A * (x / q) + B := by
  let W := wheelProduct (wheelPrimes k)
  have hW : 0 < W := Finset.prod_pos fun p hp => (wheelPrimes_prime k p hp).pos
  have hWR : (W : ℝ) ≠ 0 := by exact_mod_cast hW.ne'
  have hfac : W.primeFactors = wheelPrimes k := Nat.primeFactors_prod (wheelPrimes_prime k)
  have hratio : (W.totient : ℝ) / W = A := by
    rw [totient_product_real, hfac, hA, mul_comm (W : ℝ), mul_div_cancel_right₀ _ hWR]
  have h := mobius_wheel_weighted_count (wheelPrimes k) (wheelPrimes_prime k) x q a hx hq
  change _ ≤ (W.totient : ℝ) / W * _ + _ + _ at h
  rw [hratio, add_assoc, hB] at h
  exact h

private theorem wheel_budget_interval {r lo hi t u A B : ℝ} (hr : 0 < r)
    (hlo : lo ≤ r) (hhi : r ≤ hi) (hspan : lo < hi) (ht : 0 < t)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hlog : Real.log t ≤ u)
    (hl : (A*lo+B)*(u+lo/t-1) < 2*lo)
    (hh : (A*hi+B)*(u+hi/t-1) < 2*hi) :
    (A*r+B)*Real.log r < 2*r := by
  have h := Real.log_le_sub_one_of_pos (div_pos hr ht)
  rw [Real.log_div hr.ne' ht.ne'] at h
  have htangent : Real.log r ≤ u + r/t - 1 := by linarith only [h, hlog]
  apply (mul_le_mul_of_nonneg_left htangent (add_nonneg (mul_nonneg hA hr.le) hB)).trans_lt
  let f (x : ℝ) := 2*x - (A*x+B)*(u+x/t-1)
  have hmul : (hi-lo)*f r =
      (hi-r)*f lo + (r-lo)*f hi + (hi-lo)*(A/t)*(r-lo)*(hi-r) := by dsimp [f]; ring
  have h1 : 0 < f lo := sub_pos.mpr hl
  have h2 : 0 < f hi := sub_pos.mpr hh
  have hs : 0 < (hi-r)*f lo + (r-lo)*f hi := by
    rcases hhi.lt_or_eq with hlt | heq
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr hlt) h1)
        (mul_nonneg (sub_nonneg.mpr hlo) h2.le)
    · subst r
      rw [sub_self, zero_mul, zero_add]
      exact mul_pos (sub_pos.mpr hspan) h2
  have hc : 0 ≤ (hi-lo)*(A/t)*(r-lo)*(hi-r) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hspan.le) (div_nonneg hA ht.le))
      (sub_nonneg.mpr hlo)) (sub_nonneg.mpr hhi)
  have hp : 0 < (hi-lo)*f r := by rw [hmul]; exact add_pos_of_pos_of_nonneg hs hc
  have hf : 0 < f r := lt_of_not_ge fun hn =>
    hp.not_ge (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hspan.le) hn)
  exact sub_pos.mp hf

private theorem strict_bound_of_wheel
    (x : ℝ) (q a : ℕ) (A B : ℝ) (hq : 1 ≤ q) (hr : 1 < x / (q : ℝ))
    (hcount : ((q.totient : ℝ) / q) *
        (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
        A * (x / q) + B)
    (hbudget : (A*(x/(q : ℝ))+B)*Real.log (x/(q : ℝ)) < 2*(x/(q : ℝ))) :
    (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) <
      2 * x / ((Nat.totient q : ℝ) * Real.log (x / (q : ℝ))) := by
  let n : ℝ := (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℕ)
  have hq0 : 0 < q := hq
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hlog := Real.log_pos hr
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  apply (lt_div_iff₀ (mul_pos hφ hlog)).mpr
  change n * ((q.totient : ℝ) * Real.log (x / (q : ℝ))) < 2*x
  calc
    _ = (q : ℝ) * ((((q.totient : ℝ) / q) * n) * Real.log (x / (q : ℝ))) := by field_simp
    _ ≤ (q : ℝ) * ((A*(x/(q : ℝ))+B)*Real.log (x/(q : ℝ))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcount hlog.le) hqR.le
    _ < (q : ℝ) * (2*(x/(q : ℝ))) := mul_lt_mul_of_pos_left hbudget hqR
    _ = _ := by field_simp

private theorem log2400_bound : Real.log 2400 ≤ 77833 / 10000 := by
  rw [show (2400 : ℝ) = 2^5*3*5^2 by norm_num, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private theorem log9600_bound : Real.log 9600 ≤ 91696 / 10000 := by
  rw [show (9600 : ℝ) = 2^7*3*5^2 by norm_num, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private theorem log28800_bound : Real.log 28800 ≤ 102682 / 10000 := by
  rw [show (28800 : ℝ) = 2^7*3^2*5^2 by norm_num, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private theorem log96000_bound : Real.log 96000 ≤ 114722 / 10000 := by
  rw [show (96000 : ℝ) = 2^8*3*5^3 by norm_num, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private theorem log216000_bound : Real.log 216000 ≤ 122831 / 10000 := by
  rw [show (216000 : ℝ) = 2^6*3^3*5^3 by norm_num, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
  linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

private theorem log240000_bound : Real.log 240000 ≤ 123884 / 10000 := by
  rw [show (240000 : ℝ) = 2^7*3*5^4 by norm_num, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
  linarith only [Real.log_two_lt_d9, Real.log_three_lt_d9, Real.log_five_lt_d9]

/-- The strict Brun–Titchmarsh constant two through 240000 moduli. -/
theorem b29_240000_moduli_bound (x : ℝ) (q a : ℕ) (hq : 1 ≤ q)
    (hx : (q : ℝ) < x) (hnear : x ≤ 240000 * q) :
    (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) <
      2 * x / ((Nat.totient q : ℝ) * Real.log (x / (q : ℝ))) := by
  by_cases hfirst : x ≤ 1440 * q
  · exact b29_1440_moduli_bound x q a hq hx hfirst
  let r := x / (q : ℝ)
  have hq0 : 0 < q := hq
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hx0 := hqR.trans hx
  have hr1 : 1 < r := (lt_div_iff₀ hqR).mpr (by simpa only [one_mul] using hx)
  have hr0 : 0 < r := by linarith only [hr1]
  have h1440 : 1440 ≤ r := (le_div_iff₀ hqR).mpr (le_of_not_ge hfirst)
  have hlast : r ≤ 240000 := (div_le_iff₀ hqR).mpr hnear
  by_cases h29700 : r ≤ 29700
  · have hc := wheel_numeric_count 6 (5760/30030) 70 (by norm_num [wheelPrimes, Finset.prod_insert])
      (by norm_num [wheelPrimes]) x q a hx0.le hq0
    apply strict_bound_of_wheel x q a _ _ hq hr1 hc
    by_cases h5000 : r ≤ 5000
    · exact wheel_budget_interval hr0 h1440 h5000 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) log2400_bound (by norm_num) (by norm_num)
    · by_cases h15000 : r ≤ 15000
      · exact wheel_budget_interval hr0 (le_of_not_ge h5000) h15000 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) log9600_bound (by norm_num) (by norm_num)
      · exact wheel_budget_interval hr0 (le_of_not_ge h15000) h29700 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) log28800_bound (by norm_num) (by norm_num)
  · by_cases h100000 : r ≤ 100000
    · have hc := wheel_numeric_count 8 (1658880/9699690) 264
        (by norm_num [wheelPrimes, Finset.prod_insert]) (by norm_num [wheelPrimes]) x q a hx0.le hq0
      apply strict_bound_of_wheel x q a _ _ hq hr1 hc
      exact wheel_budget_interval hr0 (le_of_not_ge h29700) h100000 (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) log96000_bound (by norm_num) (by norm_num)
    · by_cases h216000 : r ≤ 216000
      · have hc := wheel_numeric_count 10 (1021870080/6469693230) 1034
          (by norm_num [wheelPrimes, Finset.prod_insert]) (by norm_num [wheelPrimes]) x q a hx0.le hq0
        apply strict_bound_of_wheel x q a _ _ hq hr1 hc
        exact wheel_budget_interval hr0 (le_of_not_ge h100000) h216000 (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) log216000_bound (by norm_num) (by norm_num)
      · have hc := wheel_numeric_count 11 (30656102400/200560490130) 2059
          (by norm_num [wheelPrimes, Finset.prod_insert]) (by norm_num [wheelPrimes]) x q a hx0.le hq0
        apply strict_bound_of_wheel x q a _ _ hq hr1 hc
        exact wheel_budget_interval hr0 (le_of_not_ge h216000) hlast (by norm_num)
          (by norm_num) (by norm_num) (by norm_num) log240000_bound (by norm_num) (by norm_num)

#print axioms b29_240000_moduli_bound

end SharpBounds
end

section

open Finset

namespace ModeFiveSelberg

private noncomputable def inverseNatHom : ℕ →* ℝ where
  toFun n := (n : ℝ)⁻¹
  map_one' := by simp
  map_mul' a b := by simp [mul_comm]

theorem prime_factor_reciprocal_product (n : ℕ) (hn : n ≠ 0) :
    (∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) = (n : ℝ) / n.totient := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  have hφ : (n.totient : ℝ) = n * ∏ p ∈ n.primeFactors, (1 - (p : ℝ)⁻¹) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) (Nat.totient_eq_mul_prod_factors n)
    push_cast at h
    exact h
  rw [Finset.prod_inv_distrib, div_eq_mul_inv, hφ, mul_inv, ← mul_assoc,
    mul_inv_cancel₀ hnR, one_mul]

private theorem inverse_profile_sum_le (A : Finset ℕ) {d q : ℕ}
    (hd : d ≠ 0) (hq : q ≠ 0) (hc : d.Coprime q)
    (hA : ∀ n ∈ A, n ≠ 0 ∧ d ∣ n ∧ n.primeFactors ⊆ d.primeFactors ∪ q.primeFactors) :
    (∑ n ∈ A, (n : ℝ)⁻¹) ≤ ((q : ℝ) / q.totient) * (d.totient : ℝ)⁻¹ := by
  let T := d.primeFactors ∪ q.primeFactors
  have hprime (p : ℕ) (hp : p ∈ T) : p.Prime := by
    rcases Finset.mem_union.mp hp with h | h
    · exact Nat.prime_of_mem_primeFactors h
    · exact Nat.prime_of_mem_primeFactors h
  have hgeom := EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_geometric
    (f := inverseNatHom) (fun {p} hp => by
      change ‖(p : ℝ)⁻¹‖ < 1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), ← one_div]
      exact (div_lt_iff₀ (by exact_mod_cast hp.pos)).mpr (by
        rw [one_mul]
        exact_mod_cast hp.one_lt)) T
  have hfilter : T.filter Nat.Prime = T := Finset.filter_eq_self.mpr hprime
  have hgeom' : (∑' m : Nat.factoredNumbers T, (m.val : ℝ)⁻¹) =
      (d : ℝ) / d.totient * ((q : ℝ) / q.totient) := by
    change (∑' m : Nat.factoredNumbers T, inverseNatHom m.val) = _
    rw [hgeom.2.tsum_eq, hfilter, Finset.prod_union hc.disjoint_primeFactors]
    change (∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) *
        (∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹) = _
    rw [prime_factor_reciprocal_product d hd, prime_factor_reciprocal_product q hq]
  let e : ↥A ↪ Nat.factoredNumbers T :=
    ⟨fun n => ⟨n.val / d, by
      have ⟨hn, hdn, hs⟩ := hA n.val n.property
      have hmul := Nat.mul_div_cancel' hdn
      have hq0 : n.val / d ≠ 0 := by
        intro hz
        exact hn (by simpa [hz] using hmul.symm)
      exact Nat.mem_factoredNumbers_of_primeFactors_subset hq0
        ((Nat.primeFactors_mono (Nat.div_dvd_of_dvd hdn) hn).trans hs)⟩,
      fun a b h => by
        apply Subtype.ext
        have hh : a.val / d = b.val / d := congrArg Subtype.val h
        calc
          _ = d * (a.val / d) := (Nat.mul_div_cancel' (hA a.val a.property).2.1).symm
          _ = d * (b.val / d) := congrArg (d * ·) hh
          _ = _ := Nat.mul_div_cancel' (hA b.val b.property).2.1⟩
  have hsummable : Summable (fun m : Nat.factoredNumbers T => (m.val : ℝ)⁻¹) := hgeom.2.summable
  have hsum := hsummable.sum_le_tsum (A.attach.map e)
    (fun m _ => show 0 ≤ (m.val : ℝ)⁻¹ from by positivity)
  have hsum' : (∑ n ∈ A.attach, ((n.val / d : ℕ) : ℝ)⁻¹) ≤
      (d : ℝ) / d.totient * ((q : ℝ) / q.totient) := by
    rw [Finset.sum_map, hgeom'] at hsum
    exact hsum
  calc
    _ = (d : ℝ)⁻¹ * ∑ n ∈ A.attach, ((n.val / d : ℕ) : ℝ)⁻¹ := by
      rw [← Finset.sum_attach, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro n _
      rw [← mul_inv, ← Nat.cast_mul, Nat.mul_div_cancel' (hA n.val n.property).2.1]
    _ ≤ (d : ℝ)⁻¹ * ((d : ℝ) / d.totient * ((q : ℝ) / q.totient)) :=
      mul_le_mul_of_nonneg_left hsum' (by positivity)
    _ = _ := by
      have hdR : (d : ℝ) ≠ 0 := by exact_mod_cast hd
      simp only [div_eq_mul_inv, ← mul_assoc, inv_mul_cancel₀ hdR, one_mul]
      ring

private def coprimeRadical (q n : ℕ) : ℕ := ∏ p ∈ n.primeFactors \ q.primeFactors, p

private theorem coprimeRadical_properties {q n : ℕ} (hq : q ≠ 0) :
    Squarefree (coprimeRadical q n) ∧ (coprimeRadical q n).Coprime q ∧
      coprimeRadical q n ∣ n ∧ n.primeFactors ⊆ (coprimeRadical q n).primeFactors ∪ q.primeFactors := by
  let D := coprimeRadical q n
  have hdprod : D ∣ ∏ p ∈ n.primeFactors, p :=
    Finset.prod_dvd_prod_of_subset _ _ _ Finset.sdiff_subset
  have hd := Squarefree.squarefree_of_dvd hdprod (Nat.squarefree_prod_primeFactors n)
  have hpr : D.primeFactors = n.primeFactors \ q.primeFactors :=
    Nat.primeFactors_prod fun p hp => Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1
  refine ⟨hd, ?_, hdprod.trans (Nat.prod_primeFactors_dvd n), ?_⟩
  · apply (Nat.disjoint_primeFactors hd.ne_zero hq).mp
    rw [hpr]
    exact Finset.disjoint_left.mpr fun _ hp hq' => (Finset.mem_sdiff.mp hp).2 hq'
  · rw [hpr]
    intro p hp
    by_cases h : p ∈ q.primeFactors
    · exact Finset.mem_union_right _ h
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hp, h⟩)

/-- The coprime squarefree Selberg denominator majorizes the harmonic sum
after multiplying by the reciprocal totient density of the modulus. -/
theorem harmonic_le_coprime_squarefree_sum (q z : ℕ) (hq : q ≠ 0) :
    (harmonic z : ℝ) ≤ (q : ℝ) / q.totient *
      (∑ d ∈ (Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime q), (d.totient : ℝ)⁻¹) := by
  classical
  let A := Icc 1 z
  let B := A.filter (fun d => Squarefree d ∧ d.Coprime q)
  let r := coprimeRadical q
  have hr (n : ℕ) (hn : n ∈ A) : r n ∈ B := by
    have ⟨hn1, hnz⟩ := Finset.mem_Icc.mp hn
    have ⟨hs, hc, hd, _⟩ := coprimeRadical_properties (n := n) hq
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero hs.ne_zero, (Nat.le_of_dvd hn1 hd).trans hnz⟩, hs, hc⟩
  have hh : (harmonic z : ℝ) = ∑ n ∈ A, (n : ℝ)⁻¹ := by
    let e : ℕ ↪ ℕ := ⟨fun n => n + 1, fun a b h => Nat.add_right_cancel h⟩
    have he : (Finset.range z).map e = A := by
      ext n
      simp only [A, Finset.mem_map, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨m, hm, rfl⟩
        change 1 ≤ m + 1 ∧ m + 1 ≤ z
        omega
      · intro hn
        refine ⟨n - 1, by omega, ?_⟩
        change n - 1 + 1 = n
        omega
    rw [← he, Finset.sum_map, harmonic]
    push_cast
    apply Finset.sum_congr rfl
    intro n _
    change ((n : ℝ) + 1)⁻¹ = ((n + 1 : ℕ) : ℝ)⁻¹
    rw [Nat.cast_add, Nat.cast_one]
  calc
    _ = ∑ d ∈ B, ∑ n ∈ A.filter (fun n => r n = d), (n : ℝ)⁻¹ := by
      rw [hh]
      exact (Finset.sum_fiberwise_of_maps_to hr _).symm
    _ ≤ ∑ d ∈ B, (q : ℝ) / q.totient * (d.totient : ℝ)⁻¹ := by
      apply Finset.sum_le_sum
      intro d hd
      have ⟨_, hs, hc⟩ := Finset.mem_filter.mp hd
      apply inverse_profile_sum_le _ hs.ne_zero hq hc
      intro n hn
      have ⟨hnA, hnr⟩ := Finset.mem_filter.mp hn
      have hn0 := Nat.ne_of_gt (Finset.mem_Icc.mp hnA).1
      have ⟨_, _, hnd, hp⟩ := coprimeRadical_properties (n := n) hq
      exact ⟨hn0, hnr ▸ hnd, hnr ▸ hp⟩
    _ = _ := by
      rw [Finset.mul_sum]

/-- A decreasing weight on coprime harmonic terms is majorized by its values on
the corresponding squarefree radicals, with the inverse totient mass. -/
theorem weighted_harmonic_coprime_le (q z : ℕ) (b : ℕ → ℝ)
    (hb : Antitone b) (hbp : ∀ n, 0 ≤ b n) :
    (∑ n ∈ (Icc 1 z).filter (Nat.Coprime · q), b n / (n : ℝ)) ≤
      ∑ d ∈ (Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime q),
        b d / (d.totient : ℝ) := by
  classical
  let A := (Icc 1 z).filter (Nat.Coprime · q)
  let B := (Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime q)
  let r := coprimeRadical 1
  have hmaps (n : ℕ) (hn : n ∈ A) : r n ∈ B := by
    have ⟨hnI, hnC⟩ := Finset.mem_filter.mp hn
    have ⟨hn1, hnz⟩ := Finset.mem_Icc.mp hnI
    have ⟨hs, _, hd, _⟩ := coprimeRadical_properties (n := n) one_ne_zero
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_ne_zero hs.ne_zero, (Nat.le_of_dvd hn1 hd).trans hnz⟩,
        hs, hnC.coprime_dvd_left hd⟩
  change (∑ n ∈ A, b n / (n : ℝ)) ≤ ∑ d ∈ B, b d / (d.totient : ℝ)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_le_sum
  intro d hd
  have hds := (Finset.mem_filter.mp hd).2.1
  have hfiber (n : ℕ) (hn : n ∈ A.filter (fun n => r n = d)) :
      n ≠ 0 ∧ d ∣ n ∧ n.primeFactors ⊆ d.primeFactors ∪ (1 : ℕ).primeFactors := by
    have ⟨hnA, hnr⟩ := Finset.mem_filter.mp hn
    have hn0 := Nat.ne_of_gt (Finset.mem_Icc.mp (Finset.mem_filter.mp hnA).1).1
    have ⟨_, _, hnd, hp⟩ := coprimeRadical_properties (n := n) one_ne_zero
    exact ⟨hn0, hnr ▸ hnd, hnr ▸ hp⟩
  calc
    _ ≤ ∑ n ∈ A.filter (fun n => r n = d), b d / (n : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      have ⟨hn0, hdvd, _⟩ := hfiber n hn
      exact div_le_div_of_nonneg_right (hb (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd))
        (by positivity)
    _ = b d * ∑ n ∈ A.filter (fun n => r n = d), (n : ℝ)⁻¹ := by
      simp [Finset.mul_sum, div_eq_mul_inv]
    _ ≤ b d / (d.totient : ℝ) := by
      have h := inverse_profile_sum_le _ hds.ne_zero one_ne_zero (Nat.coprime_one_right d) hfiber
      rw [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left h (hbp d)

#print axioms weighted_harmonic_coprime_le

theorem log_le_coprime_squarefree_sum (q z : ℕ) (hq : q ≠ 0) :
    Real.log ((z : ℝ) + 1) ≤ (q : ℝ) / q.totient *
      (∑ d ∈ (Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime q), (d.totient : ℝ)⁻¹) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (log_add_one_le_harmonic z).trans (harmonic_le_coprime_squarefree_sum q z hq)

#print axioms harmonic_le_coprime_squarefree_sum
#print axioms log_le_coprime_squarefree_sum

private theorem selbergTerms_eq_inverse_totient (s : BoundingSieve)
    (hν : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → s.nu p = (p : ℝ)⁻¹)
    (d : ℕ) (hd : d ∣ s.prodPrimes) :
    s.selbergTerms d = (d.totient : ℝ)⁻¹ := by
  have hsq := s.squarefree_of_dvd_prodPrimes hd
  have hνd : s.nu d = (d : ℝ)⁻¹ := by
    calc
      _ = ∏ p ∈ d.primeFactors, s.nu p := (s.prod_primeFactors_nu hd).symm
      _ = ∏ p ∈ d.primeFactors, (p : ℝ)⁻¹ :=
        Finset.prod_congr rfl fun p hp =>
          hν p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hd)
      _ = _ := by
        rw [Finset.prod_inv_distrib, ← Nat.cast_prod, Nat.prod_primeFactors_of_squarefree hsq]
  calc
    _ = (d : ℝ)⁻¹ * ∏ p ∈ d.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
      rw [s.selbergTerms_apply, hνd]
      congr 1
      exact Finset.prod_congr rfl fun p hp => by
        rw [hν p (Nat.prime_of_mem_primeFactors hp) ((Nat.dvd_of_mem_primeFactors hp).trans hd)]
    _ = _ := by
      rw [prime_factor_reciprocal_product d hsq.ne_zero, div_eq_mul_inv, ← mul_assoc,
        inv_mul_cancel₀ (by exact_mod_cast hsq.ne_zero), one_mul]

/-- One-dimensional Selberg sieves containing the eligible small prime factors
have a logarithmic lower bound for the denominator. -/
theorem log_le_selberg_denominator (s : BoundingSieve) (q z : ℕ) (hq : q ≠ 0)
    (hν : ∀ p : ℕ, p.Prime → p ∣ s.prodPrimes → s.nu p = (p : ℝ)⁻¹)
    (hcover : ∀ p : ℕ, p.Prime → p ≤ z → p.Coprime q → p ∣ s.prodPrimes) :
    Real.log ((z : ℝ) + 1) ≤ (q : ℝ) / q.totient *
      (∑ d ∈ s.prodPrimes.divisors.filter (· ≤ z), s.selbergTerms d) := by
  classical
  let A := (Icc 1 z).filter (fun d => Squarefree d ∧ d.Coprime q)
  let B := s.prodPrimes.divisors.filter (· ≤ z)
  have hsub : A ⊆ B := by
    intro d hd
    have ⟨hI, hsq, hc⟩ := Finset.mem_filter.mp hd
    have hdz := (Finset.mem_Icc.mp hI).2
    have hdP : d ∣ s.prodPrimes := by
      rw [← Nat.prod_primeFactors_of_squarefree hsq]
      refine (Nat.prod_primeFactors_dvd_iff s.prodPrimes_ne_zero).mpr ?_
      intro p hp
      have ⟨hprime, hpd, _⟩ := Nat.mem_primeFactors.mp hp
      have hpz := (Nat.le_of_dvd (Nat.pos_of_ne_zero hsq.ne_zero) hpd).trans hdz
      exact Nat.mem_primeFactors.mpr
        ⟨hprime, hcover p hprime hpz (hc.coprime_dvd_left hpd), s.prodPrimes_ne_zero⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨hdP, s.prodPrimes_ne_zero⟩, hdz⟩
  refine (log_le_coprime_squarefree_sum q z hq).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    (∑ d ∈ A, (d.totient : ℝ)⁻¹) = ∑ d ∈ A, s.selbergTerms d := by
      apply Finset.sum_congr rfl
      intro d hd
      exact (selbergTerms_eq_inverse_totient s hν d
        (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (hsub hd)).1)).symm
    _ ≤ ∑ d ∈ B, s.selbergTerms d := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hsub
      intro d hd _
      exact (s.selbergTerms_pos (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1)).le

#print axioms log_le_selberg_denominator

end ModeFiveSelberg
end

section

open Finset

namespace ModeFiveSelberg

private noncomputable def squarefreeWeight : ArithmeticFunction ℝ :=
  ⟨fun d => if Squarefree d then (d.totient : ℝ)⁻¹ else 0, by simp⟩

private theorem squarefreeWeight_multiplicative : squarefreeWeight.IsMultiplicative := by
  constructor
  · change (if Squarefree 1 then (Nat.totient 1 : ℝ)⁻¹ else 0) = 1
    simp
  · intro m n hc
    change (if Squarefree (m * n) then ((m * n).totient : ℝ)⁻¹ else 0) =
      (if Squarefree m then (m.totient : ℝ)⁻¹ else 0) *
      (if Squarefree n then (n.totient : ℝ)⁻¹ else 0)
    by_cases hm : Squarefree m <;> by_cases hn : Squarefree n <;>
      simp [Nat.squarefree_mul hc, Nat.totient_mul hc, hm, hn, mul_comm]

private theorem sum_inverse_totient_squarefree_divisors (q : ℕ) (hq : q ≠ 0) :
    (∑ d ∈ q.divisors.filter Squarefree, (d.totient : ℝ)⁻¹) = (q : ℝ) / q.totient := by
  let R := ∏ p ∈ q.primeFactors, p
  have hR := Nat.squarefree_prod_primeFactors q
  have hRq : R ∣ q := Nat.prod_primeFactors_dvd q
  have hfac : R.primeFactors = q.primeFactors := Nat.primeFactors_prod_primeFactors q
  have hD : q.divisors.filter Squarefree = R.divisors := by
    ext d
    simp only [mem_filter, Nat.mem_divisors]
    constructor
    · rintro ⟨⟨hd, _⟩, hdS⟩
      refine ⟨?_, hR.ne_zero⟩
      rw [← Nat.prod_primeFactors_of_squarefree hdS]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Nat.primeFactors_mono hd hq)
    · rintro ⟨hd, _⟩
      exact ⟨⟨hd.trans hRq, hq⟩, Squarefree.squarefree_of_dvd hd hR⟩
  calc
    _ = ∑ d ∈ R.divisors, squarefreeWeight d := by
      rw [hD]
      apply sum_congr rfl
      intro d hd
      have hsq := Squarefree.squarefree_of_dvd (Nat.dvd_of_mem_divisors hd) hR
      change _ = (if Squarefree d then (d.totient : ℝ)⁻¹ else 0)
      rw [ite_eq_left hsq]
    _ = ∏ p ∈ R.primeFactors, (1 + squarefreeWeight p) :=
      (squarefreeWeight_multiplicative.prodPrimeFactors_one_add_of_squarefree hR).symm
    _ = ∏ p ∈ q.primeFactors, (1 - (p : ℝ)⁻¹)⁻¹ := by
      rw [hfac]
      apply prod_congr rfl
      intro p hp
      have hprime := Nat.prime_of_mem_primeFactors hp
      have hpR : (1 : ℝ) < p := by exact_mod_cast hprime.one_lt
      have hp0 : (p : ℝ) ≠ 0 := by linarith only [hpR]
      have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith only [hpR]
      change 1 + (if Squarefree p then (p.totient : ℝ)⁻¹ else 0) = _
      rw [ite_eq_left hprime.squarefree, Nat.totient_prime hprime,
        Nat.cast_sub hprime.one_lt.le, Nat.cast_one]
      have hdiff : 1 - (p : ℝ)⁻¹ ≠ 0 := by
        have h : (p : ℝ)⁻¹ < 1 := by
          rw [← one_div]
          exact (div_lt_iff₀ (by linarith only [hpR])).mpr (by simpa [one_mul] using hpR)
        exact (sub_pos.mpr h).ne'
      field_simp
      ring
    _ = _ := prime_factor_reciprocal_product q hq

/-- Deleting primes dividing the modulus from a squarefree denominator costs
at most its reciprocal totient density for any nonnegative decreasing weight. -/
theorem weighted_denominator_le_coprime (q z : ℕ) (hq : q ≠ 0)
    (b : ℕ → ℝ) (hnonneg : ∀ n, 0 ≤ b n) (hb : Antitone b) :
    (∑ n ∈ (Icc 1 z).filter Squarefree, b n / n.totient) ≤ (q : ℝ) / q.totient *
      (∑ n ∈ (Icc 1 z).filter (fun n => Squarefree n ∧ n.Coprime q), b n / n.totient) := by
  classical
  let A := (Icc 1 z).filter Squarefree
  let D := q.divisors.filter Squarefree
  let C := (Icc 1 z).filter (fun n => Squarefree n ∧ n.Coprime q)
  let e (n : ℕ) : ℕ × ℕ := (n.gcd q, n / n.gcd q)
  have hmul (n : ℕ) : (e n).1 * (e n).2 = n := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hmaps (n : ℕ) (hn : n ∈ A) : e n ∈ D ×ˢ C := by
    have ⟨hnI, hns⟩ := mem_filter.mp hn
    have ⟨hn1, hnz⟩ := mem_Icc.mp hnI
    have hd : (e n).1 ∣ n := Nat.gcd_dvd_left _ _
    have hm : (e n).2 ∣ n := Nat.div_dvd_of_dvd hd
    have hms := Squarefree.squarefree_of_dvd hm hns
    have hc : (e n).2.Coprime q := by
      apply (Nat.disjoint_primeFactors hms.ne_zero hq).mp
      change Disjoint (n / n.gcd q).primeFactors q.primeFactors
      rw [Nat.primeFactors_div_gcd hns hq]
      exact Finset.disjoint_left.mpr fun _ hp hq' => (mem_sdiff.mp hp).2 hq'
    exact mem_product.mpr ⟨mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right _ _, hq⟩, Squarefree.squarefree_of_dvd hd hns⟩,
      mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_ne_zero hms.ne_zero,
        (Nat.le_of_dvd hn1 hm).trans hnz⟩, hms, hc⟩⟩
  change (∑ n ∈ A, b n / n.totient) ≤ _
  calc
    _ ≤ ∑ dm ∈ D ×ˢ C, (dm.1.totient : ℝ)⁻¹ * (b dm.2 / dm.2.totient) := by
      apply Finset.sum_le_sum_of_injOn e
      · intro m _ n _ h
        exact (hmul m).symm.trans ((congrArg (fun a : ℕ × ℕ => a.1*a.2) h).trans (hmul n))
      · intro dm hdm
        obtain ⟨n, hn, rfl⟩ := mem_image.mp hdm
        exact hmaps n hn
      · intro n hn
        have hns := (mem_filter.mp hn).2
        have hsq : Squarefree ((e n).1 * (e n).2) := (hmul n).symm ▸ hns
        have hc := Nat.coprime_of_squarefree_mul hsq
        have hφ : n.totient = (e n).1.totient * (e n).2.totient := by
          rw [← Nat.totient_mul hc, hmul n]
        have hm : (e n).2 ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hns.ne_zero)
          (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n q))
        calc
          _ ≤ b (e n).2 / n.totient := div_le_div_of_nonneg_right (hb hm) (by positivity)
          _ = _ := by rw [hφ, Nat.cast_mul, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
      · intro dm _ _
        exact mul_nonneg (by positivity) (div_nonneg (hnonneg dm.2) (by positivity))
    _ = (∑ d ∈ D, (d.totient : ℝ)⁻¹) * (∑ n ∈ C, b n / n.totient) := by
      rw [Finset.sum_product, Finset.sum_mul]
      simp_rw [Finset.mul_sum]
    _ = _ := by rw [sum_inverse_totient_squarefree_divisors q hq]

/-- The denominator comparison for the Montgomery–Vaughan local weights. -/
theorem weighted_mv_denominator_le_coprime (q z : ℕ) (hq : q ≠ 0)
    (v : ℝ) (hv : 0 ≤ v) :
    (∑ n ∈ (Icc 1 z).filter Squarefree, (1 + v*n)⁻¹ / (n.totient : ℝ)) ≤
      (q : ℝ) / q.totient *
        (∑ n ∈ (Icc 1 z).filter (fun n => Squarefree n ∧ n.Coprime q),
          (1 + v*n)⁻¹ / (n.totient : ℝ)) := by
  apply weighted_denominator_le_coprime q z hq _
  · intro n
    positivity
  · intro m n hmn
    change (1 + v * (n : ℝ))⁻¹ ≤ (1 + v * (m : ℝ))⁻¹
    rw [← one_div, ← one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (by exact_mod_cast hmn) hv))

#print axioms weighted_denominator_le_coprime
#print axioms weighted_mv_denominator_le_coprime

end ModeFiveSelberg
end

section

open Finset

namespace ModeFiveSelberg

theorem coprime_six_iff (n : ℕ) : n.Coprime 6 ↔ n % 6 = 1 ∨ n % 6 = 5 := by
  rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm n 6, Nat.gcd_rec]
  have h : n % 6 < 6 := Nat.mod_lt n (by decide)
  generalize n % 6 = r at *
  interval_cases r <;> decide

private def sixColumn (d : ℕ) : ℕ ↪ ℕ :=
  ⟨fun k => 6 * k + d, fun m n h => by dsimp at h; omega⟩

private theorem six_column_filter (N d : ℕ) (hd : 1 ≤ d) (hd' : d < 6) :
    (Icc 1 N).filter (fun n => n % 6 = d) =
      (range ((N + 6 - d) / 6)).map (sixColumn d) := by
  ext n
  simp only [mem_filter, mem_Icc, mem_map, mem_range, sixColumn]
  change (1 ≤ n ∧ n ≤ N) ∧ n % 6 = d ↔ ∃ k, k < (N + 6 - d) / 6 ∧ 6 * k + d = n
  constructor
  · rintro ⟨⟨hn, hnN⟩, hm⟩
    exact ⟨n / 6, by omega, by omega⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨⟨by omega, by omega⟩, by omega⟩

theorem sum_coprime_six_columns (N : ℕ) (g : ℕ → ℝ) :
    (∑ n ∈ (Icc 1 N).filter (Nat.Coprime · 6), g n) =
      (∑ k ∈ range ((N + 6 - 1) / 6), g (6 * k + 1)) +
      ∑ k ∈ range ((N + 6 - 5) / 6), g (6 * k + 5) := by
  let A := (Icc 1 N).filter (fun n => n % 6 = 1)
  let B := (Icc 1 N).filter (fun n => n % 6 = 5)
  have hD : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro n hn hnb
    have h₁ : n % 6 = 1 := (mem_filter.mp hn).2
    have h₅ : n % 6 = 5 := (mem_filter.mp hnb).2
    omega
  have hU : (Icc 1 N).filter (Nat.Coprime · 6) = A ∪ B := by
    ext n
    simp [A, B, coprime_six_iff, and_or_left]
  rw [hU, Finset.sum_union hD]
  dsimp [A, B]
  rw [six_column_filter N 1 (by decide) (by decide),
    six_column_filter N 5 (by decide) (by decide), Finset.sum_map, Finset.sum_map]
  rfl

private theorem sub_div_le_log_sub {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    (v - u) / v ≤ Real.log v - Real.log u := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hv)
  rw [Real.log_div hu.ne' hv.ne'] at h
  rw [sub_div, div_self hv.ne']
  linarith

private theorem shifted_column_telescopes (y a : ℝ) (hy : 0 < y + a) (K : ℕ) :
    (∑ k ∈ range K, 1 / (y + 6 * ((k : ℝ) + 1) + a)) ≤
      (Real.log (y + 6 * (K : ℝ) + a) - Real.log (y + a)) / 6 := by
  induction K with
  | zero => simp
  | succ K ih =>
    have hu : 0 < y + 6 * (K : ℝ) + a := by
      have hk : (0 : ℝ) ≤ (K : ℝ) := by positivity
      linarith
    have hv : 0 < y + 6 * ((K : ℝ) + 1) + a := by linarith
    have hh := sub_div_le_log_sub hu hv
    rw [show (y + 6 * ((K : ℝ) + 1) + a) - (y + 6 * (K : ℝ) + a) = 6 by ring,
      show (6 : ℝ) / (y + 6 * ((K : ℝ) + 1) + a) =
        6 * (1 / (y + 6 * ((K : ℝ) + 1) + a)) by ring] at hh
    simp only [Finset.sum_range_succ, Nat.cast_succ]
    linarith

private theorem shifted_column_le (y : ℝ) (hy : 0 < y) (d : ℕ) (hd : 1 ≤ d) (hd' : d < 6) :
    (∑ k ∈ range ((Nat.floor y + 6 - d) / 6), 1 / (y + (6 * k + d : ℕ))) ≤
      Real.log 2 / 6 + (1 - (d : ℝ) / 6) / y := by
  let C := (Nat.floor y + 6 - d) / 6
  have hyD : 0 < y + d := by positivity
  have hdR : (d : ℝ) < 6 := by exact_mod_cast hd'
  have hcoef : 0 ≤ 1 - (d : ℝ) / 6 := by linarith
  change (∑ k ∈ range C, 1 / (y + (6 * k + d : ℕ))) ≤ _
  rcases Nat.eq_zero_or_pos C with hC | hC
  · rw [hC, range_zero, sum_empty]
    exact add_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
      (div_nonneg hcoef hy.le)
  · obtain ⟨K, hK⟩ := Nat.exists_eq_succ_of_ne_zero hC.ne'
    have htop : 6 * K + d ≤ Nat.floor y := by
      dsimp [C] at hK
      omega
    have htopR : 6 * (K : ℝ) + d ≤ y := by
      exact (by exact_mod_cast htop : 6 * (K : ℝ) + d ≤ (Nat.floor y : ℝ)).trans
        (Nat.floor_le hy.le)
    have htopPos : 0 < y + 6 * (K : ℝ) + d := by positivity
    have hlog₁ := Real.strictMonoOn_log.monotoneOn
      (show y + 6 * (K : ℝ) + d ∈ Set.Ioi 0 from htopPos)
      (show 2 * y ∈ Set.Ioi 0 by change 0 < 2 * y; positivity) (show y + 6 * (K : ℝ) + d ≤ 2 * y by linarith)
    have hlog₂ := sub_div_le_log_sub hy hyD
    rw [show (y + (d : ℝ)) - y = d by ring] at hlog₂
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hy.ne'] at hlog₁
    have htail := shifted_column_telescopes y d hyD K
    rw [hK, Finset.sum_range_succ']
    push_cast
    simp only [zero_add, ← add_assoc]
    have hpad : (1 - (d : ℝ) / 6) / (y + d) ≤ (1 - (d : ℝ) / 6) / y :=
      div_le_div_of_nonneg_left hcoef hy (le_add_of_nonneg_right (by positivity))
    have hsplit : (1 - (d : ℝ) / 6) / (y + d) =
        1 / (y + d) - ((d : ℝ) / (y + d)) / 6 := by ring
    rw [hsplit] at hpad
    linarith

/-- Removing the first reciprocal term in each reduced residue class modulo six
gives a telescoping logarithmic upper bound with total error at most 1/y. -/
theorem shifted_harmonic_six_le {y : ℝ} (hy : 0 < y) :
    (∑ n ∈ (Icc 1 (Nat.floor y)).filter (Nat.Coprime · 6), 1 / (y + n)) ≤
      Real.log 2 / 3 + 1 / y := by
  rw [sum_coprime_six_columns]
  have ha := shifted_column_le y hy 1 (by decide) (by decide)
  have hb := shifted_column_le y hy 5 (by decide) (by decide)
  norm_num only [Nat.cast_ofNat, Nat.cast_one] at ha hb
  have hs : (1 - (1 : ℝ) / 6) / y + (1 - (5 : ℝ) / 6) / y = 1 / y := by ring
  linarith

#print axioms sum_coprime_six_columns
#print axioms shifted_harmonic_six_le

end ModeFiveSelberg
end

section

open Finset

namespace ModeFiveSelberg

private theorem log_ratio_le_pair (t : ℝ) (ht : 0 ≤ t) (ht₁ : t ≤ 1 / 3) :
    Real.log (1 + t) - Real.log (1 - t) ≤ (2 * t) / (1 - 4 * t ^ 2 / 9) := by
  let f (x : ℝ) := (2 * x) / (1 - 4 * x ^ 2 / 9) -
    (Real.log (1 + x) - Real.log (1 - x))
  let f' (x : ℝ) := (2 * (1 + 4 * x ^ 2 / 9)) / (1 - 4 * x ^ 2 / 9) ^ 2 -
    (2 / (1 - x ^ 2))
  have hderiv (x : ℝ) (hx : x ∈ Set.Icc 0 (1 / 3)) : HasDerivAt f (f' x) x := by
    have hx₀ : 0 ≤ x := hx.1
    have hx₁ : x ≤ 1 / 3 := hx.2
    have hxp : 0 < 1 + x := by linarith
    have hxm : 0 < 1 - x := by linarith
    have hxs : x ^ 2 ≤ 1 / 9 := by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
    have hd : 0 < 1 - 4 * x ^ 2 / 9 := by linarith
    have hs : 0 < 1 - x ^ 2 := by linarith
    have hn := (hasDerivAt_const x (2 : ℝ)).mul (hasDerivAt_id x)
    have hden := (hasDerivAt_const x (1 : ℝ)).sub
      (((hasDerivAt_const x (4 : ℝ)).mul ((hasDerivAt_id x).pow 2)).div_const 9)
    have hp := (Real.hasDerivAt_log hxp.ne').comp x
      ((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x))
    have hm := (Real.hasDerivAt_log hxm.ne').comp x
      ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x))
    have hd₀ : (fun y : ℝ => 1 - 4 * y ^ 2 / 9) x ≠ 0 := hd.ne'
    have h := (hn.div hden hd₀).sub (hp.sub hm)
    change HasDerivAt f _ x at h
    convert h using 1
    dsimp [f']
    field_simp [hd.ne', hs.ne', hxp.ne', hxm.ne']
    ring
  have hmono : MonotoneOn f (Set.Icc 0 (1 / 3)) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) (f' := f')
    · intro x hx
      exact (hderiv x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hderiv x (interior_subset hx)).hasDerivWithinAt
    · intro x hx
      have hx' := interior_subset hx
      have hx₀ : 0 ≤ x := hx'.1
      have hx₁ : x ≤ 1 / 3 := hx'.2
      have hxs : x ^ 2 ≤ 1 / 9 := by nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
      have hd : 0 < 1 - 4 * x ^ 2 / 9 := by linarith
      have hs : 0 < 1 - x ^ 2 := by linarith
      dsimp [f']
      apply sub_nonneg.mpr
      apply (div_le_div_iff₀ hs (sq_pos_of_pos hd)).2
      nlinarith only [mul_nonneg (sq_nonneg x)
        (show 0 ≤ 1 / 3 - (52 / 81) * x ^ 2 by linarith)]
  have h := hmono (show (0 : ℝ) ∈ Set.Icc 0 (1 / 3) by norm_num) ⟨ht, ht₁⟩ ht
  have hf : f 0 = 0 := by norm_num [f]
  rw [hf] at h
  exact sub_nonneg.mp h

private theorem log_block_le_pair (x : ℝ) (hx : 6 ≤ x) :
    (Real.log (x + 6) - Real.log x) / 3 ≤ 1 / (x + 1) + 1 / (x + 5) := by
  have hx₀ : 0 < x := by linarith
  have h₁ : 0 < x + 3 := by linarith
  let t := 3 / (x + 3)
  have ht₀ : 0 ≤ t := by positivity
  have ht₁ : t ≤ 1 / 3 := by
    change 3 / (x + 3) ≤ 1 / 3
    apply (div_le_iff₀ h₁).2
    linarith
  have hplus : 1 + t = (x + 6) / (x + 3) := by
    dsimp [t]
    field_simp
    ring
  have hminus : 1 - t = x / (x + 3) := by
    dsimp [t]
    field_simp
    ring
  have h := log_ratio_le_pair t ht₀ ht₁
  rw [hplus, hminus, Real.log_div (by positivity) h₁.ne', Real.log_div hx₀.ne' h₁.ne'] at h
  have heq : (2 * t) / (1 - 4 * t ^ 2 / 9) =
      3 * (1 / (x + 1) + 1 / (x + 5)) := by
    dsimp [t]
    have hd : 1 - 4 * (3 / (x + 3)) ^ 2 / 9 =
        ((x + 1) * (x + 5)) / (x + 3) ^ 2 := by
      field_simp [h₁.ne']
      ring
    rw [hd]
    field_simp [h₁.ne', show (x + 1) ≠ 0 by positivity, show (x + 5) ≠ 0 by positivity]
    ring
  rw [heq] at h
  linarith

private noncomputable def harmonicPairs (K : ℕ) : ℝ :=
  ∑ k ∈ range K, (1 / (6 * (k : ℝ) + 1) + 1 / (6 * (k : ℝ) + 5))

private theorem harmonicPairs_log_lower (K : ℕ) (hK : 1 ≤ K) :
    (301 / 500 : ℝ) + Real.log (6 * (K : ℝ)) / 3 ≤ harmonicPairs K := by
  induction K, hK using Nat.le_induction with
  | base =>
    simp only [harmonicPairs, Finset.sum_range_one, Nat.cast_zero, Nat.cast_one, mul_zero,
      zero_add, mul_one]
    rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  | succ K hK ih =>
    have h := log_block_le_pair (6 * (K : ℝ)) (by
      have hc : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      linarith)
    simp only [harmonicPairs, Finset.sum_range_succ, Nat.cast_succ] at *
    rw [show 6 * ((K : ℝ) + 1) = 6 * (K : ℝ) + 6 by ring]
    linarith

#print axioms harmonicPairs_log_lower

private theorem harmonic_column_expansion (N d : ℕ) (hd : 1 ≤ d) (hd' : d < 6) :
    (∑ k ∈ range ((N + 6 - d) / 6), 1 / ((6 * k + d : ℕ) : ℝ)) =
      (∑ k ∈ range (N / 6), 1 / (6 * (k : ℝ) + d)) +
        if 6 * (N / 6) + d ≤ N then 1 / (6 * ((N / 6 : ℕ) : ℝ) + d) else 0 := by
  by_cases h : 6 * (N / 6) + d ≤ N
  · rw [ite_eq_left h, show (N + 6 - d) / 6 = N / 6 + 1 by omega, Finset.sum_range_succ]
    push_cast
    rfl
  · rw [ite_eq_right h, show (N + 6 - d) / 6 = N / 6 by omega, add_zero]
    push_cast
    rfl

/-- An explicit lower bound on the harmonic sum in the two reduced classes modulo six. -/
theorem harmonic_six_lower (y : ℝ) (hy : 60 ≤ y) :
    (301 / 500 : ℝ) + Real.log y / 3 - 1 / y ≤
      ∑ n ∈ (Icc 1 (Nat.floor y)).filter (Nat.Coprime · 6), 1 / (n : ℝ) := by
  let N := Nat.floor y
  let K := N / 6
  let X := 6 * (K : ℝ)
  have hy0 : 0 < y := by linarith
  have hNX : 6 * K ≤ N := by dsimp [K]; omega
  have hNX' : X ≤ (N : ℝ) := by
    change 6 * (K : ℝ) ≤ (N : ℝ)
    exact_mod_cast hNX
  have hXy : X ≤ y := hNX'.trans (Nat.floor_le hy0.le)
  have hyX : y < X + 6 := by
    have hN : N + 1 ≤ 6 * K + 6 := by dsimp [K]; omega
    have hN' : ((N + 1 : ℕ) : ℝ) ≤ X + 6 := by
      change ((N + 1 : ℕ) : ℝ) ≤ 6 * (K : ℝ) + 6
      exact_mod_cast hN
    rw [Nat.cast_add, Nat.cast_one] at hN'
    exact (Nat.lt_floor_add_one y).trans_le hN'
  have hX30 : 30 ≤ X := by linarith
  have hX0 : 0 < X := by linarith
  have hX6 : 0 < X + 6 := by positivity
  have hK : 1 ≤ K := by
    by_contra! hK
    have h0 : K = 0 := by omega
    norm_num [X, h0] at hX30
  have hpair := harmonicPairs_log_lower K hK
  change (301 / 500 : ℝ) + Real.log X / 3 ≤ harmonicPairs K at hpair
  have hterms : (∑ n ∈ (Icc 1 N).filter (Nat.Coprime · 6), 1 / (n : ℝ)) =
      harmonicPairs K + (if X + 1 ≤ y then 1 / (X + 1) else 0) +
      (if X + 5 ≤ y then 1 / (X + 5) else 0) := by
    rw [sum_coprime_six_columns, harmonic_column_expansion N 1 (by decide) (by decide),
      harmonic_column_expansion N 5 (by decide) (by decide)]
    have hfloor (d : ℕ) : 6 * K + d ≤ N ↔ X + d ≤ y := by
      rw [Nat.le_floor_iff hy0.le, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    dsimp only [harmonicPairs]
    rw [Finset.sum_add_distrib]
    change ((∑ k ∈ range K, _) + (if 6 * K + 1 ≤ N then _ else _)) +
        ((∑ k ∈ range K, _) + (if 6 * K + 5 ≤ N then _ else _)) = _
    simp only [hfloor, Nat.cast_one, Nat.cast_ofNat]
    ring
  rw [hterms]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hy0 hX0)
  rw [Real.log_div hy0.ne' hX0.ne',
    show y / X - 1 = (y - X) / X by rw [sub_div, div_self hX0.ne']] at hlog
  have hcost (c : ℝ) (hc : y - X ≤ c) :
      (Real.log y - Real.log X) / 3 ≤ c / (3 * X) := by
    have h := div_le_div_of_nonneg_right hc hX0.le
    rw [div_mul_eq_div_div_swap]
    linarith
  have hsmall (c e : ℝ) (h : c * (X + 6) ≤ e * (3 * X)) :
      c / (3 * X) ≤ e / (X + 6) := (div_le_div_iff₀ (by positivity) hX6).2 h
  have hx1 : 1 / (X + 6) ≤ 1 / (X + 1) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have hx5 : 1 / (X + 6) ≤ 1 / (X + 5) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
  have h1y : 1 / (X + 6) ≤ 1 / y :=
    div_le_div_of_nonneg_left zero_le_one hy0 hyX.le
  by_cases h5 : X + 5 ≤ y
  · have h1 : X + 1 ≤ y := by linarith
    rw [ite_eq_left h1, ite_eq_left h5]
    have h := (hcost 6 (by linarith)).trans (hsmall 6 3 (by linarith))
    rw [show (3 : ℝ) / (X + 6) = 3 * (1 / (X + 6)) by ring] at h
    linarith
  · rw [ite_eq_right h5]
    by_cases h1 : X + 1 ≤ y
    · rw [ite_eq_left h1]
      have h := (hcost 5 (by linarith)).trans (hsmall 5 2 (by linarith))
      rw [show (2 : ℝ) / (X + 6) = 2 * (1 / (X + 6)) by ring] at h
      linarith
    · rw [ite_eq_right h1]
      have h := (hcost 1 (by linarith)).trans (hsmall 1 1 (by linarith))
      linarith

#print axioms harmonic_six_lower


end ModeFiveSelberg
end

section

open Finset

namespace ModeFiveSelberg

noncomputable def mvWeight (y : ℝ) (n : ℕ) : ℝ := (1 + (n : ℝ) / y)⁻¹

noncomputable def mvDenominator (z : ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 (Nat.floor z)).filter Squarefree, mvWeight z n / (n.totient : ℝ)

noncomputable def mvCoprimeSixHarmonic (y : ℝ) : ℝ :=
  ∑ n ∈ (Icc 1 (Nat.floor y)).filter (Nat.Coprime · 6), mvWeight y n / (n : ℝ)

private theorem mvWeight_nonneg {y : ℝ} (hy : 0 < y) (n : ℕ) : 0 ≤ mvWeight y n := by
  dsimp [mvWeight]
  positivity

private theorem mvWeight_antitone {y : ℝ} (hy : 0 < y) : Antitone (mvWeight y) := by
  intro m n hmn
  dsimp [mvWeight]
  simp only [← one_div]
  exact div_le_div_of_nonneg_left zero_le_one (by positivity)
    (add_le_add le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast hmn) hy.le))

private theorem mvWeight_eq_mul {z : ℝ} (hz : 0 < z) {d : ℕ} (hd : 0 < d) (n : ℕ) :
    mvWeight (z / d) n = mvWeight z (d * n) := by
  dsimp [mvWeight]
  push_cast
  congr 2
  field_simp

private def sixDivisors : Finset ℕ := {1, 2, 3, 6}

private theorem mem_sixDivisors_spec {d : ℕ} (hd : d ∈ sixDivisors) :
    d ∣ 6 ∧ Squarefree d := by
  simp [sixDivisors] at hd
  rcases hd with rfl | rfl | rfl | rfl
  · exact ⟨by decide, squarefree_one⟩
  · exact ⟨by decide, Nat.prime_two.squarefree⟩
  · exact ⟨by decide, Nat.prime_three.squarefree⟩
  · refine ⟨by decide, ?_⟩
    change Squarefree (2 * 3 : ℕ)
    exact (Nat.squarefree_mul (by decide : Nat.Coprime 2 3)).2
      ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

private theorem mv_denominator_ge_sqfree_split (z : ℝ) (hz : 0 < z) :
    (∑ d ∈ sixDivisors, (d.totient : ℝ)⁻¹ *
      ∑ n ∈ (Icc 1 (Nat.floor (z / d))).filter (fun n => Squarefree n ∧ n.Coprime 6),
        mvWeight (z / d) n / (n.totient : ℝ)) ≤ mvDenominator z := by
  classical
  let C (d : ℕ) := (Icc 1 (Nat.floor (z / d))).filter (fun n => Squarefree n ∧ n.Coprime 6)
  let A := sixDivisors.sigma C
  let B := (Icc 1 (Nat.floor z)).filter Squarefree
  let e (a : Σ _ : ℕ, ℕ) : ℕ := a.1 * a.2
  have hpair (a : Σ _ : ℕ, ℕ) (ha : a ∈ A) :
      (a.1 ∣ 6 ∧ Squarefree a.1) ∧
        (1 ≤ a.2 ∧ a.2 ≤ Nat.floor (z / a.1)) ∧ Squarefree a.2 ∧ a.2.Coprime 6 := by
    have ⟨hd, hn⟩ := Finset.mem_sigma.mp ha
    have ⟨hnI, hs, hc⟩ := Finset.mem_filter.mp hn
    exact ⟨mem_sixDivisors_spec hd, Finset.mem_Icc.mp hnI, hs, hc⟩
  have hdg (a : Σ _ : ℕ, ℕ) (ha : a ∈ A) : (e a).gcd 6 = a.1 := by
    have ⟨⟨hdvd, _⟩, _, _, hc⟩ := hpair a ha
    have hc' := hc.coprime_dvd_right (Nat.div_dvd_of_dvd hdvd)
    calc
      (e a).gcd 6 = (a.1 * a.2).gcd (a.1 * (6 / a.1)) :=
        congrArg ((e a).gcd) (Nat.mul_div_cancel' hdvd).symm
      _ = a.1 * (a.2.gcd (6 / a.1)) := Nat.gcd_mul_left _ _ _
      _ = _ := by rw [show a.2.gcd (6 / a.1) = 1 from hc', mul_one]
  have hemem (a : Σ _ : ℕ, ℕ) (ha : a ∈ A) : e a ∈ B := by
    have ⟨⟨hdvd, hds⟩, ⟨hn1, hnz⟩, hns, hc⟩ := hpair a ha
    have hd0 : 0 < a.1 := Nat.pos_of_ne_zero hds.ne_zero
    have hdR : 0 < (a.1 : ℝ) := by exact_mod_cast hd0
    have hc' : a.1.Coprime a.2 := (hc.coprime_dvd_right hdvd).symm
    have hnz' := (Nat.le_floor_iff (div_pos hz hdR).le).mp hnz
    have hmR : (a.1 : ℝ) * (a.2 : ℝ) ≤ z := by
      rw [mul_comm]
      exact (le_div_iff₀ hdR).mp hnz'
    have hm := (Nat.le_floor_iff hz.le).mpr (by exact_mod_cast hmR : (↑(a.1 * a.2) : ℝ) ≤ z)
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.mul_pos hd0 (Nat.pos_of_ne_zero hns.ne_zero), hm⟩,
        (Nat.squarefree_mul hc').2 ⟨hds, hns⟩⟩
  change (∑ d ∈ sixDivisors, (d.totient : ℝ)⁻¹ *
    ∑ n ∈ C d, mvWeight (z / d) n / (n.totient : ℝ)) ≤
      ∑ n ∈ B, mvWeight z n / (n.totient : ℝ)
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_sigma' sixDivisors C (fun d n =>
    (d.totient : ℝ)⁻¹ * (mvWeight (z / d) n / (n.totient : ℝ)))]
  apply Finset.sum_le_sum_of_injOn e
  · intro a ha b hb h
    have hd : a.1 = b.1 := (hdg a ha).symm.trans ((congrArg (Nat.gcd · 6) h).trans (hdg b hb))
    have hda : a.1 ≠ 0 := (hpair a ha).1.2.ne_zero
    obtain ⟨d, n⟩ := a
    obtain ⟨d', n'⟩ := b
    dsimp at hd
    subst d'
    have hn : n = n' := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hda) h
    exact congrArg (Sigma.mk d) hn
  · intro m hm
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hm
    exact hemem a ha
  · intro a ha
    have ⟨⟨hdvd, hds⟩, _, _, hc⟩ := hpair a ha
    have hc' : a.1.Coprime a.2 := (hc.coprime_dvd_right hdvd).symm
    dsimp [e]
    rw [mvWeight_eq_mul hz (Nat.pos_of_ne_zero hds.ne_zero),
      Nat.totient_mul hc', Nat.cast_mul]
    simp only [div_eq_mul_inv, mul_inv]
    ring_nf
    exact le_rfl
  · intro m _ _
    exact div_nonneg (mvWeight_nonneg hz _) (by positivity)

/-- Four coprime harmonic sums give an explicit lower comparison for the unrestricted
weighted sieve denominator. -/
theorem mv_denominator_ge_harmonic_six (z : ℝ) (hz : 0 < z) :
    mvCoprimeSixHarmonic z + mvCoprimeSixHarmonic (z / 2) +
        (1 / 2 : ℝ) * mvCoprimeSixHarmonic (z / 3) +
        (1 / 2 : ℝ) * mvCoprimeSixHarmonic (z / 6) ≤ mvDenominator z := by
  have hmain := mv_denominator_ge_sqfree_split z hz
  have hcomp (d : ℕ) (hd : d ∈ sixDivisors) :
      mvCoprimeSixHarmonic (z / d) ≤
        ∑ n ∈ (Icc 1 (Nat.floor (z / d))).filter (fun n => Squarefree n ∧ n.Coprime 6),
          mvWeight (z / d) n / (n.totient : ℝ) := by
    have hd0 : 0 < d := Nat.pos_of_ne_zero (mem_sixDivisors_spec hd).2.ne_zero
    have hdR : 0 < (d : ℝ) := by exact_mod_cast hd0
    have hy : 0 < z / (d : ℝ) := div_pos hz hdR
    exact weighted_harmonic_coprime_le 6 (Nat.floor (z / d)) _
      (mvWeight_antitone hy) (mvWeight_nonneg hy)
  have hsum : (∑ d ∈ sixDivisors, (d.totient : ℝ)⁻¹ * mvCoprimeSixHarmonic (z / d)) ≤
    ∑ d ∈ sixDivisors, (d.totient : ℝ)⁻¹ *
      ∑ n ∈ (Icc 1 (Nat.floor (z / d))).filter (fun n => Squarefree n ∧ n.Coprime 6),
        mvWeight (z / d) n / (n.totient : ℝ) := by
    exact sum_le_sum (fun d hd => mul_le_mul_of_nonneg_left (hcomp d hd) (by positivity))
  have h := hsum.trans hmain
  have htot2 : (2 : ℕ).totient = 1 := by decide
  have htot3 : (3 : ℕ).totient = 2 := by decide
  have htot6 : (6 : ℕ).totient = 2 := by decide
  have h61 : (1 : ℕ) ∉ ({2, 3, 6} : Finset ℕ) := by decide
  have h62 : (2 : ℕ) ∉ ({3, 6} : Finset ℕ) := by decide
  have h63 : (3 : ℕ) ∉ ({6} : Finset ℕ) := by decide
  simp only [sixDivisors, sum_insert h61, sum_insert h62, sum_insert h63, sum_singleton,
    Nat.totient_one, htot2, htot3, htot6, Nat.cast_one, Nat.cast_ofNat, inv_one, one_mul,
    div_one] at h
  rw [← one_div (2 : ℝ)] at h
  linarith

#print axioms mv_denominator_ge_harmonic_six

end ModeFiveSelberg
end

section

open Finset

namespace SharpBounds

/-- The final numerical estimate for the large-ratio sieve, from a lower bound on its denominator. -/
theorem mv_large_ratio_margin (N J : ℝ) (hN : 200000 ≤ N)
    (hJ : Real.log (Real.sqrt ((2 / 3 : ℝ) * N)) + 177 / 500 ≤ J) :
    let z := Real.sqrt ((2 / 3 : ℝ) * N)
    (((Icc 1 (Nat.floor z)).filter Nat.Prime).card : ℝ) + N / J <
      2 * (N - 1) / Real.log N := by
  dsimp only
  let z := Real.sqrt ((2 / 3 : ℝ) * N)
  let R := Real.sqrt N
  let u := Real.sqrt R
  let L := Real.log N
  have hN0 : 0 < N := by linarith
  have hz : 165 ≤ z := Real.le_sqrt_of_sq_le (by linarith)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hR : 100 ≤ R := Real.le_sqrt_of_sq_le (by linarith)
  have hR0 : 0 ≤ R := Real.sqrt_nonneg _
  have hu : 10 ≤ u := Real.le_sqrt_of_sq_le (by linarith)
  have hu0 : 0 < u := by linarith
  have hzR : z ≤ R := Real.sqrt_le_sqrt (by linarith)
  have hlog16 : Real.log (16 : ℝ) = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hL : (3 / 2 : ℝ) ≤ L := by
    have h := Real.strictMonoOn_log.monotoneOn
      (show (16 : ℝ) ∈ Set.Ioi 0 by norm_num)
      (show N ∈ Set.Ioi 0 from hN0) (show 16 ≤ N by linarith)
    change Real.log 16 ≤ L at h
    rw [hlog16] at h
    linarith [Real.log_two_gt_d9]
  have hLpos : 0 < L := by linarith
  have hlogCoeff : -(51 / 125 : ℝ) < Real.log (2 / 3 : ℝ) := by
    rw [Real.log_div (by norm_num) (by norm_num)]
    linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hlogz : Real.log z = (Real.log (2 / 3 : ℝ) + L) / 2 := by
    dsimp [z, L]
    rw [Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hN0.ne']
  have hJ' : L / 2 + 3 / 20 ≤ J := by linarith
  have hJpos : 0 < L / 2 + 3 / 20 := by positivity
  have hlog10 : Real.log (10 : ℝ) < 5 / 2 := by
    rw [show (10 : ℝ) = 2 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    linarith [Real.log_two_lt_d9, Real.log_five_lt_d9]
  have hlogu : Real.log u = L / 4 := by
    dsimp [u, R, L]
    rw [Real.log_sqrt hR0, Real.log_sqrt hN0.le]
    ring
  have hLu : L < u := by
    have h := Real.log_le_sub_one_of_pos (show 0 < u / 10 by positivity)
    rw [Real.log_div hu0.ne' (by norm_num), hlogu] at h
    linarith
  have hLsq : L ^ 2 < R := by
    rw [← Real.sq_sqrt hR0]
    nlinarith only [hLu, hLpos, hu0, mul_pos (sub_pos.mpr hLu) (add_pos hu0 hLpos)]
  have hRsq : R ^ 2 = N := Real.sq_sqrt hN0.le
  have hgap : R / 2 < N / (2 * L ^ 2) := by
    apply (lt_div_iff₀ (by positivity)).2
    have h := mul_lt_mul_of_pos_left hLsq (show 0 < R by linarith)
    nlinarith only [h, hRsq]
  have hfrac : N / (2 * L ^ 2) ≤ 2 * N / L - N / (L / 2 + 3 / 20) := by
    have hid : 2 * N / L - N / (L / 2 + 3 / 20) =
        (3 / 5) * N / (L * (L + 3 / 10)) := by
      field_simp [hLpos.ne', hJpos.ne', show (L + 3 / 10) ≠ 0 by positivity]
      ring
    rw [hid]
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    nlinarith only [mul_nonneg (mul_nonneg hN0.le hLpos.le)
      (show 0 ≤ L / 5 - 3 / 10 by linarith)]
  have hsmall : 2 / L < R / 6 := by
    apply (div_lt_iff₀ hLpos).2
    nlinarith only [mul_nonneg (show 0 ≤ R - 100 by linarith) (show 0 ≤ L - 3 / 2 by linarith), hR, hL]
  have hpi : (((Icc 1 (Nat.floor z)).filter Nat.Prime).card : ℝ) ≤ R / 3 := by
    have h := wheel_thirty_weighted_count z 1 0 hz0 (by norm_num)
    simp [Nat.mod_one] at h
    linarith
  have hdiv : N / J ≤ N / (L / 2 + 3 / 20) :=
    div_le_div_of_nonneg_left hN0.le hJpos hJ'
  have hright : 2 * (N - 1) / L = 2 * N / L - 2 / L := by
    rw [mul_sub, sub_div, mul_one]
  change _ + N / J < 2 * (N - 1) / L
  rw [hright]
  linarith

#print axioms mv_large_ratio_margin

end SharpBounds
end

section

open Finset

namespace ModeFiveSelberg

private theorem mv_coprime_six_harmonic_lower (y : ℝ) (hy : 60 ≤ y) :
    (301 / 500 : ℝ) + (Real.log y - Real.log 2) / 3 - 2 / y ≤
      mvCoprimeSixHarmonic y := by
  have hy0 : 0 < y := by linarith
  have hlow := harmonic_six_lower y hy
  have hupp := shifted_harmonic_six_le hy0
  have hf : mvCoprimeSixHarmonic y =
      (∑ n ∈ (Icc 1 (Nat.floor y)).filter (Nat.Coprime · 6), 1 / (n : ℝ)) -
      (∑ n ∈ (Icc 1 (Nat.floor y)).filter (Nat.Coprime · 6), 1 / (y + n)) := by
    rw [mvCoprimeSixHarmonic, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hn0 : 0 < (n : ℝ) := by
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).1
    have hsum : 0 < y + n := by positivity
    rw [mvWeight, show 1 + (n : ℝ) / y = (y + n) / y by rw [add_div, div_self hy0.ne'],
      inv_div]
    field_simp [hy0.ne', hn0.ne', hsum.ne']
    ring
  rw [hf, sub_div, show (2 : ℝ) / y = 2 * (1 / y) by ring]
  linarith

/-- An explicit lower bound for the weighted Montgomery–Vaughan denominator.
The proof uses reciprocal sums in the two reduced classes modulo six. -/
theorem mv_denominator_log_margin (z : ℝ) (hz : 360 ≤ z) :
    Real.log z + 177 / 500 ≤ mvDenominator z := by
  have hz0 : 0 < z := by linarith
  have h := mv_denominator_ge_harmonic_six z hz0
  have h₁ := mv_coprime_six_harmonic_lower z (by linarith)
  have h₂ := mv_coprime_six_harmonic_lower (z / 2) (by linarith)
  have h₃ := mv_coprime_six_harmonic_lower (z / 3) (by linarith)
  have h₆ := mv_coprime_six_harmonic_lower (z / 6) (by linarith)
  rw [Real.log_div hz0.ne' (by norm_num), show (2 : ℝ) / (z / 2) = 4 / z by ring] at h₂
  rw [Real.log_div hz0.ne' (by norm_num), show (2 : ℝ) / (z / 3) = 6 / z by ring] at h₃
  rw [Real.log_div hz0.ne' (by norm_num), show (2 : ℝ) / (z / 6) = 12 / z by ring,
    show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)] at h₆
  have hsmall : 15 / z ≤ (1 / 24 : ℝ) := (div_le_iff₀ hz0).2 (by linarith)
  rw [show (15 : ℝ) / z = 15 * (1 / z) by ring] at hsmall
  rw [show (2 : ℝ) / z = 2 * (1 / z) by ring] at h₁
  rw [show (4 : ℝ) / z = 4 * (1 / z) by ring] at h₂
  rw [show (6 : ℝ) / z = 6 * (1 / z) by ring] at h₃
  rw [show (12 : ℝ) / z = 12 * (1 / z) by ring] at h₆
  linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]

/-- The arithmetic estimate for a coprime weighted denominator at the large-ratio cutoff. -/
theorem mv_coprime_denominator_margin (N : ℝ) (q : ℕ) (hN : 200000 ≤ N) (hq : q ≠ 0) :
    let z := Real.sqrt ((2 / 3 : ℝ) * N)
    let J := (q : ℝ) / q.totient *
      (∑ n ∈ (Icc 1 (Nat.floor z)).filter (fun n => Squarefree n ∧ n.Coprime q),
        mvWeight z n / (n.totient : ℝ))
    (((Icc 1 (Nat.floor z)).filter Nat.Prime).card : ℝ) + N / J <
      2 * (N - 1) / Real.log N := by
  let z := Real.sqrt ((2 / 3 : ℝ) * N)
  let J := (q : ℝ) / q.totient *
    (∑ n ∈ (Icc 1 (Nat.floor z)).filter (fun n => Squarefree n ∧ n.Coprime q),
      mvWeight z n / (n.totient : ℝ))
  have hz : 360 ≤ z := Real.le_sqrt_of_sq_le (by linarith)
  have hz0 : 0 < z := by linarith
  have hJ : mvDenominator z ≤ J := by
    have h := weighted_mv_denominator_le_coprime q (Nat.floor z) hq z⁻¹ (by positivity)
    simpa only [mvDenominator, mvWeight, J, div_eq_mul_inv, mul_comm] using h
  exact SharpBounds.mv_large_ratio_margin N J hN ((mv_denominator_log_margin z hz).trans hJ)

#print axioms mv_denominator_log_margin
#print axioms mv_coprime_denominator_margin

end ModeFiveSelberg
end

section

open Finset

namespace SharpBounds

/-- The residue-class upper bound needed from the large sieve with local spacings. -/
def LocalSpacingSieveForPrimes : Prop :=
  ∀ (x : ℝ) (q a : ℕ), 1 ≤ q → Nat.Coprime a q → 240000 * q < x →
    let N : ℝ := (Nat.floor (x / (q : ℝ)) : ℝ) + 1
    let z := Real.sqrt ((2 / 3 : ℝ) * N)
    let J := (q : ℝ) / q.totient *
      (∑ n ∈ (Icc 1 (Nat.floor z)).filter (fun n => Squarefree n ∧ n.Coprime q),
        ModeFiveSelberg.mvWeight z n / (n.totient : ℝ))
    ((q.totient : ℝ) / q) *
      (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
        (((Icc 1 (Nat.floor z)).filter Nat.Prime).card : ℝ) + N / J

/-- The small-ratio wheel and explicit denominator leave only the local-spacing sieve step. -/
theorem b29_of_local_spacing_sieve (hs : LocalSpacingSieveForPrimes) : target_pred 2 := by
  refine ⟨by norm_num, ?_⟩
  intro x q a hq hx hc
  by_cases hnear : x ≤ 240000 * q
  · exact b29_240000_moduli_bound x q a hq hx hnear
  let r := x / (q : ℝ)
  let N : ℝ := (Nat.floor r : ℝ) + 1
  have hq0 : 0 < q := hq
  have hqR : 0 < (q : ℝ) := by exact_mod_cast hq0
  have hr : (240000 : ℝ) < r := (lt_div_iff₀ hqR).2 (lt_of_not_ge hnear)
  have hr0 : 0 < r := by linarith
  have hfloor : N - 1 ≤ r := by
    dsimp [N]
    simpa using Nat.floor_le hr0.le
  have hN : r < N := by
    dsimp [N]
    exact_mod_cast Nat.lt_floor_add_one r
  have hN0 : 200000 ≤ N := by linarith
  have hlogr : 0 < Real.log r := Real.log_pos (by linarith)
  have hlogN : Real.log r ≤ Real.log N := Real.log_le_log hr0 hN.le
  have hlogN0 : 0 < Real.log N := hlogr.trans_le hlogN
  have hcmp : 2 * (N - 1) / Real.log N ≤ 2 * r / Real.log r := calc
    _ ≤ 2 * r / Real.log N := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfloor (by norm_num)) hlogN0.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hlogr hlogN
  have hU := hs x q a hq hc (lt_of_not_ge hnear)
  have hA := ModeFiveSelberg.mv_coprime_denominator_margin N q hN0 hq0.ne'
  have hstrict := (hU.trans_lt hA).trans_le hcmp
  have hφ : 0 < (q.totient : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr hq0
  let P : ℝ := (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ)
  change (q.totient : ℝ) / q * P < 2 * r / Real.log r at hstrict
  change P < 2 * x / ((q.totient : ℝ) * Real.log r)
  apply (lt_div_iff₀ (mul_pos hφ hlogr)).2
  have ht := (lt_div_iff₀ hlogr).1 hstrict
  have hu := mul_lt_mul_of_pos_right ht hqR
  dsimp only [r] at hu
  rw [show (((q.totient : ℝ) / q) * P) * Real.log (x / (q : ℝ)) * q =
      P * ((q.totient : ℝ) * Real.log (x / (q : ℝ))) by field_simp,
    show 2 * (x / (q : ℝ)) * q = 2 * x by field_simp] at hu
  exact hu

#print axioms b29_of_local_spacing_sieve

end SharpBounds
end

section

open Finset Polynomial
open scoped ArithmeticFunction.Moebius

namespace ModeFiveSelberg

private theorem sum_nth_roots_complex (n : ℕ) (hn : 0 < n) :
    (∑ u ∈ nthRootsFinset n (1 : ℂ), u) = if n = 1 then 1 else 0 := by
  classical
  let z : ℂ := Complex.exp (2 * Real.pi * Complex.I / n)
  have hz : IsPrimitiveRoot z n := Complex.isPrimitiveRoot_exp n hn.ne'
  have heq : nthRootsFinset n (1 : ℂ) = (range n).image (z ^ ·) := by
    rw [nthRootsFinset_def, IsPrimitiveRoot.nthRoots_eq hz (one_pow n)]
    ext a
    simp
  rw [heq, Finset.sum_image (fun i hi j hj h => hz.pow_inj (mem_range.mp hi) (mem_range.mp hj) h)]
  by_cases h : n = 1
  · simp [h]
  · have hlt : 1 < n := by omega
    rw [ite_eq_right h, geom_sum_eq (hz.ne_one hlt), hz.pow_eq_one, sub_self, zero_div]

/-- Möbius inversion of the sum of all roots of unity gives the sum over primitive roots. -/
theorem sum_primitive_roots_eq_moebius (n : ℕ) (hn : 0 < n) :
    (∑ u ∈ primitiveRoots n ℂ, u) = (μ n : ℂ) := by
  classical
  let f (d : ℕ) : ℂ := ∑ u ∈ primitiveRoots d ℂ, u
  let g (d : ℕ) : ℂ := if d = 1 then 1 else 0
  have hsum (d : ℕ) (hd : 0 < d) : (∑ i ∈ d.divisors, f i) = g d := by
    have hdis : (d.divisors : Set ℕ).PairwiseDisjoint (fun k => primitiveRoots k ℂ) :=
      fun _ _ _ _ hne => IsPrimitiveRoot.disjoint hne
    dsimp [f, g]
    rw [← Finset.sum_biUnion hdis, ← IsPrimitiveRoot.nthRoots_one_eq_biUnion_primitiveRoots]
    exact sum_nth_roots_complex d hd
  have hi := ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq.mp hsum n hn
  change f n = (μ n : ℂ)
  rw [← hi, Nat.sum_divisorsAntidiagonal' (f := fun i j => (μ i : ℂ) * g j)]
  calc
    _ = (μ (n / 1) : ℂ) * g 1 := by
      apply Finset.sum_eq_single_of_mem 1 (Nat.mem_divisors.mpr ⟨one_dvd n, hn.ne'⟩)
      intro d _ hd
      simp [g, hd]
    _ = _ := by simp [g]

/-- Ramanujan's sum at a unit equals the Möbius function. -/
theorem coprime_root_power_sum_eq_moebius {z : ℂ} {n : ℕ} (hn : 0 < n)
    (hz : IsPrimitiveRoot z n) :
    (∑ a ∈ (range n).filter (Nat.Coprime · n), z ^ a) = (μ n : ℂ) := by
  classical
  rw [← sum_primitive_roots_eq_moebius n hn]
  let _ : NeZero n := ⟨hn.ne'⟩
  have hset : ((range n).filter (Nat.Coprime · n)).image (z ^ ·) = primitiveRoots n ℂ := by
    ext w
    simp only [mem_image, mem_filter, mem_range, mem_primitiveRoots hn, hz.isPrimitiveRoot_iff]
    constructor
    · rintro ⟨a, ⟨ha, hc⟩, rfl⟩
      exact ⟨a, ha, hc, rfl⟩
    · rintro ⟨a, ha, hc, heq⟩
      exact ⟨a, ⟨ha, hc⟩, heq⟩
  rw [← hset, Finset.sum_image]
  intro a ha b hb h
  exact hz.pow_inj (mem_range.mp (mem_filter.mp ha).1) (mem_range.mp (mem_filter.mp hb).1) h

#print axioms coprime_root_power_sum_eq_moebius

/-- Ramanujan's identity and Cauchy–Schwarz bound the Fourier energy of
a set supported on reduced classes. -/
theorem reduced_fourier_energy_lower {n : ℕ} (hn : 0 < n) (hs : Squarefree n)
    {z : ℂ} (hz : IsPrimitiveRoot z n) (A : Finset ℕ) (g : ℕ → ℕ)
    (hg : ∀ k ∈ A, (g k).Coprime n) :
    (A.card : ℝ) ^ 2 / (n.totient : ℝ) ≤
      ∑ a ∈ (range n).filter (Nat.Coprime · n), ‖∑ k ∈ A, z ^ (g k * a)‖ ^ 2 := by
  classical
  let R := (range n).filter (Nat.Coprime · n)
  let S (a : ℕ) : ℂ := ∑ k ∈ A, z ^ (g k * a)
  have hsum : (∑ a ∈ R, S a) = (A.card : ℂ) * (μ n : ℂ) := by
    dsimp [S]
    rw [Finset.sum_comm]
    calc
      _ = ∑ k ∈ A, (μ n : ℂ) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp_rw [pow_mul]
        exact coprime_root_power_sum_eq_moebius hn (hz.pow_of_coprime (g k) (hg k hk))
      _ = _ := by simp [nsmul_eq_mul]
  have hMu : ‖(μ n : ℂ)‖ = 1 := by
    rcases (ArithmeticFunction.moebius_ne_zero_iff_eq_or.mp
      (ArithmeticFunction.moebius_ne_zero_iff_squarefree.mpr hs)) with h | h <;> simp [h]
  have htri : (A.card : ℝ) ≤ ∑ a ∈ R, ‖S a‖ := by
    simpa only [hsum, norm_mul, hMu, mul_one, Complex.norm_natCast] using norm_sum_le R S
  have hR : R.card = n.totient := by
    rw [Nat.totient_eq_card_coprime]
    congr 1
    exact filter_congr (fun m _ => Nat.coprime_comm)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq R (fun _ => (1 : ℝ)) (fun a => ‖S a‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, hR] at hCS
  have hnP : 0 < (n.totient : ℝ) := by exact_mod_cast (Nat.totient_pos.mpr hn)
  change (A.card : ℝ) ^ 2 / (n.totient : ℝ) ≤ ∑ a ∈ R, ‖S a‖ ^ 2
  apply (div_le_iff₀ hnP).2
  rw [mul_comm]
  exact (pow_le_pow_left₀ (by positivity) htri 2).trans hCS

#print axioms reduced_fourier_energy_lower


/-- A residue class contributes the full Möbius-weighted energy at squarefree
moduli smaller than every prime in the sampled progression. -/
theorem progression_fourier_energy_lower
    {d : ℕ} (hd : 0 < d) (hs : Squarefree d) {z : ℂ} (hz : IsPrimitiveRoot z d)
    (q a : ℕ) (A : Finset ℕ)
    (hA : ∀ k ∈ A, Nat.Prime (q * k + a) ∧ d < q * k + a) :
    (A.card : ℝ) ^ 2 / (d.totient : ℝ) ≤
      ∑ h ∈ (range d).filter (Nat.Coprime · d), ‖∑ k ∈ A, z ^ (q * k * h)‖ ^ 2 := by
  have hC (k : ℕ) (hk : k ∈ A) : (q * k + a).Coprime d := by
    obtain ⟨hp, hlt⟩ := hA k hk
    exact hp.coprime_iff_not_dvd.mpr (fun h => (Nat.not_le_of_gt hlt) (Nat.le_of_dvd hd h))
  calc
    _ ≤ ∑ h ∈ (range d).filter (Nat.Coprime · d), ‖∑ k ∈ A, z ^ ((q * k + a) * h)‖ ^ 2 :=
      reduced_fourier_energy_lower hd hs hz A (fun k => q * k + a) hC
    _ = _ := by
      apply Finset.sum_congr rfl
      intro h _
      simp_rw [add_mul, pow_add]
      rw [← Finset.sum_mul, norm_mul, norm_pow, hz.norm'_eq_one hd.ne', one_pow, mul_one]

#print axioms progression_fourier_energy_lower


/-- The weighted additive sieve inequality implies the count bound for the
large primes in an affine progression. The hypothesis is its exact Fourier
energy upper bound at the squarefree moduli in D. -/
theorem progression_card_le_of_weighted_energy
    (N t : ℝ) (hN : 0 < N) (ht : 0 < t) (htN : t ^ 2 = (2 / 3) * N)
    (D : Finset ℕ) (hD : D.Nonempty) (hDsf : ∀ d ∈ D, 0 < d ∧ Squarefree d)
    (ζ : ℕ → ℂ) (hζ : ∀ d ∈ D, IsPrimitiveRoot (ζ d) d)
    (q a : ℕ) (A : Finset ℕ)
    (hA : ∀ d ∈ D, ∀ k ∈ A, Nat.Prime (q * k + a) ∧ d < q * k + a)
    (hupper : (∑ d ∈ D,
      (∑ h ∈ (range d).filter (Nat.Coprime · d), ‖∑ k ∈ A, ζ d ^ (q * k * h)‖ ^ 2) /
        (N + (3 / 2 : ℝ) * d * t)) ≤ A.card) :
    (A.card : ℝ) ≤ N / (∑ d ∈ D, (1 + (d : ℝ) / t)⁻¹ / (d.totient : ℝ)) := by
  let J := ∑ d ∈ D, (1 + (d : ℝ) / t)⁻¹ / (d.totient : ℝ)
  let K : ℝ := A.card
  have hJ : 0 < J := Finset.sum_pos (fun d hd => by
    have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hDsf d hd).1
    positivity) hD
  have hcoef (d : ℕ) : N + (3 / 2 : ℝ) * d * t = N * (1 + (d : ℝ) / t) := by
    field_simp [ht.ne']
    nlinarith only [congrArg (fun r : ℝ => (d : ℝ) * r) htN]
  have hbound : K ^ 2 / N * J ≤ K := by
    apply le_trans _ hupper
    dsimp only [J]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro d hd
    have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hDsf d hd).1
    have h₁ : 0 < 1 + (d : ℝ) / t := by positivity
    have heq : K ^ 2 / N * ((1 + (d : ℝ) / t)⁻¹ / (d.totient : ℝ)) =
        (K ^ 2 / (d.totient : ℝ)) / (N + (3 / 2 : ℝ) * d * t) := by
      rw [hcoef]
      field_simp [hN.ne', h₁.ne', hφ.ne', ht.ne']
    rw [heq]
    have hL := progression_fourier_energy_lower (hDsf d hd).1 (hDsf d hd).2
      (hζ d hd) q a A (hA d hd)
    exact div_le_div_of_nonneg_right hL (by positivity)
  change K ≤ N / J
  by_cases hK : K = 0
  · rw [hK]
    positivity
  · have hK' : 0 < K := lt_of_le_of_ne (by positivity) (Ne.symm hK)
    apply (le_div_iff₀ hJ).2
    apply le_of_mul_le_mul_left (a := K) _ hK'
    have tmp : K ^ 2 * J ≤ K * N := by
      apply (div_le_iff₀ hN).1
      rw [mul_div_right_comm]
      exact hbound
    nlinarith only [tmp]

#print axioms progression_card_le_of_weighted_energy


end ModeFiveSelberg
end

section

namespace ModeFiveSelberg

/-- The pairwise denominator bound underlying local spacing of reduced fractions.
Cf. the separated-frequency formalization in OpenAI's Ostmann development,
revision 0a7d702ba75db81ba09de7600adeefcd637588c1. -/
theorem reduced_fraction_pair_spacing {d e a b : ℕ}
    (hd : 0 < d) (he : 0 < e) (ha : a < d) (hb : b < e)
    (hac : a.Coprime d) (hbc : b.Coprime e)
    (hne : (d, a) ≠ (e, b)) (j : ℤ) :
    1 / ((d : ℝ) * e) ≤ |(a : ℝ) / d - (b : ℝ) / e - j| := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have heR : 0 < (e : ℝ) := by exact_mod_cast he
  let u : ℝ := (a : ℝ) / d - (b : ℝ) / e - j
  have hu : u ≠ 0 := by
    intro h
    have haL : 0 ≤ (a : ℝ) / d := by positivity
    have hbL : 0 ≤ (b : ℝ) / e := by positivity
    have haU : (a : ℝ) / d < 1 := (div_lt_one hdR).2 (by exact_mod_cast ha)
    have hbU : (b : ℝ) / e < 1 := (div_lt_one heR).2 (by exact_mod_cast hb)
    dsimp [u] at h
    have hjL : (-1 : ℤ) < j := by exact_mod_cast (show (-1 : ℝ) < (j : ℝ) by linarith)
    have hjU : j < (1 : ℤ) := by exact_mod_cast (show (j : ℝ) < (1 : ℝ) by linarith)
    have hj : j = 0 := by omega
    simp only [hj, Int.cast_zero, sub_zero, sub_eq_zero] at h
    have hcross : a * e = b * d := by
      exact_mod_cast (div_eq_div_iff hdR.ne' heR.ne').mp h
    have hdvd : d ∣ e := hac.symm.dvd_mul_left.mp (hcross ▸ dvd_mul_left d b)
    have hedv : e ∣ d := hbc.symm.dvd_mul_left.mp (hcross.symm ▸ dvd_mul_left e a)
    have hde := Nat.dvd_antisymm hdvd hedv
    subst e
    have hab := Nat.eq_of_mul_eq_mul_right hd hcross
    exact hne (Prod.ext rfl hab)
  let n : ℤ := (a : ℤ) * e - (b : ℤ) * d - j * d * e
  have hn : (n : ℝ) = ((d : ℝ) * e) * u := by
    dsimp [n, u]
    push_cast
    field_simp
  have hn0 : n ≠ 0 := by
    intro h
    rw [h, Int.cast_zero] at hn
    exact hu ((mul_eq_zero.mp hn.symm).resolve_left (mul_ne_zero hdR.ne' heR.ne'))
  have h : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
  rw [hn, abs_mul, abs_of_pos (mul_pos hdR heR)] at h
  apply (div_le_iff₀ (mul_pos hdR heR)).2
  simpa [u, mul_comm] using h

/-- The local circle spacing at denominator d in a Farey family of order Z. -/
theorem reduced_fraction_local_spacing {Z d e a b : ℕ}
    (hd : 0 < d) (he : 0 < e) (heZ : e ≤ Z) (ha : a < d) (hb : b < e)
    (hac : a.Coprime d) (hbc : b.Coprime e)
    (hne : (d, a) ≠ (e, b)) (j : ℤ) :
    1 / ((d : ℝ) * Z) ≤ |(a : ℝ) / d - (b : ℝ) / e - j| := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have heR : 0 < (e : ℝ) := by exact_mod_cast he
  have hZ : (e : ℝ) ≤ Z := by exact_mod_cast heZ
  exact (div_le_div_of_nonneg_left zero_le_one (mul_pos hdR heR)
    (mul_le_mul_of_nonneg_left hZ hdR.le)).trans
    (reduced_fraction_pair_spacing hd he ha hb hac hbc hne j)

#print axioms reduced_fraction_local_spacing

end ModeFiveSelberg
end

section

open Finset

namespace ModeFiveSelberg

def fareySquarefreeModuli (Z q : ℕ) : Finset ℕ :=
  (Icc 1 Z).filter (fun d => Squarefree d ∧ d.Coprime q)

noncomputable def fareyRoot (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / d)

noncomputable def fareyProgressionEnergy (d q : ℕ) (A : Finset ℕ) : ℝ :=
  ∑ h ∈ (range d).filter (Nat.Coprime · d), ‖∑ k ∈ A, fareyRoot d ^ (q * k * h)‖ ^ 2

/-- The local-spacing additive sieve specialized to the reduced fractions used
to count primes in a progression. Only large Farey cutoffs are needed. -/
def LocalFareySquarefreeEnergy : Prop :=
  ∀ (M Z q : ℕ) (A : Finset ℕ), 0 < M → 360 ≤ Z → 0 < q → A ⊆ range M →
    (∑ d ∈ fareySquarefreeModuli Z q,
      fareyProgressionEnergy d q A / ((M : ℝ) + (3 / 2 : ℝ) * d * Z)) ≤ A.card

private theorem progression_prime_count_split (x z : ℝ) (q a : ℕ) (hx : 0 ≤ x) (hq : 0 < q) :
    let r := x / (q : ℝ)
    let M := Nat.floor r + 1
    let A := (range M).filter (fun k =>
      Nat.Prime (q * k + a % q) ∧ Nat.floor z < q * k + a % q ∧
        q * k + a % q ≤ Nat.floor x)
    (((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card : ℝ) ≤
      (((Icc 1 (Nat.floor z)).filter Nat.Prime).card : ℝ) + A.card := by
  dsimp only
  let r := x / (q : ℝ)
  let M := Nat.floor r + 1
  let A := (range M).filter (fun k =>
    Nat.Prime (q * k + a % q) ∧ Nat.floor z < q * k + a % q ∧
      q * k + a % q ≤ Nat.floor x)
  let P := (Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)
  let B := (Icc 1 (Nat.floor z)).filter Nat.Prime
  let P₁ := P.filter (· ≤ Nat.floor z)
  let P₂ := P.filter (¬ · ≤ Nat.floor z)
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hr : 0 ≤ r := div_nonneg hx hqR.le
  have hB : P₁ ⊆ B := by
    intro p hp
    have ⟨hpP, hpz⟩ := Finset.mem_filter.mp hp
    have ⟨hpI, hprime, _⟩ := Finset.mem_filter.mp hpP
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hpI).1, hpz⟩, hprime⟩
  have hrec (p : ℕ) (hp : p ∈ P) : q * (p / q) + a % q = p := by
    have hm := (Finset.mem_filter.mp hp).2.2
    rw [← hm, add_comm, Nat.mod_add_div]
  have hA : P₂.card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (· / q)
    · intro p hp
      have ⟨hpP, hpz⟩ := Finset.mem_filter.mp (show p ∈ P₂ from hp)
      have ⟨hpI, hprime, _⟩ := Finset.mem_filter.mp hpP
      have hpx := (Finset.mem_Icc.mp hpI).2
      have hpq : q * (p / q) ≤ Nat.floor x := (Nat.mul_div_le p q).trans hpx
      have hpqR : (q : ℝ) * ((p / q : ℕ) : ℝ) ≤ x :=
        (by exact_mod_cast hpq : (q : ℝ) * ((p / q : ℕ) : ℝ) ≤ (Nat.floor x : ℝ)).trans
          (Nat.floor_le hx)
      have hpm : p / q ≤ Nat.floor r := (Nat.le_floor_iff hr).mpr
        ((le_div_iff₀ hqR).2 (by simpa only [mul_comm] using hpqR))
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hpm),
        by rw [hrec p hpP]; exact ⟨hprime, lt_of_not_ge hpz, hpx⟩⟩
    · intro p hp s hs hh
      have hpR := hrec p (Finset.mem_filter.mp (show p ∈ P₂ from hp)).1
      have hsR := hrec s (Finset.mem_filter.mp (show s ∈ P₂ from hs)).1
      exact hpR.symm.trans ((congrArg (fun k : ℕ => q * k + a % q) hh).trans hsR)
  have hsplit : P₁.card + P₂.card = P.card := Finset.card_filter_add_card_filter_not (s := P) (· ≤ Nat.floor z)
  change (P.card : ℝ) ≤ (B.card : ℝ) + A.card
  have hc := Nat.add_le_add (Finset.card_le_card hB) hA
  rw [hsplit] at hc
  exact_mod_cast hc

open SharpBounds in
/-- The weighted Farey inequality supplies the local-spacing prime sieve
after splitting off the primes at most the sieve cutoff. -/
theorem local_spacing_prime_sieve_of_farey (hE : LocalFareySquarefreeEnergy) :
    LocalSpacingSieveForPrimes := by
  intro x q a hq _ hx
  let r := x / (q : ℝ)
  let M := Nat.floor r + 1
  let N : ℝ := M
  let z := Real.sqrt ((2 / 3 : ℝ) * N)
  let Z := Nat.floor z
  let A := (range M).filter (fun k =>
    Nat.Prime (q * k + a % q) ∧ Z < q * k + a % q ∧ q * k + a % q ≤ Nat.floor x)
  let D := fareySquarefreeModuli Z q
  have hq0 : 0 < q := hq
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq0
  have hr : 240000 < r := (lt_div_iff₀ hqR).2 hx
  have hx0 : 0 ≤ x := (show 0 ≤ 240000 * (q : ℝ) by positivity).trans hx.le
  have hN : r < N := by
    simpa only [N, M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one r
  have hN0 : 0 < N := by linarith
  have hM : 0 < M := Nat.zero_lt_succ _
  have hz : 360 ≤ z := Real.le_sqrt_of_sq_le (by linarith)
  have hz0 : 0 < z := by linarith
  have hZ : 360 ≤ Z := (Nat.le_floor_iff hz0.le).2 (by simpa using hz)
  have hZz := Nat.floor_le hz0.le
  have hD : D.Nonempty :=
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      squarefree_one, Nat.coprime_one_left q⟩⟩
  have hDsf (d : ℕ) (hd : d ∈ D) : 0 < d ∧ Squarefree d :=
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1, (Finset.mem_filter.mp hd).2.1⟩
  have hζ (d : ℕ) (hd : d ∈ D) : IsPrimitiveRoot (fareyRoot d) d :=
    Complex.isPrimitiveRoot_exp d (hDsf d hd).1.ne'
  have hA (d : ℕ) (hd : d ∈ D) (k : ℕ) (hk : k ∈ A) :
      Nat.Prime (q * k + a % q) ∧ d < q * k + a % q := by
    have ⟨hp, hlt, _⟩ := (Finset.mem_filter.mp hk).2
    exact ⟨hp, ((Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2).trans_lt hlt⟩
  have hE' := hE M Z q A hM hZ hq0 (Finset.filter_subset _ _)
  have hweighted : (∑ d ∈ D, fareyProgressionEnergy d q A /
      (N + (3 / 2 : ℝ) * d * z)) ≤ A.card := by
    apply le_trans _ hE'
    apply Finset.sum_le_sum
    intro d _
    have hnum : 0 ≤ fareyProgressionEnergy d q A := by
      unfold fareyProgressionEnergy
      positivity
    exact div_le_div_of_nonneg_left hnum (by positivity)
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (show (Z : ℝ) ≤ z from hZz) (by positivity)))
  have hzN : z ^ 2 = (2 / 3 : ℝ) * N := Real.sq_sqrt (by positivity)
  have hcap := progression_card_le_of_weighted_energy N z hN0 hz0 hzN D hD hDsf
    fareyRoot hζ q (a % q) A hA hweighted
  let U := ∑ d ∈ D, mvWeight z d / (d.totient : ℝ)
  have hU : 0 < U := by
    apply Finset.sum_pos _ hD
    intro d hd
    have hφ : 0 < (d.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (hDsf d hd).1
    unfold mvWeight
    positivity
  have hcap' : (A.card : ℝ) ≤ N / U := hcap
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq0
  have hscale : (q.totient : ℝ) / q ≤ 1 :=
    (div_le_one hqR).2 (by exact_mod_cast Nat.totient_le q)
  let B : ℝ := ((Icc 1 (Nat.floor z)).filter Nat.Prime).card
  let P : ℝ := ((Icc 1 (Nat.floor x)).filter (fun p => Nat.Prime p ∧ p % q = a % q)).card
  have hP : P ≤ B + A.card := progression_prime_count_split x z q a hx0 hq0
  have hcast : (Nat.floor (x / (q : ℝ)) : ℝ) + 1 = N := by simp [N, M, r]
  dsimp only
  rw [hcast]
  change ((q.totient : ℝ) / q) * P ≤ B + N / (((q : ℝ) / q.totient) * U)
  calc
    _ ≤ ((q.totient : ℝ) / q) * (B + A.card) := mul_le_mul_of_nonneg_left hP (by positivity)
    _ = ((q.totient : ℝ) / q) * B + ((q.totient : ℝ) / q) * A.card := mul_add ..
    _ ≤ 1 * B + ((q.totient : ℝ) / q) * (N / U) :=
      add_le_add (mul_le_mul_of_nonneg_right hscale (by positivity))
        (mul_le_mul_of_nonneg_left hcap' (by positivity))
    _ = _ := by
      rw [one_mul]
      field_simp

/-- The all-range Brun–Titchmarsh coefficient two follows from the weighted
large sieve for the reduced fractions with squarefree denominators. -/
theorem b29_of_local_farey_energy (hE : LocalFareySquarefreeEnergy) : SharpBounds.target_pred 2 :=
  SharpBounds.b29_of_local_spacing_sieve (local_spacing_prime_sieve_of_farey hE)

#print axioms local_spacing_prime_sieve_of_farey
#print axioms b29_of_local_farey_energy

end ModeFiveSelberg
end

section

open Finset

namespace ModeFiveSelberg

noncomputable def localSievePhase (t : ℝ) : ℂ :=
  Complex.exp ((t : ℂ) * (2 * Real.pi * Complex.I))

def HasLocalCircleSpacing {ι : Type} (x δ : ι → ℝ) : Prop :=
  ∀ ⦃i j⦄, i ≠ j → ∀ m : ℤ, δ i ≤ |x i - x j - m|

/-- The weighted additive large sieve needed for the large-ratio progression.
The upper cutoff on the local radii avoids the circle-doubling step. -/
def SmallRadiusAdditiveSieve : Prop :=
  ∀ (ι : Type) [Fintype ι] (x δ : ι → ℝ) (M : ℕ) (b : Fin M → ℂ),
    (∀ i, 0 < δ i) → (∀ i, δ i ≤ 1 / 360) → HasLocalCircleSpacing x δ →
    (∑ i, ‖∑ k, b k * localSievePhase ((k.val : ℝ) * x i)‖ ^ 2 /
      ((M : ℝ) + (3 / 2 : ℝ) / δ i)) ≤ ∑ k, ‖b k‖ ^ 2

private theorem div_eq_reduced_num_add (q a d : ℕ) (hd : 0 < d) :
    ((q : ℝ) * a) / d =
      (((q * a) % d : ℕ) : ℝ) / d + (((q * a) / d : ℕ) : ℝ) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have h : ((q : ℝ) * a) = (((q * a) % d : ℕ) : ℝ) +
      d * (((q * a) / d : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mod_add_div (q * a) d).symm
  rw [h, add_div, mul_comm (d : ℝ), mul_div_cancel_right₀ _ hdR.ne']

/-- Multiplication of each numerator by a fixed unit modulo its denominator
preserves the lower bound for local circle spacing. -/
theorem twisted_farey_local_spacing {q Z d e a b : ℕ}
    (hd : 0 < d) (he : 0 < e) (heZ : e ≤ Z) (ha : a < d) (hb : b < e)
    (had : a.Coprime d) (hbe : b.Coprime e) (hdq : d.Coprime q) (heq : e.Coprime q)
    (hne : (d, a) ≠ (e, b)) (m : ℤ) :
    1 / ((d : ℝ) * Z) ≤ |((q : ℝ) * a) / d - ((q : ℝ) * b) / e - m| := by
  let u := (q * a) % d
  let v := (q * b) % e
  have hu : u.Coprime d := by
    change ((q * a) % d).gcd d = 1
    rw [← Nat.gcd_rec]
    exact (hdq.symm.mul_left had).symm
  have hv : v.Coprime e := by
    change ((q * b) % e).gcd e = 1
    rw [← Nat.gcd_rec]
    exact (heq.symm.mul_left hbe).symm
  have hne' : (d, u) ≠ (e, v) := by
    intro h
    have hh : d = e := congrArg Prod.fst h
    subst e
    have heq' : q * a ≡ q * b [MOD d] := congrArg Prod.snd h
    have hab := Nat.ModEq.cancel_left_of_coprime hdq heq'
    change a % d = b % d at hab
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hab
    exact hne (Prod.ext rfl hab)
  let ja : ℕ := (q * a) / d
  let jb : ℕ := (q * b) / e
  let j : ℤ := m - (ja : ℤ) + (jb : ℤ)
  have hj : (j : ℝ) = (m : ℝ) - (ja : ℝ) + (jb : ℝ) := by
    simp only [j, Int.cast_add, Int.cast_sub, Int.cast_natCast]
  have hw := reduced_fraction_local_spacing hd he heZ (Nat.mod_lt _ hd)
    (Nat.mod_lt _ he) hu hv hne' j
  change 1 / ((d : ℝ) * Z) ≤ |(u : ℝ) / d - (v : ℝ) / e - (j : ℝ)| at hw
  rw [hj] at hw
  rw [div_eq_reduced_num_add q a d hd, div_eq_reduced_num_add q b e he]
  change 1 / ((d : ℝ) * Z) ≤ |((u : ℝ) / d + ja) - ((v : ℝ) / e + jb) - m|
  convert hw using 2; ring

private theorem farey_root_phase (q d h k : ℕ) :
    localSievePhase ((k : ℝ) * (((q : ℝ) * h) / d)) =
      fareyRoot d ^ (q * k * h) := by
  unfold localSievePhase fareyRoot
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem sum_range_indicator {α : Type} [AddCommMonoid α] (M : ℕ) (A : Finset ℕ)
    (hA : A ⊆ range M) (f : ℕ → α) :
    (∑ k : Fin M, if k.val ∈ A then f k.val else 0) = ∑ k ∈ A, f k := by
  rw [Fin.sum_univ_eq_sum_range (fun k => if k ∈ A then f k else 0), ← Finset.sum_filter]
  have heq : (range M).filter (· ∈ A) = A := by
    ext k
    exact ⟨fun h => (Finset.mem_filter.mp h).2, fun h => Finset.mem_filter.mpr ⟨hA h, h⟩⟩
  rw [heq]

/-- The small-radius large sieve restricted to twisted reduced Farey fractions. -/
theorem farey_energy_of_small_radius_sieve (hS : SmallRadiusAdditiveSieve) :
    LocalFareySquarefreeEnergy := by
  classical
  intro M Z q A _ hZ _ hA
  let D := fareySquarefreeModuli Z q
  let R (d : ℕ) := (range d).filter (Nat.Coprime · d)
  let T := D.sigma R
  let x (i : ↥T) : ℝ := ((q : ℝ) * i.val.2) / i.val.1
  let δ (i : ↥T) : ℝ := 1 / ((i.val.1 : ℝ) * Z)
  let b (k : Fin M) : ℂ := if k.val ∈ A then 1 else 0
  have hD (i : ↥T) : 1 ≤ i.val.1 ∧ i.val.1 ≤ Z ∧ i.val.1.Coprime q ∧
      i.val.2 < i.val.1 ∧ i.val.2.Coprime i.val.1 := by
    have ⟨hd, hh⟩ := Finset.mem_sigma.mp i.property
    have ⟨hdI, _, hdq⟩ := Finset.mem_filter.mp hd
    have ⟨hd1, hdZ⟩ := Finset.mem_Icc.mp hdI
    have ⟨hhR, hhd⟩ := Finset.mem_filter.mp hh
    exact ⟨hd1, hdZ, hdq, Finset.mem_range.mp hhR, hhd⟩
  have hδ (i : ↥T) : 0 < δ i := by
    have hd0 : 0 < (i.val.1 : ℝ) := by exact_mod_cast (hD i).1
    have hZ0 : 0 < (Z : ℝ) := by exact_mod_cast (show 0 < Z by omega)
    dsimp [δ]
    positivity
  have hδmax (i : ↥T) : δ i ≤ 1 / 360 := by
    have hd1 : (1 : ℝ) ≤ i.val.1 := by exact_mod_cast (hD i).1
    have hZR : (360 : ℝ) ≤ Z := by exact_mod_cast hZ
    dsimp [δ]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (by nlinarith only [mul_nonneg (sub_nonneg.mpr hd1) (show 0 ≤ (Z : ℝ) by positivity), hZR])
  have hsep : HasLocalCircleSpacing x δ := by
    intro i j hij m
    obtain ⟨hi, _, hiq, hia, hiac⟩ := hD i
    obtain ⟨hj, hjZ, hjq, hja, hjac⟩ := hD j
    have hn : (i.val.1, i.val.2) ≠ (j.val.1, j.val.2) := by
      intro h
      apply hij
      apply Subtype.ext
      exact Sigma.ext (congrArg Prod.fst h) (heq_of_eq (congrArg Prod.snd h))
    exact twisted_farey_local_spacing hi hj hjZ hia hja hiac hjac hiq hjq hn m
  have hb : (∑ k : Fin M, ‖b k‖ ^ 2) = (A.card : ℝ) := by
    have heq (k : Fin M) : ‖b k‖ ^ 2 = if k.val ∈ A then (1 : ℝ) else 0 := by
      dsimp [b]
      split <;> simp
    simp_rw [heq]
    rw [sum_range_indicator M A hA (fun _ => (1 : ℝ))]
    simp
  have hS' := hS (↥T) x δ M b hδ hδmax hsep
  rw [hb] at hS'
  have hsum (i : ↥T) :
      (∑ k, b k * localSievePhase ((k.val : ℝ) * x i)) =
        ∑ k ∈ A, fareyRoot i.val.1 ^ (q * k * i.val.2) := by
    dsimp only [x, b]
    simp_rw [farey_root_phase, ite_mul, one_mul, zero_mul]
    exact sum_range_indicator M A hA (fun k => fareyRoot i.val.1 ^ (q * k * i.val.2))
  have hden (i : ↥T) : (M : ℝ) + (3 / 2 : ℝ) / δ i = (M : ℝ) + (3 / 2 : ℝ) * i.val.1 * Z := by
    dsimp [δ]
    rw [div_div_eq_mul_div, div_one]
    ring
  simp_rw [hsum, hden] at hS'
  let F (i : Σ _ : ℕ, ℕ) : ℝ :=
    ‖∑ k ∈ A, fareyRoot i.1 ^ (q * k * i.2)‖ ^ 2 /
      ((M : ℝ) + (3 / 2 : ℝ) * (i.1 : ℝ) * Z)
  change (∑ i : ↥T, F i.val) ≤ (A.card : ℝ) at hS'
  rw [Finset.sum_coe_sort T F] at hS'
  dsimp only [T] at hS'
  rw [Finset.sum_sigma D R] at hS'
  simpa only [F, R, fareyProgressionEnergy, Finset.sum_div] using hS'

/-- The locked constant two follows from the small-radius weighted large sieve. -/
theorem b29_of_small_radius_sieve (hS : SmallRadiusAdditiveSieve) : SharpBounds.target_pred 2 :=
  b29_of_local_farey_energy (farey_energy_of_small_radius_sieve hS)

#print axioms twisted_farey_local_spacing
#print axioms farey_energy_of_small_radius_sieve
#print axioms b29_of_small_radius_sieve

end ModeFiveSelberg
end

section

open Finset

namespace ModeFiveSelberg

noncomputable def realCosecant (t : ℝ) : ℝ := (Real.sin (Real.pi * t))⁻¹

/-- Montgomery–Vaughan's weighted cosecant inequality in the small-radius
regime needed for the prime progression sieve. -/
def SmallRadiusCosecantHilbert : Prop :=
  ∀ (ι : Type) [Fintype ι] (x δ : ι → ℝ) (b : ι → ℂ),
    (∀ i, 0 < δ i) → (∀ i, δ i ≤ 1 / 360) → HasLocalCircleSpacing x δ →
    ‖∑ i, ∑ j, b i * star (b j) * (realCosecant (x i - x j) : ℂ)‖ ≤
      (3 / 2 : ℝ) * ∑ i, ‖b i‖ ^ 2 / δ i

private theorem phase_exp (t : ℝ) :
    localSievePhase t = Complex.exp (((2 * Real.pi * t : ℝ) : ℂ) * Complex.I) := by
  unfold localSievePhase
  congr 1
  push_cast
  ring

private theorem phase_zero : localSievePhase 0 = 1 := by simp [localSievePhase]

private theorem phase_add (s t : ℝ) :
    localSievePhase (s + t) = localSievePhase s * localSievePhase t := by
  unfold localSievePhase
  rw [Complex.ofReal_add, add_mul, Complex.exp_add]

theorem phase_norm (t : ℝ) : ‖localSievePhase t‖ = 1 := by
  rw [phase_exp, Complex.norm_exp_ofReal_mul_I]

theorem phase_star (t : ℝ) : star (localSievePhase t) = localSievePhase (-t) := by
  rw [phase_exp, phase_exp, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, Complex.ofReal_neg, neg_mul]

private theorem phase_sub (s t : ℝ) :
    localSievePhase s * star (localSievePhase t) = localSievePhase (s - t) := by
  rw [phase_star, ← phase_add, sub_eq_add_neg]

private theorem phase_sin (t : ℝ) :
    localSievePhase (t / 2) - localSievePhase (-(t / 2)) =
      (2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ) := by
  rw [phase_exp, phase_exp, Complex.exp_ofReal_mul_I, Complex.exp_ofReal_mul_I]
  rw [show 2 * Real.pi * (t / 2) = Real.pi * t by ring,
    show 2 * Real.pi * -(t / 2) = -(Real.pi * t) by ring]
  simp only [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

private theorem phase_geom_mul (M : ℕ) (t : ℝ) :
    ((2 : ℂ) * Complex.I * (Real.sin (Real.pi * t) : ℂ)) *
        (∑ k ∈ range M, localSievePhase ((k : ℝ) * t)) =
      localSievePhase (((M : ℝ) - 1 / 2) * t) - localSievePhase (-(t / 2)) := by
  induction M with
  | zero =>
    simp only [range_zero, sum_empty, mul_zero, Nat.cast_zero, zero_sub]
    rw [show -(1 / 2 : ℝ) * t = -(t / 2) by ring, sub_self]
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih, ← phase_sin, sub_mul (localSievePhase (t / 2)) (localSievePhase (-(t / 2))), ← phase_add, ← phase_add, Nat.cast_add, Nat.cast_one]
    rw [show t / 2 + (M : ℝ) * t = ((M : ℝ) + 1 - 1 / 2) * t by ring,
      show -(t / 2) + (M : ℝ) * t = ((M : ℝ) - 1 / 2) * t by ring]
    ring

private theorem phase_pair_geom (M : ℕ) (t : ℝ) (ht : Real.sin (Real.pi * t) ≠ 0) :
    (∑ k ∈ range M, localSievePhase ((k : ℝ) * t)) =
      ((2 : ℂ) * Complex.I)⁻¹ *
        (localSievePhase (((M : ℝ) - 1 / 2) * t) - localSievePhase (-(t / 2))) *
        (realCosecant t : ℂ) := by
  have hs : (Real.sin (Real.pi * t) : ℂ) ≠ 0 := by exact_mod_cast ht
  have hI : (2 : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero
  apply mul_left_cancel₀ (mul_ne_zero hI hs)
  rw [phase_geom_mul, realCosecant, Complex.ofReal_inv]
  symm
  calc
    _ = (((2 : ℂ) * Complex.I) * ((2 : ℂ) * Complex.I)⁻¹) *
        ((Real.sin (Real.pi * t) : ℂ) * (Real.sin (Real.pi * t) : ℂ)⁻¹) *
        (localSievePhase (((M : ℝ) - 1 / 2) * t) - localSievePhase (-(t / 2))) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hI, mul_inv_cancel₀ hs, one_mul, one_mul]

private theorem sine_nonzero_of_local_spacing {ι : Type} (x δ : ι → ℝ)
    (hδ : ∀ i, 0 < δ i) (hsep : HasLocalCircleSpacing x δ)
    {i j : ι} (hij : i ≠ j) : Real.sin (Real.pi * (x i - x j)) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  have heq : x i - x j = k := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    simpa only [mul_comm] using hk.symm
  have hh := hsep hij k
  rw [heq, sub_self, abs_zero] at hh
  exact (not_le_of_gt (hδ i)) hh

private theorem norm_sq_sum_mul_star {ι : Type} [Fintype ι] (f : ι → ℂ) :
    ((‖∑ i, f i‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, f i * star (f j) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj']
  simp only [← Complex.star_def, star_sum, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private theorem phase_gram {ι : Type} [Fintype ι] (x : ι → ℝ) (b : ι → ℂ) (M : ℕ) :
    ((∑ k ∈ range M, ‖∑ i, b i * localSievePhase ((k : ℝ) * x i)‖ ^ 2 : ℝ) : ℂ) =
      ∑ i, ∑ j, b i * star (b j) *
        ∑ k ∈ range M, localSievePhase ((k : ℝ) * (x i - x j)) := by
  simp only [Complex.ofReal_sum, norm_sq_sum_mul_star]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [star_mul, mul_sub, ← phase_sub]
  ring

private noncomputable def twistEnergy {ι : Type} [Fintype ι]
    (x : ι → ℝ) (b : ι → ℂ) (s : ℝ) : ℂ :=
  ∑ i, ∑ j, b i * star (b j) * localSievePhase (s * (x i - x j)) *
    (realCosecant (x i - x j) : ℂ)

private theorem twist_energy_bound (hh : SmallRadiusCosecantHilbert)
    {ι : Type} [Fintype ι] (x δ : ι → ℝ) (b : ι → ℂ) (s : ℝ)
    (hδ : ∀ i, 0 < δ i) (hδmax : ∀ i, δ i ≤ 1 / 360)
    (hsep : HasLocalCircleSpacing x δ) :
    ‖twistEnergy x b s‖ ≤ (3 / 2 : ℝ) * ∑ i, ‖b i‖ ^ 2 / δ i := by
  let a (i : ι) := b i * localSievePhase (s * x i)
  have h : twistEnergy x b s =
      ∑ i, ∑ j, a i * star (a j) * (realCosecant (x i - x j) : ℂ) := by
    unfold twistEnergy
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    simp only [a, star_mul]
    rw [mul_sub, ← phase_sub]
    ring
  rw [h]
  simpa only [a, norm_mul, phase_norm, mul_one] using hh ι x δ a hδ hδmax hsep

private theorem phase_dual_identity {ι : Type} [Fintype ι] (x δ : ι → ℝ) (b : ι → ℂ) (M : ℕ)
    (hδ : ∀ i, 0 < δ i) (hsep : HasLocalCircleSpacing x δ) :
    ((∑ k ∈ range M, ‖∑ i, b i * localSievePhase ((k : ℝ) * x i)‖ ^ 2 : ℝ) : ℂ) =
      ((M : ℝ) * ∑ i, ‖b i‖ ^ 2 : ℝ) +
        ((2 : ℂ) * Complex.I)⁻¹ * (twistEnergy x b ((M : ℝ) - 1 / 2) - twistEnergy x b (-1 / 2)) := by
  classical
  rw [phase_gram]
  have hs (i j : ι) : b i * star (b j) *
        (∑ k ∈ range M, localSievePhase ((k : ℝ) * (x i - x j))) =
      (if i = j then (M : ℂ) * ((‖b i‖ ^ 2 : ℝ) : ℂ) else 0) +
        ((2 : ℂ) * Complex.I)⁻¹ *
          (b i * star (b j) * localSievePhase (((M : ℝ) - 1 / 2) * (x i - x j)) *
              (realCosecant (x i - x j) : ℂ) -
            b i * star (b j) * localSievePhase ((-1 / 2) * (x i - x j)) *
              (realCosecant (x i - x j) : ℂ)) := by
    by_cases hij : i = j
    · subst j
      simp only [sub_self, mul_zero, phase_zero, sum_const, card_range,
        nsmul_eq_mul, mul_one, ite_true, add_zero]
      rw [Complex.star_def, Complex.mul_conj']
      push_cast
      ring
    · rw [phase_pair_geom M _ (sine_nonzero_of_local_spacing x δ hδ hsep hij), ite_eq_right hij,
        show -((x i - x j) / 2) = (-1 / 2) * (x i - x j) by ring]
      ring
  simp_rw [hs]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_eq_left trivial, ← Finset.mul_sum,
    Complex.ofReal_sum, Complex.ofReal_natCast, Complex.ofReal_mul, twistEnergy]

/-- The weighted Hilbert inequality implies the dual weighted additive-sieve estimate. -/
theorem local_dual_energy_of_cosecant (hh : SmallRadiusCosecantHilbert)
    {ι : Type} [Fintype ι] (x δ : ι → ℝ) (b : ι → ℂ) (M : ℕ)
    (hδ : ∀ i, 0 < δ i) (hδmax : ∀ i, δ i ≤ 1 / 360) (hsep : HasLocalCircleSpacing x δ) :
    (∑ k ∈ range M, ‖∑ i, b i * localSievePhase ((k : ℝ) * x i)‖ ^ 2) ≤
      ∑ i, ((M : ℝ) + (3 / 2 : ℝ) / δ i) * ‖b i‖ ^ 2 := by
  let E : ℝ := ∑ k ∈ range M, ‖∑ i, b i * localSievePhase ((k : ℝ) * x i)‖ ^ 2
  let D : ℝ := (M : ℝ) * ∑ i, ‖b i‖ ^ 2
  let K : ℝ := (3 / 2 : ℝ) * ∑ i, ‖b i‖ ^ 2 / δ i
  let a := twistEnergy x b ((M : ℝ) - 1 / 2)
  let c := twistEnergy x b (-1 / 2)
  have ha : ‖a‖ ≤ K := twist_energy_bound hh x δ b _ hδ hδmax hsep
  have hc : ‖c‖ ≤ K := twist_energy_bound hh x δ b _ hδ hδmax hsep
  have hE : 0 ≤ E := by unfold E; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hid : (E : ℂ) = (D : ℂ) + ((2 : ℂ) * Complex.I)⁻¹ * (a - c) :=
    phase_dual_identity x δ b M hδ hsep
  have hnorm := norm_add_le (D : ℂ) (((2 : ℂ) * Complex.I)⁻¹ * (a - c))
  rw [← hid, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg hE, abs_of_nonneg hD, norm_mul, norm_inv, norm_mul, Complex.norm_ofNat,
    Complex.norm_I, mul_one] at hnorm
  have hEc : E ≤ D + K := by linarith [norm_sub_le a c]
  have hrhs : (∑ i, ((M : ℝ) + (3 / 2 : ℝ) / δ i) * ‖b i‖ ^ 2) = D + K := by
    unfold D K
    simp_rw [add_mul, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hrhs]
  exact hEc

#print axioms local_dual_energy_of_cosecant

end ModeFiveSelberg
end

section

open Finset

namespace ModeFiveSelberg

/-- The weighted cosecant estimate gives the additive sieve by a finite
Cauchy–Schwarz calculation. -/
theorem small_radius_sieve_of_cosecant (hh : SmallRadiusCosecantHilbert) :
    SmallRadiusAdditiveSieve := by
  intro ι hι x δ M c hδ hδmax hsep
  let S (i : ι) : ℂ := ∑ k, c k * localSievePhase ((k.val : ℝ) * x i)
  let W (i : ι) : ℝ := (M : ℝ) + (3 / 2 : ℝ) / δ i
  let E : ℝ := ∑ i, ‖S i‖ ^ 2 / W i
  let b (i : ι) : ℂ := star (S i) / (W i : ℂ)
  let Y (k : ℕ) : ℂ := ∑ i, b i * localSievePhase ((k : ℝ) * x i)
  have hW (i : ι) : 0 < W i := by
    exact add_pos_of_nonneg_of_pos (by positivity) (div_pos (by norm_num) (hδ i))
  have hE : 0 ≤ E := Finset.sum_nonneg (fun i _ => div_nonneg (sq_nonneg _) (hW i).le)
  have hweight (i : ι) : W i * ‖b i‖ ^ 2 = ‖S i‖ ^ 2 / W i := by
    rw [show b i = star (S i) / (W i : ℂ) from rfl, norm_div, norm_star, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hW i)]
    field_simp [(hW i).ne']
  have hdual : (∑ k : Fin M, ‖Y k.val‖ ^ 2) ≤ E := by
    rw [Fin.sum_univ_eq_sum_range (fun k => ‖Y k‖ ^ 2)]
    have h := local_dual_energy_of_cosecant hh x δ b M hδ hδmax hsep
    change (∑ k ∈ range M, ‖Y k‖ ^ 2) ≤ ∑ i, W i * ‖b i‖ ^ 2 at h
    simpa only [hweight, E] using h
  have hdot : (E : ℂ) = ∑ k : Fin M, c k * Y k.val := by
    unfold Y
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    unfold E
    push_cast
    apply Finset.sum_congr rfl
    intro i _
    rw [← Complex.mul_conj', ← Complex.star_def]
    rw [show S i * star (S i) / (W i : ℂ) = b i * S i by unfold b; ring]
    unfold S
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hnorm : E ≤ ∑ k : Fin M, ‖c k‖ * ‖Y k.val‖ := by
    have h := norm_sum_le (Finset.univ : Finset (Fin M)) (fun k => c k * Y k.val)
    simpa only [← hdot, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hE, norm_mul] using h
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin M))
    (fun k => ‖c k‖) (fun k => ‖Y k.val‖)
  have hsq : E ^ 2 ≤ (∑ k, ‖c k‖ ^ 2) * E :=
    ((pow_le_pow_left₀ hE hnorm 2).trans hcs).trans
      (mul_le_mul_of_nonneg_left hdual (by positivity))
  change E ≤ ∑ k, ‖c k‖ ^ 2
  by_cases he0 : E = 0
  · rw [he0]
    positivity
  · have heP : 0 < E := lt_of_le_of_ne hE (Ne.symm he0)
    apply le_of_mul_le_mul_left (a := E) _ heP
    simpa only [pow_two, mul_comm] using hsq

/-- The only analytic input still required is the weighted cosecant
inequality for local radii at most 1/360. -/
theorem b29_of_small_radius_cosecant (hh : SmallRadiusCosecantHilbert) : SharpBounds.target_pred 2 :=
  b29_of_small_radius_sieve (small_radius_sieve_of_cosecant hh)

#print axioms small_radius_sieve_of_cosecant
#print axioms b29_of_small_radius_cosecant

end ModeFiveSelberg
end

section

open Set MeasureTheory
open scoped Interval

namespace ModeFiveSelberg

noncomputable def localCot (x : ℝ) : ℝ := Real.cos x / Real.sin x

noncomputable def localCscSq (x : ℝ) : ℝ := (Real.sin x ^ 2)⁻¹

private theorem localCscSq_eq_one_add_cot_sq (x : ℝ) (hx : Real.sin x ≠ 0) :
    localCscSq x = 1 + (localCot x) ^ 2 := by
  unfold localCot localCscSq
  field_simp [hx]
  nlinarith [Real.sin_sq_add_cos_sq x]

/-- A real partial fraction decomposition for the two-centre cosecant kernel. -/
theorem localCscSq_product (x y : ℝ) (hx : Real.sin x ≠ 0)
    (hy : Real.sin y ≠ 0) (hd : Real.sin (x - y) ≠ 0) :
    localCscSq x * localCscSq y =
      localCscSq (x - y) *
        (localCscSq x + localCscSq y + 2 * localCot (x - y) * (localCot x - localCot y)) := by
  have hcot : 1 + localCot x * localCot y =
      localCot (x - y) * (localCot y - localCot x) := by
    unfold localCot
    rw [Real.sin_sub, Real.cos_sub] at *
    field_simp [hx, hy, hd]
    ring
  rw [localCscSq_eq_one_add_cot_sq x hx, localCscSq_eq_one_add_cot_sq y hy,
    localCscSq_eq_one_add_cot_sq (x - y) hd]
  calc
    _ = (localCot y - localCot x) ^ 2 + (1 + localCot x * localCot y) ^ 2 := by ring
    _ = _ := by
      have hdiff : (localCot y - localCot x) ^ 2 =
          (1 + localCot x ^ 2) + (1 + localCot y ^ 2) - 2 * (1 + localCot x * localCot y) := by ring
      conv_lhs => rw [hcot]
      conv_rhs =>
        congr
        · skip
        · rw [← neg_sub (localCot y) (localCot x)]
      nlinarith only [congrArg (fun u : ℝ => 2 * u) hcot,
        congrArg (fun u : ℝ => 2 * (1 + localCot (x - y) ^ 2) * u) hcot]

/-- The symmetric arc centred at a point in the first semicircle contributes
a nonnegative logarithmic difference. -/
theorem symmetric_log_sine_nonneg (u v : ℝ) (hv : 0 ≤ v) (hvu : v < u)
    (hu : u ≤ Real.pi / 2) :
    0 ≤ Real.log (Real.sin (u + v)) - Real.log (Real.sin (u - v)) := by
  have hpos₁ : 0 < Real.sin (u + v) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hpos₂ : 0 < Real.sin (u - v) := Real.sin_pos_of_pos_of_lt_pi (by linarith)
    (by linarith [Real.pi_pos])
  have hsq : Real.sin (u + v) ^ 2 - Real.sin (u - v) ^ 2 =
      Real.sin (2 * u) * Real.sin (2 * v) := by
    rw [Real.sin_add, Real.sin_sub, Real.sin_two_mul, Real.sin_two_mul]
    ring
  have hnonneg : 0 ≤ Real.sin (2 * u) * Real.sin (2 * v) :=
    mul_nonneg (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
      (Real.sin_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩)
  have hsin : Real.sin (u - v) ≤ Real.sin (u + v) := by
    by_contra! h
    have hh := pow_lt_pow_left₀ h hpos₁.le (by norm_num : 2 ≠ 0)
    linarith
  exact sub_nonneg.mpr (Real.log_le_log hpos₂ hsin)

private theorem integral_localCot {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ x ∈ Icc a b, Real.sin x ≠ 0) :
    (∫ x in a..b, localCot x) = Real.log (Real.sin b) - Real.log (Real.sin a) := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [uIcc_of_le hab] at hx
    have h := (Real.hasDerivAt_log (hs x hx)).comp x (Real.hasDerivAt_sin x)
    simpa [Function.comp_def, localCot, div_eq_mul_inv, mul_comm] using h
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    exact Real.continuous_cos.continuousOn.div Real.continuous_sin.continuousOn hs

private theorem integral_localCscSq {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ x ∈ Icc a b, Real.sin x ≠ 0) :
    (∫ x in a..b, localCscSq x) = localCot a - localCot b := by
  have heq : (∫ x in a..b, localCscSq x) = - localCot b - (- localCot a) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro x hx
      rw [uIcc_of_le hab] at hx
      have h := ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) (hs x hx)).neg
      change HasDerivAt (fun y : ℝ => -localCot y) _ x at h
      convert h using 1
      unfold localCscSq
      field_simp [hs x hx]
      nlinarith [Real.sin_sq_add_cos_sq x]
    · apply ContinuousOn.intervalIntegrable
      rw [uIcc_of_le hab]
      apply (Real.continuous_sin.continuousOn.pow 2).inv₀
      intro x hx
      exact pow_ne_zero _ (hs x hx)
  rw [heq]
  ring

/-- The positive cross-arc cotangent integral on a half-circle. -/
theorem symmetric_arc_cot_nonneg (u v : ℝ) (hv : 0 ≤ v) (hvu : v < u)
    (hu : u ≤ Real.pi / 2) : 0 ≤ ∫ x in (u - v)..(u + v), localCot x := by
  rw [integral_localCot (by linarith)]
  · exact symmetric_log_sine_nonneg u v hv hvu hu
  · intro x hx
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1])
      (by linarith [hx.2])).ne'

#print axioms localCscSq_product
#print axioms symmetric_arc_cot_nonneg

private theorem localCot_neg (x : ℝ) : localCot (-x) = -localCot x := by
  simp [localCot, Real.sin_neg, Real.cos_neg, div_neg]

private theorem localCot_pi_sub (x : ℝ) : localCot (Real.pi - x) = -localCot x := by
  simp [localCot, Real.sin_pi_sub, Real.cos_pi_sub, neg_div]

private theorem localCot_le_inv {x : ℝ} (hx : 0 < x) (hπ : x < Real.pi / 2) :
    localCot x ≤ x⁻¹ := by
  have hc := Real.cos_pos_of_mem_Ioo (show x ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) from
    ⟨by linarith [Real.pi_pos], hπ⟩)
  have hs := Real.sin_pos_of_pos_of_lt_pi hx (by linarith [Real.pi_pos])
  have h := Real.le_tan hx.le hπ
  rw [Real.tan_eq_sin_div_cos, le_div_iff₀ hc] at h
  unfold localCot
  rw [← one_div, div_le_div_iff₀ hs hx]
  linarith

private theorem localCot_antitone_aux {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y < Real.pi) : localCot y ≤ localCot x := by
  have hsin := Real.sin_nonneg_of_mem_Icc (show y - x ∈ Icc 0 Real.pi from
    ⟨by linarith, by linarith⟩)
  rw [Real.sin_sub] at hsin
  unfold localCot
  exact (div_le_div_iff₀ (Real.sin_pos_of_pos_of_lt_pi (hx.trans_le hxy) hy)
    (Real.sin_pos_of_pos_of_lt_pi hx (hxy.trans_lt hy))).2 (by linarith)

private theorem hasDerivAt_logSin {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt (fun y : ℝ => Real.log (Real.sin y)) (localCot x) x := by
  simpa only [Function.comp_def, localCot, div_eq_mul_inv, mul_comm] using
    (Real.hasDerivAt_log hx).comp x (Real.hasDerivAt_sin x)

private theorem hasDerivAt_negCot {x : ℝ} (hx : Real.sin x ≠ 0) :
    HasDerivAt (fun y : ℝ => -localCot y) (localCscSq x) x := by
  have h := ((Real.hasDerivAt_cos x).div (Real.hasDerivAt_sin x) hx).neg
  change HasDerivAt (fun y : ℝ => -localCot y) _ x at h
  convert h using 1
  unfold localCscSq
  field_simp [hx]
  nlinarith [Real.sin_sq_add_cos_sq x]

private noncomputable def crossLog (α x : ℝ) :=
  Real.log (Real.sin x) - Real.log (Real.sin (x - α))

private noncomputable def cosecantPrimitive (α x : ℝ) :=
  localCscSq α * (-localCot x - localCot (x - α) + 2 * localCot α * crossLog α x)

private theorem integral_localCscSq_product (α a b : ℝ) (hα : Real.sin α ≠ 0) (hab : a ≤ b)
    (hs : ∀ x ∈ Icc a b, Real.sin x ≠ 0 ∧ Real.sin (x - α) ≠ 0) :
    (∫ x in a..b, localCscSq x * localCscSq (x - α)) =
      cosecantPrimitive α b - cosecantPrimitive α a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [uIcc_of_le hab] at hx
    obtain ⟨hx1, hx2⟩ := hs x hx
    have hshift := (hasDerivAt_id x).sub_const α
    have hc0 := hasDerivAt_negCot hx1
    have hc1 := (hasDerivAt_negCot hx2).comp x hshift
    have hl0 := hasDerivAt_logSin hx1
    have hl1 := (hasDerivAt_logSin hx2).comp x hshift
    have h := ((hc0.add hc1).add ((hl0.sub hl1).const_mul (2 * localCot α))).const_mul
      (localCscSq α)
    have hf : (fun t : ℝ => localCscSq α *
        ((-localCot t + -localCot (t - α)) + 2 * localCot α *
          (Real.log (Real.sin t) - Real.log (Real.sin (t - α))))) = cosecantPrimitive α := by
      ext t
      simp [cosecantPrimitive, crossLog, sub_eq_add_neg]
    change HasDerivAt (fun t : ℝ => localCscSq α *
        ((-localCot t + -localCot (t - α)) + 2 * localCot α *
          (Real.log (Real.sin t) - Real.log (Real.sin (t - α))))) _ x at h
    rw [hf] at h
    convert h using 1
    simp only [mul_one]
    have heq := localCscSq_product x (x - α) hx1 hx2 (by simpa using hα)
    simpa using heq
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    unfold localCscSq
    apply ContinuousOn.mul
    · apply (Real.continuous_sin.continuousOn.pow 2).inv₀
      exact fun x hx => pow_ne_zero _ (hs x hx).1
    · apply (((Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn).pow 2).inv₀
      exact fun x hx => pow_ne_zero _ (hs x hx).2

/-- Two-pole integral estimate for Montgomery–Vaughan's weighted cosecant bound,
proved using a real primitive on the complement of the two excluded arcs. -/
theorem two_arc_cosecant_integral_le (α u v : ℝ)
    (hα : α ≤ Real.pi / 2) (hu : 0 < u) (hv : 0 < v) (huv : u + v ≤ α) :
    (∫ x in u..(α - v), localCscSq x * localCscSq (x - α)) +
      (∫ x in (α + v)..(Real.pi - u), localCscSq x * localCscSq (x - α)) ≤
        2 * (u⁻¹ + v⁻¹) * localCscSq α := by
  have hpi := Real.pi_pos
  have hα0 : 0 < α := by linarith
  have hsα : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)).ne'
  have h₁ := integral_localCscSq_product α u (α - v) hsα (by linarith) (by
    intro x hx
    refine ⟨(Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne', ?_⟩
    rw [show x - α = -(α - x) by ring, Real.sin_neg]
    exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.2])
      (by linarith [hx.1])).ne')
  have h₂ := integral_localCscSq_product α (α + v) (Real.pi - u) hsα (by linarith) (by
    intro x hx
    exact ⟨(Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne',
      (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne'⟩)
  rw [h₁, h₂]
  have hco : 0 ≤ localCot α :=
    div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα⟩)
      (Real.sin_nonneg_of_mem_Icc ⟨hα0.le, by linarith⟩)
  have hf₁ : Real.log (Real.sin (α - u)) ≤ Real.log (Real.sin (α + u)) :=
    sub_nonneg.mp (symmetric_log_sine_nonneg α u hu.le (by linarith) hα)
  have hf₂ : Real.log (Real.sin (α - v)) ≤ Real.log (Real.sin (α + v)) :=
    sub_nonneg.mp (symmetric_log_sine_nonneg α v hv.le (by linarith) hα)
  have hct₁ : localCot (α + u) ≤ localCot (α - u) :=
    localCot_antitone_aux (by linarith) (by linarith) (by linarith)
  have hct₂ : localCot (α + v) ≤ localCot (α - v) :=
    localCot_antitone_aux (by linarith) (by linarith) (by linarith)
  have hcu := localCot_le_inv hu (by linarith)
  have hcv := localCot_le_inv hv (by linarith)
  unfold cosecantPrimitive crossLog
  rw [show α - v - α = -v by ring, show u - α = -(α - u) by ring,
    show Real.pi - u - α = Real.pi - (α + u) by ring, show α + v - α = v by ring]
  simp only [localCot_neg, localCot_pi_sub, Real.sin_neg, Real.sin_pi_sub, Real.log_neg_eq_log]
  have hab : 0 ≤ localCscSq α := by unfold localCscSq; positivity
  have hlogs : localCscSq α * (2 * localCot α) *
      ((Real.log (Real.sin (α + u)) - Real.log (Real.sin (α - u))) +
        (Real.log (Real.sin (α + v)) - Real.log (Real.sin (α - v)))) ≥ 0 :=
    mul_nonneg (mul_nonneg hab (by positivity)) (by linarith)
  nlinarith only [hlogs, mul_nonneg hab (sub_nonneg.mpr hct₁),
    mul_nonneg hab (sub_nonneg.mpr hct₂), mul_nonneg hab (sub_nonneg.mpr hcu),
    mul_nonneg hab (sub_nonneg.mpr hcv)]

#print axioms two_arc_cosecant_integral_le


/-- The square cosecant integral over a period with one arc removed. -/
theorem single_arc_cosecant_square_le (u : ℝ) (hu : 0 < u) (hπ : u < Real.pi / 2) :
    (∫ x in u..(Real.pi - u), localCscSq x) ≤ 2 / u := by
  have h := integral_localCscSq (a := u) (b := Real.pi - u) (by linarith) (by
    intro x hx
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne')
  rw [h, localCot_pi_sub, div_eq_mul_inv]
  linarith [localCot_le_inv hu hπ]

private noncomputable def cosecantFourthPrimitive (x : ℝ) :=
  -localCot x + (-localCot x) ^ 3 / 3

private theorem integral_localCscFourth {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ x ∈ Icc a b, Real.sin x ≠ 0) :
    (∫ x in a..b, localCscSq x ^ 2) =
      cosecantFourthPrimitive b - cosecantFourthPrimitive a := by
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt
  · intro x hx
    rw [uIcc_of_le hab] at hx
    have h := hasDerivAt_negCot (hs x hx)
    have h' := h.add ((h.pow 3).div_const 3)
    change HasDerivAt cosecantFourthPrimitive _ x at h'
    convert h' using 1
    have hc := localCscSq_eq_one_add_cot_sq x (hs x hx)
    calc
      _ = localCscSq x * (1 + localCot x ^ 2) := by rw [← hc, pow_two]
      _ = _ := by norm_num; ring
  · apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le hab]
    unfold localCscSq
    apply ContinuousOn.pow
    exact (Real.continuous_sin.continuousOn.pow 2).inv₀
      (fun x hx => pow_ne_zero _ (hs x hx))

/-- A loose fourth-power bound sufficient for local radii at most 1/360.
This avoids separate estimates for the closest neighbouring points. -/
theorem single_arc_cosecant_fourth_le (u : ℝ) (hu : 0 < u) (hu' : u ≤ 1 / 5) :
    (∫ x in u..(Real.pi - u), localCscSq x ^ 2) ≤ (3 / 4 : ℝ) / u ^ 3 := by
  have hπ : u < Real.pi / 2 := by linarith [Real.pi_gt_three]
  have h := integral_localCscFourth (a := u) (b := Real.pi - u) (by linarith) (by
    intro x hx
    exact (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])).ne')
  have hc0 : 0 ≤ localCot u :=
    div_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hπ.le⟩)
      (Real.sin_nonneg_of_mem_Icc ⟨hu.le, by linarith [Real.pi_pos]⟩)
  have hc := localCot_le_inv hu hπ
  have hc3 := pow_le_pow_left₀ hc0 hc 3
  rw [h]
  unfold cosecantFourthPrimitive
  rw [localCot_pi_sub]
  calc
    _ ≤ 2 * u⁻¹ + 2 * (u⁻¹) ^ 3 / 3 := by
      rw [show - -localCot u = localCot u by ring, show (-localCot u) ^ 3 = -(localCot u ^ 3) by ring]
      linarith
    _ = (2 * u ^ 2 + 2 / 3) / u ^ 3 := by
      field_simp [hu.ne']
    _ ≤ _ := by
      have hu2 := pow_le_pow_left₀ hu.le hu' 2
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

#print axioms single_arc_cosecant_square_le
#print axioms single_arc_cosecant_fourth_le


end ModeFiveSelberg
end

section

open Set MeasureTheory Finset
open scoped Interval

namespace ModeFiveSelberg

private theorem localCscSq_sq_le_pair (x t : ℝ)
    (hx : 0 < Real.sin (x + t) * Real.sin (x - t)) :
    localCscSq x ^ 2 ≤ localCscSq (x + t) * localCscSq (x - t) := by
  have hid : Real.sin (x + t) * Real.sin (x - t) = Real.sin x ^ 2 - Real.sin t ^ 2 := by
    rw [Real.sin_add, Real.sin_sub]
    nlinarith only [congrArg (fun u : ℝ => (Real.sin x) ^ 2 * u) (Real.sin_sq_add_cos_sq t),
      congrArg (fun u : ℝ => (Real.sin t) ^ 2 * u) (Real.sin_sq_add_cos_sq x)]
  have hb : Real.sin (x + t) * Real.sin (x - t) ≤ Real.sin x ^ 2 := by
    rw [hid]
    exact sub_le_self _ (sq_nonneg _)
  unfold localCscSq
  rw [← mul_inv, ← mul_pow, inv_pow]
  exact inv_anti₀ (sq_pos_of_pos hx) (pow_le_pow_left₀ hx.le hb 2)

noncomputable def pairCsc (α x : ℝ) : ℝ :=
  localCscSq x * localCscSq (x - α)

private theorem localCscSq_nonneg (x : ℝ) : 0 ≤ localCscSq x := by
  unfold localCscSq
  positivity

private theorem pairCsc_nonneg (α x : ℝ) : 0 ≤ pairCsc α x :=
  mul_nonneg (localCscSq_nonneg _) (localCscSq_nonneg _)

private theorem pairCsc_reflection (α x t : ℝ)
    (hx : 0 < Real.sin (x + t) * Real.sin (x - t))
    (hy : 0 < Real.sin (x + t - α) * Real.sin (x - t - α)) :
    2 * pairCsc α x ≤ pairCsc α (x + t) + pairCsc α (x - t) := by
  have h₁ := localCscSq_sq_le_pair x t hx
  have hy' : 0 < Real.sin (x - α + t) * Real.sin (x - α - t) := by
    rwa [show x - α + t = x + t - α by ring, show x - α - t = x - t - α by ring]
  have h₂ := localCscSq_sq_le_pair (x - α) t hy'
  rw [show x - α + t = x + t - α by ring, show x - α - t = x - t - α by ring] at h₂
  have hsq : (pairCsc α x) ^ 2 ≤ pairCsc α (x + t) * pairCsc α (x - t) := calc
    _ = localCscSq x ^ 2 * localCscSq (x - α) ^ 2 := by unfold pairCsc; ring
    _ ≤ (localCscSq (x + t) * localCscSq (x - t)) *
        (localCscSq (x + t - α) * localCscSq (x - t - α)) :=
      mul_le_mul h₁ h₂ (sq_nonneg _) (mul_nonneg (localCscSq_nonneg _) (localCscSq_nonneg _))
    _ = _ := by unfold pairCsc; ring
  apply (sq_le_sq₀ (mul_nonneg (by norm_num) (pairCsc_nonneg α x))
    (add_nonneg (pairCsc_nonneg α _) (pairCsc_nonneg α _))).mp
  nlinarith only [hsq, sq_nonneg (pairCsc α (x + t) - pairCsc α (x - t))]

private theorem integral_ge_midpoint_of_reflection (f : ℝ → ℝ) (c r : ℝ) (hr : 0 ≤ r)
    (hf : ContinuousOn f (Icc (c - r) (c + r)))
    (havg : ∀ t ∈ Icc 0 r, 2 * f c ≤ f (c + t) + f (c - t)) :
    (2 * r) * f c ≤ ∫ x in (c - r)..(c + r), f x := by
  have hfp : ContinuousOn (fun t : ℝ => f (c + t)) (Icc 0 r) :=
    hf.comp (continuous_const.add continuous_id).continuousOn (fun t ht =>
      ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hfm : ContinuousOn (fun t : ℝ => f (c - t)) (Icc 0 r) :=
    hf.comp (continuous_const.sub continuous_id).continuousOn (fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hp := hfp.intervalIntegrable_of_Icc (μ := volume) hr
  have hm := hfm.intervalIntegrable_of_Icc (μ := volume) hr
  have hh := intervalIntegral.integral_mono_on (μ := volume) hr intervalIntegrable_const (hp.add hm) havg
  rw [intervalIntegral.integral_add hp hm, intervalIntegral.integral_comp_add_left,
    intervalIntegral.integral_comp_sub_left, add_zero, sub_zero] at hh
  have hl : IntervalIntegrable f volume (c - r) c := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
    exact hf.mono (fun x hx => ⟨hx.1, by linarith [hx.2]⟩)
  have hright : IntervalIntegrable f volume c (c + r) := by
    apply ContinuousOn.intervalIntegrable_of_Icc (by linarith)
    exact hf.mono (fun x hx => ⟨by linarith [hx.1], hx.2⟩)
  rw [add_comm, intervalIntegral.integral_add_adjacent_intervals hl hright] at hh
  simpa only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_left_comm,
    mul_assoc] using hh

private theorem sum_midpoints_le_integral {ι : Type} (T : Finset ι) (f : ℝ → ℝ)
    (a b : ℝ) (hab : a ≤ b) (hf : ContinuousOn f (Icc a b)) (hn : ∀ x, 0 ≤ f x)
    (c r : ι → ℝ) (hr : ∀ i ∈ T, 0 ≤ r i)
    (hsub : ∀ i ∈ T, a ≤ c i - r i ∧ c i + r i ≤ b)
    (hdis : (T : Set ι).Pairwise
      (fun i j => Disjoint (Ioc (c i - r i) (c i + r i)) (Ioc (c j - r j) (c j + r j))))
    (havg : ∀ i ∈ T, ∀ t ∈ Icc 0 (r i),
      2 * f (c i) ≤ f (c i + t) + f (c i - t)) :
    (∑ i ∈ T, (2 * r i) * f (c i)) ≤ ∫ x in a..b, f x := by
  let S (i : ι) := Ioc (c i - r i) (c i + r i)
  have hSi (i : ι) (hi : i ∈ T) : S i ⊆ Ioc a b :=
    Ioc_subset_Ioc (hsub i hi).1 (hsub i hi).2
  have hint := (hf.intervalIntegrable_of_Icc (μ := volume) hab).1
  have hcover : (⋃ i ∈ T, S i) ⊆ Ioc a b := by
    exact iUnion₂_subset hSi
  calc
    _ ≤ ∑ i ∈ T, ∫ x in (c i - r i)..(c i + r i), f x := by
      apply Finset.sum_le_sum
      intro i hi
      apply integral_ge_midpoint_of_reflection f _ _ (hr i hi)
        (hf.mono (Icc_subset_Icc (hsub i hi).1 (hsub i hi).2))
      exact havg i hi
    _ = ∫ x in ⋃ i ∈ T, S i, f x := by
      rw [integral_biUnion_finset T (fun _ _ => measurableSet_Ioc) hdis
        (fun i hi => hint.mono_set (hSi i hi))]
      exact Finset.sum_congr rfl (fun i hi => intervalIntegral.integral_of_le (by linarith [hr i hi]))
    _ ≤ _ := by
      rw [intervalIntegral.integral_of_le hab]
      exact setIntegral_mono_set hint (Filter.Eventually.of_forall hn)
        (Filter.Eventually.of_forall hcover)

private theorem pairCsc_continuousOn {α a b : ℝ}
    (hs : ∀ x ∈ Icc a b, Real.sin x ≠ 0 ∧ Real.sin (x - α) ≠ 0) :
    ContinuousOn (pairCsc α) (Icc a b) := by
  unfold pairCsc localCscSq
  apply ContinuousOn.mul
  · exact (Real.continuous_sin.continuousOn.pow 2).inv₀
      (fun x hx => pow_ne_zero _ (hs x hx).1)
  · apply (((Real.continuous_sin.comp (continuous_id.sub continuous_const)).continuousOn).pow 2).inv₀
    exact fun x hx => pow_ne_zero _ (hs x hx).2

/-- The finite two-centre cosecant row bound for disjoint arcs contained in
the complement of the arcs around its two poles. -/
theorem sum_two_arc_cosecant_le {ι : Type} (L R : Finset ι) (c r : ι → ℝ) (α u v : ℝ)
    (hα : α ≤ Real.pi / 2) (hu : 0 < u) (hv : 0 < v) (huv : u + v ≤ α)
    (hr : ∀ i, 0 ≤ r i)
    (hL : ∀ i ∈ L, u ≤ c i - r i ∧ c i + r i ≤ α - v)
    (hR : ∀ i ∈ R, α + v ≤ c i - r i ∧ c i + r i ≤ Real.pi - u)
    (hdL : (L : Set ι).Pairwise
      (fun i j => Disjoint (Ioc (c i - r i) (c i + r i)) (Ioc (c j - r j) (c j + r j))))
    (hdR : (R : Set ι).Pairwise
      (fun i j => Disjoint (Ioc (c i - r i) (c i + r i)) (Ioc (c j - r j) (c j + r j)))) :
    (∑ i ∈ L, (2 * r i) * pairCsc α (c i)) +
      (∑ i ∈ R, (2 * r i) * pairCsc α (c i)) ≤ 2 * (u⁻¹ + v⁻¹) * localCscSq α := by
  have hπ := Real.pi_pos
  have hsinL (x : ℝ) (hx : x ∈ Icc u (α - v)) :
      0 < Real.sin x ∧ Real.sin (x - α) < 0 := by
    refine ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2]), ?_⟩
    rw [show x - α = -(α - x) by ring, Real.sin_neg]
    exact neg_lt_zero.mpr (Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.2]) (by linarith [hx.1]))
  have hsinR (x : ℝ) (hx : x ∈ Icc (α + v) (Real.pi - u)) :
      0 < Real.sin x ∧ 0 < Real.sin (x - α) :=
    ⟨Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2]),
      Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])⟩
  have hcL := pairCsc_continuousOn (α := α) (a := u) (b := α - v)
    (fun x hx => ⟨(hsinL x hx).1.ne', (hsinL x hx).2.ne⟩)
  have hcR := pairCsc_continuousOn (α := α) (a := α + v) (b := Real.pi - u)
    (fun x hx => ⟨(hsinR x hx).1.ne', (hsinR x hx).2.ne'⟩)
  have hleft := sum_midpoints_le_integral L (pairCsc α) u (α - v)
    (by linarith) hcL (pairCsc_nonneg α) c r (fun i _ => hr i) hL hdL (by
      intro i hi t ht
      obtain ⟨ha, hb⟩ := hL i hi
      have hp := hsinL (c i + t) ⟨by linarith [ht.1, hr i], by linarith [ht.2]⟩
      have hm := hsinL (c i - t) ⟨by linarith [ht.2], by linarith [ht.1, hr i]⟩
      exact pairCsc_reflection α (c i) t (mul_pos hp.1 hm.1) (mul_pos_of_neg_of_neg hp.2 hm.2))
  have hright := sum_midpoints_le_integral R (pairCsc α) (α + v) (Real.pi - u)
    (by linarith) hcR (pairCsc_nonneg α) c r (fun i _ => hr i) hR hdR (by
      intro i hi t ht
      obtain ⟨ha, hb⟩ := hR i hi
      have hp := hsinR (c i + t) ⟨by linarith [ht.1, hr i], by linarith [ht.2]⟩
      have hm := hsinR (c i - t) ⟨by linarith [ht.2], by linarith [ht.1, hr i]⟩
      exact pairCsc_reflection α (c i) t (mul_pos hp.1 hm.1) (mul_pos hp.2 hm.2))
  exact (add_le_add hleft hright).trans (two_arc_cosecant_integral_le α u v hα hu hv huv)

#print axioms sum_two_arc_cosecant_le

/-- Midpoint integration for a family of disjoint arcs avoiding a single pole.
The same argument works for every natural power of the squared cosecant. -/
theorem sum_single_arc_cosecant_power_le {ι : Type} (T : Finset ι) (c r : ι → ℝ)
    (u : ℝ) (hu : 0 < u) (huπ : u < Real.pi / 2)
    (hr : ∀ i ∈ T, 0 ≤ r i)
    (hsub : ∀ i ∈ T, u ≤ c i - r i ∧ c i + r i ≤ Real.pi - u)
    (hdis : (T : Set ι).Pairwise
      (fun i j => Disjoint (Ioc (c i - r i) (c i + r i)) (Ioc (c j - r j) (c j + r j))))
    (m : ℕ) :
    (∑ i ∈ T, (2 * r i) * localCscSq (c i) ^ m) ≤
      ∫ x in u..(Real.pi - u), localCscSq x ^ m := by
  have hs (x : ℝ) (hx : x ∈ Icc u (Real.pi - u)) : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2])
  have hf : ContinuousOn (fun x => localCscSq x ^ m) (Icc u (Real.pi - u)) := by
    unfold localCscSq
    exact ((Real.continuous_sin.continuousOn.pow 2).inv₀
      (fun x hx => pow_ne_zero _ (hs x hx).ne')).pow m
  exact sum_midpoints_le_integral T _ u (Real.pi - u) (by linarith) hf
    (fun _ => pow_nonneg (localCscSq_nonneg _) _) c r hr hsub hdis (by
      intro i hi t ht
      obtain ⟨ha, hb⟩ := hsub i hi
      have hi' := localCscSq_sq_le_pair (c i) t
        (mul_pos (hs (c i + t) ⟨by linarith [hr i hi, ht.1], by linarith [ht.2]⟩)
          (hs (c i - t) ⟨by linarith [ht.2], by linarith [hr i hi, ht.1]⟩))
      have hsq : (localCscSq (c i) ^ m) ^ 2 ≤
          localCscSq (c i + t) ^ m * localCscSq (c i - t) ^ m := by
        rw [← pow_mul, mul_comm m 2, pow_mul, ← mul_pow]
        exact pow_le_pow_left₀ (sq_nonneg _) hi' m
      apply (sq_le_sq₀ (mul_nonneg (by norm_num) (pow_nonneg (localCscSq_nonneg _) _))
        (add_nonneg (pow_nonneg (localCscSq_nonneg _) _) (pow_nonneg (localCscSq_nonneg _) _))).mp
      nlinarith only [hsq, sq_nonneg (localCscSq (c i + t) ^ m - localCscSq (c i - t) ^ m)])

#print axioms sum_single_arc_cosecant_power_le


end ModeFiveSelberg
end

section

open Set

namespace ModeFiveSelberg

noncomputable def circlePointFrom {ι : Type} (x : ι → ℝ) (s i : ι) : ℝ :=
  Real.pi * Int.fract (x i - x s)

noncomputable def circleHalfRadius {ι : Type} (δ : ι → ℝ) (i : ι) : ℝ :=
  Real.pi * δ i / 2

private theorem recentered_circle_spacing {ι : Type} (x δ : ι → ℝ) (s : ι)
    (hsep : HasLocalCircleSpacing x δ) :
    HasLocalCircleSpacing (fun i => Int.fract (x i - x s)) δ := by
  intro i j hij m
  let k : ℤ := m + ⌊x i - x s⌋ - ⌊x j - x s⌋
  have hh := hsep hij k
  have hk : (k : ℝ) = (m : ℝ) + (⌊x i - x s⌋ : ℤ) - (⌊x j - x s⌋ : ℤ) := by
    dsimp [k]
    push_cast
    rfl
  rw [hk] at hh
  convert hh using 2
  unfold Int.fract
  ring

/-- The local-spacing arcs remain disjoint after a circle is cut at s. -/
theorem local_circle_arcs_disjoint {ι : Type} (x δ : ι → ℝ) (s : ι)
    (hsep : HasLocalCircleSpacing x δ) {i j : ι} (hij : i ≠ j) :
    Disjoint
      (Ioc (circlePointFrom x s i - circleHalfRadius δ i) (circlePointFrom x s i + circleHalfRadius δ i))
      (Ioc (circlePointFrom x s j - circleHalfRadius δ j) (circlePointFrom x s j + circleHalfRadius δ j)) := by
  let a := Int.fract (x i - x s)
  let b := Int.fract (x j - x s)
  have h := recentered_circle_spacing x δ s hsep
  have hi := h hij 0
  have hj := h (Ne.symm hij) 0
  simp only [Int.cast_zero, sub_zero] at hi hj
  change δ i ≤ |a - b| at hi
  change δ j ≤ |b - a| at hj
  unfold circlePointFrom circleHalfRadius
  change Disjoint (Ioc (Real.pi * a - Real.pi * δ i / 2) (Real.pi * a + Real.pi * δ i / 2))
    (Ioc (Real.pi * b - Real.pi * δ j / 2) (Real.pi * b + Real.pi * δ j / 2))
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hi
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at hj
    apply Ioc_disjoint_Ioc_of_le
    have hb : a + δ i / 2 ≤ b - δ j / 2 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hi
    rw [abs_of_nonpos (sub_nonpos.mpr hba)] at hj
    apply Disjoint.symm
    apply Ioc_disjoint_Ioc_of_le
    have hb : b + δ j / 2 ≤ a - δ i / 2 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]

/-- Every other arc lies outside the open arc around the chosen pole. -/
theorem local_circle_arc_away_from_pole {ι : Type} (x δ : ι → ℝ)
    (hsep : HasLocalCircleSpacing x δ) {s i : ι} (his : i ≠ s) :
    circleHalfRadius δ s ≤ circlePointFrom x s i - circleHalfRadius δ i ∧
      circlePointFrom x s i + circleHalfRadius δ i ≤ Real.pi - circleHalfRadius δ s := by
  let a := Int.fract (x i - x s)
  have ha : 0 ≤ a := Int.fract_nonneg _
  have ha' : a ≤ 1 := (Int.fract_lt_one _).le
  have h := recentered_circle_spacing x δ s hsep
  have hi₀ := h his 0
  have hs₀ := h (Ne.symm his) 0
  have hi₁ := h his 1
  have hs₁ := h (Ne.symm his) (-1)
  simp only [sub_self, Int.fract_zero, Int.cast_zero, Int.cast_one, Int.cast_neg, sub_zero,
    zero_sub, abs_neg] at hi₀ hs₀ hi₁ hs₁
  change δ i ≤ |a| at hi₀
  change δ s ≤ |a| at hs₀
  change δ i ≤ |a - 1| at hi₁
  change δ s ≤ |-a - -1| at hs₁
  rw [abs_of_nonneg ha] at hi₀ hs₀
  rw [abs_of_nonpos (sub_nonpos.mpr ha')] at hi₁
  rw [abs_of_nonneg (by linarith : 0 ≤ -a - -1)] at hs₁
  have hL : δ s / 2 ≤ a - δ i / 2 := by linarith
  have hR : a + δ i / 2 ≤ 1 - δ s / 2 := by linarith
  unfold circleHalfRadius circlePointFrom
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hL Real.pi_pos.le],
    by linarith only [mul_le_mul_of_nonneg_left hR Real.pi_pos.le]⟩

/-- Relative to a second pole, each remaining arc belongs to one of the
two components of the complement. -/
theorem local_circle_arc_side {ι : Type} (x δ : ι → ℝ) (s : ι)
    (hsep : HasLocalCircleSpacing x δ) {i t : ι} (hit : i ≠ t) :
    circlePointFrom x s i + circleHalfRadius δ i ≤ circlePointFrom x s t - circleHalfRadius δ t ∨
      circlePointFrom x s t + circleHalfRadius δ t ≤ circlePointFrom x s i - circleHalfRadius δ i := by
  let a := Int.fract (x i - x s)
  let b := Int.fract (x t - x s)
  have h := recentered_circle_spacing x δ s hsep
  have hi := h hit 0
  have ht := h (Ne.symm hit) 0
  simp only [Int.cast_zero, sub_zero] at hi ht
  change δ i ≤ |a - b| at hi
  change δ t ≤ |b - a| at ht
  unfold circlePointFrom circleHalfRadius
  change Real.pi * a + Real.pi * δ i / 2 ≤ Real.pi * b - Real.pi * δ t / 2 ∨
    Real.pi * b + Real.pi * δ t / 2 ≤ Real.pi * a - Real.pi * δ i / 2
  rcases le_total a b with hab | hba
  · rw [abs_of_nonpos (sub_nonpos.mpr hab)] at hi
    rw [abs_of_nonneg (sub_nonneg.mpr hab)] at ht
    left
    have hb : a + δ i / 2 ≤ b - δ t / 2 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)] at hi
    rw [abs_of_nonpos (sub_nonpos.mpr hba)] at ht
    right
    have hb : b + δ t / 2 ≤ a - δ i / 2 := by linarith
    linarith only [mul_le_mul_of_nonneg_left hb Real.pi_pos.le]

private theorem localCscSq_sub_int_mul_pi (x : ℝ) (n : ℤ) :
    localCscSq (x - n * Real.pi) = localCscSq x := by
  have h : |(-1 : ℝ) ^ n| = 1 := by simp [abs_zpow]
  have hs : ((-1 : ℝ) ^ n) ^ 2 = 1 := by nlinarith [sq_abs ((-1 : ℝ) ^ n)]
  unfold localCscSq
  rw [Real.sin_sub_int_mul_pi, mul_pow, hs, one_mul]

/-- Squared cosecants are unchanged by the integer shifts used to cut a circle. -/
theorem local_circle_csc_invariant {ι : Type} (x : ι → ℝ) (s i j : ι) :
    localCscSq (circlePointFrom x s i - circlePointFrom x s j) =
      localCscSq (Real.pi * (x i - x j)) := by
  have h : circlePointFrom x s i - circlePointFrom x s j =
      Real.pi * (x i - x j) - ((⌊x i - x s⌋ - ⌊x j - x s⌋ : ℤ) : ℝ) * Real.pi := by
    unfold circlePointFrom Int.fract
    push_cast
    ring
  rw [h, localCscSq_sub_int_mul_pi]

#print axioms local_circle_arcs_disjoint
#print axioms local_circle_arc_away_from_pole
#print axioms local_circle_arc_side
#print axioms local_circle_csc_invariant

end ModeFiveSelberg
end

section

open Finset Set
open scoped Interval

namespace ModeFiveSelberg

private theorem halfRadius_pos {ι : Type} (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) (i : ι) :
    0 < circleHalfRadius δ i := by
  unfold circleHalfRadius
  exact div_pos (mul_pos Real.pi_pos (hδ i)) (by norm_num)

private theorem pointFrom_self {ι : Type} (x : ι → ℝ) (s : ι) : circlePointFrom x s s = 0 := by
  simp [circlePointFrom]

private theorem localCscSq_neg (x : ℝ) : localCscSq (-x) = localCscSq x := by
  unfold localCscSq
  rw [Real.sin_neg, neg_sq]

private theorem single_pole_row_integral {ι : Type} (T : Finset ι) (x δ : ι → ℝ) (s : ι)
    (hδ : ∀ i, 0 < δ i) (hδmax : ∀ i, δ i ≤ 1 / 360)
    (hsep : HasLocalCircleSpacing x δ) (hs : s ∉ T) (m : ℕ) :
    Real.pi * (∑ i ∈ T, δ i * localCscSq (Real.pi * (x i - x s)) ^ m) ≤
      ∫ y in (circleHalfRadius δ s)..(Real.pi - circleHalfRadius δ s), localCscSq y ^ m := by
  let c := circlePointFrom x s
  let r := circleHalfRadius δ
  have hsπ : r s < Real.pi / 2 := by
    unfold r circleHalfRadius
    have hs1 : δ s < 1 := (hδmax s).trans_lt (by norm_num)
    linarith only [mul_lt_mul_of_pos_left hs1 Real.pi_pos]
  have hd : (T : Set ι).Pairwise
      (fun i j => Disjoint (Ioc (c i - r i) (c i + r i)) (Ioc (c j - r j) (c j + r j))) :=
    fun _ _ _ _ hij => local_circle_arcs_disjoint x δ s hsep hij
  have hc (i : ι) (hi : i ∈ T) : r s ≤ c i - r i ∧ c i + r i ≤ Real.pi - r s :=
    local_circle_arc_away_from_pole x δ hsep (ne_of_mem_of_not_mem hi hs)
  have heq (i : ι) : localCscSq (c i) = localCscSq (Real.pi * (x i - x s)) := by
    simpa only [c, pointFrom_self, sub_zero] using local_circle_csc_invariant x s i s
  have h := sum_single_arc_cosecant_power_le T c r (r s)
    (halfRadius_pos δ hδ s) hsπ (fun i _ => (halfRadius_pos δ hδ i).le) hc hd m
  simp_rw [heq] at h
  rw [Finset.mul_sum]
  simpa only [r, circleHalfRadius, show ∀ d : ℝ, 2 * (Real.pi * d / 2) = Real.pi * d
    from fun d => by ring, mul_assoc] using h

/-- The weighted single-pole row estimate for the squared cosecant. -/
theorem weighted_circle_cosecant_square_row {ι : Type} (T : Finset ι) (x δ : ι → ℝ) (s : ι)
    (hδ : ∀ i, 0 < δ i) (hδmax : ∀ i, δ i ≤ 1 / 360)
    (hsep : HasLocalCircleSpacing x δ) (hs : s ∉ T) :
    (∑ i ∈ T, δ i * localCscSq (Real.pi * (x i - x s))) ≤
      4 / (Real.pi ^ 2 * δ s) := by
  have hr : circleHalfRadius δ s < Real.pi / 2 := by
    unfold circleHalfRadius
    linarith only [mul_lt_mul_of_pos_left ((hδmax s).trans_lt (by norm_num : (1 / 360 : ℝ) < 1))
      Real.pi_pos]
  have h := single_pole_row_integral T x δ s hδ hδmax hsep hs 1
  simp only [pow_one] at h
  have h' := h.trans (single_arc_cosecant_square_le _ (halfRadius_pos δ hδ s) hr)
  apply le_of_mul_le_mul_left (a := Real.pi) _ Real.pi_pos
  rw [show Real.pi * (4 / (Real.pi ^ 2 * δ s)) = 2 / circleHalfRadius δ s by
    unfold circleHalfRadius
    field_simp [Real.pi_ne_zero, (hδ s).ne']; norm_num]
  exact h'

/-- A fourth-power row bound with enough room for coefficient 3/2 in the
weighted Hilbert argument. -/
theorem weighted_circle_cosecant_fourth_row {ι : Type} (T : Finset ι) (x δ : ι → ℝ) (s : ι)
    (hδ : ∀ i, 0 < δ i) (hδmax : ∀ i, δ i ≤ 1 / 360)
    (hsep : HasLocalCircleSpacing x δ) (hs : s ∉ T) :
    (∑ i ∈ T, δ i * localCscSq (Real.pi * (x i - x s)) ^ 2) ≤
      6 / (Real.pi ^ 4 * δ s ^ 3) := by
  have hr : circleHalfRadius δ s ≤ 1 / 5 := by
    unfold circleHalfRadius
    have h := mul_le_mul Real.pi_lt_four.le (hδmax s) (hδ s).le (by norm_num : 0 ≤ (4 : ℝ))
    linarith
  have h := (single_pole_row_integral T x δ s hδ hδmax hsep hs 2).trans
    (single_arc_cosecant_fourth_le _ (halfRadius_pos δ hδ s) hr)
  apply le_of_mul_le_mul_left (a := Real.pi) _ Real.pi_pos
  rw [show Real.pi * (6 / (Real.pi ^ 4 * δ s ^ 3)) = (3 / 4) / (circleHalfRadius δ s) ^ 3 by
    unfold circleHalfRadius
    field_simp [Real.pi_ne_zero, (hδ s).ne']; norm_num]
  exact h

private theorem mixed_circle_row_of_half {ι : Type} (T : Finset ι) (x δ : ι → ℝ)
    {s t : ι} (hδ : ∀ i, 0 < δ i) (hsep : HasLocalCircleSpacing x δ)
    (hs : s ∉ T) (ht : t ∉ T) (hst : s ≠ t)
    (hα : circlePointFrom x s t ≤ Real.pi / 2) :
    (∑ i ∈ T, δ i * localCscSq (Real.pi * (x i - x s)) *
      localCscSq (Real.pi * (x i - x t))) ≤
        (4 / Real.pi ^ 2) * ((δ s)⁻¹ + (δ t)⁻¹) * localCscSq (Real.pi * (x t - x s)) := by
  let c := circlePointFrom x s
  let r := circleHalfRadius δ
  let α := c t
  let u := r s
  let v := r t
  let L := T.filter (fun i => c i + r i ≤ α - v)
  let R := T.filter (fun i => ¬ c i + r i ≤ α - v)
  have huv : u + v ≤ α := by
    have h := (local_circle_arc_away_from_pole x δ hsep (Ne.symm hst)).1
    change u ≤ α - v at h
    linarith
  have hL (i : ι) (hi : i ∈ L) : u ≤ c i - r i ∧ c i + r i ≤ α - v :=
    ⟨(local_circle_arc_away_from_pole x δ hsep
      (ne_of_mem_of_not_mem (Finset.mem_filter.mp hi).1 hs)).1, (Finset.mem_filter.mp hi).2⟩
  have hR (i : ι) (hi : i ∈ R) : α + v ≤ c i - r i ∧ c i + r i ≤ Real.pi - u := by
    have ⟨hi', hiR⟩ := Finset.mem_filter.mp hi
    exact ⟨(local_circle_arc_side x δ s hsep (ne_of_mem_of_not_mem hi' ht)).resolve_left hiR,
      (local_circle_arc_away_from_pole x δ hsep (ne_of_mem_of_not_mem hi' hs)).2⟩
  have hdis (S : Finset ι) : (S : Set ι).Pairwise (fun i j =>
      Disjoint (Ioc (c i - r i) (c i + r i)) (Ioc (c j - r j) (c j + r j))) :=
    fun _ _ _ _ hij => local_circle_arcs_disjoint x δ s hsep hij
  have h := sum_two_arc_cosecant_le L R c r α u v hα (halfRadius_pos δ hδ s)
    (halfRadius_pos δ hδ t) huv (fun i => (halfRadius_pos δ hδ i).le) hL hR (hdis L) (hdis R)
  have h' : (∑ i ∈ T, (2 * r i) * pairCsc α (c i)) ≤
      2 * (u⁻¹ + v⁻¹) * localCscSq α := by
    simpa only [L, R, Finset.sum_filter_add_sum_filter_not] using h
  have hc₁ (i : ι) : localCscSq (c i) = localCscSq (Real.pi * (x i - x s)) := by
    simpa only [c, pointFrom_self, sub_zero] using local_circle_csc_invariant x s i s
  have hc₂ (i : ι) : localCscSq (c i - α) = localCscSq (Real.pi * (x i - x t)) :=
    local_circle_csc_invariant x s i t
  have hsum : (∑ i ∈ T, (2 * r i) * pairCsc α (c i)) =
      Real.pi * ∑ i ∈ T, δ i * localCscSq (Real.pi * (x i - x s)) *
        localCscSq (Real.pi * (x i - x t)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    unfold pairCsc
    rw [hc₁, hc₂]
    unfold r circleHalfRadius
    ring
  rw [hsum, show localCscSq α = localCscSq (Real.pi * (x t - x s)) from hc₁ t] at h'
  apply le_of_mul_le_mul_left (a := Real.pi) _ Real.pi_pos
  convert h' using 1
  unfold u v r circleHalfRadius
  field_simp [Real.pi_ne_zero, (hδ s).ne', (hδ t).ne']
  ring

/-- The two-pole row estimate for the weighted cosecant inequality. -/
theorem weighted_circle_cosecant_mixed_row {ι : Type} (T : Finset ι) (x δ : ι → ℝ)
    {s t : ι} (hδ : ∀ i, 0 < δ i) (hsep : HasLocalCircleSpacing x δ)
    (hs : s ∉ T) (ht : t ∉ T) (hst : s ≠ t) :
    (∑ i ∈ T, δ i * localCscSq (Real.pi * (x i - x s)) *
      localCscSq (Real.pi * (x i - x t))) ≤
        (4 / Real.pi ^ 2) * ((δ s)⁻¹ + (δ t)⁻¹) * localCscSq (Real.pi * (x t - x s)) := by
  by_cases hh : circlePointFrom x s t ≤ Real.pi / 2
  · exact mixed_circle_row_of_half T x δ hδ hsep hs ht hst hh
  · have hzero : Int.fract (x t - x s) ≠ 0 := by
      intro h; apply hh
      simp only [circlePointFrom, h, mul_zero]
      positivity
    have hflip : circlePointFrom x t s ≤ Real.pi / 2 := by
      unfold circlePointFrom at hh ⊢
      rw [show x s - x t = -(x t - x s) by ring, Int.fract_neg hzero]
      have hh' := lt_of_not_ge hh
      linarith
    have h := mixed_circle_row_of_half T x δ hδ hsep ht hs (Ne.symm hst) hflip
    rw [show Real.pi * (x s - x t) = -(Real.pi * (x t - x s)) by ring, localCscSq_neg] at h
    rw [add_comm ((δ t)⁻¹) ((δ s)⁻¹)] at h
    refine le_trans (le_of_eq ?_) h
    apply Finset.sum_congr rfl
    intro i _
    ring

#print axioms weighted_circle_cosecant_square_row
#print axioms weighted_circle_cosecant_fourth_row
#print axioms weighted_circle_cosecant_mixed_row

end ModeFiveSelberg
end

section

open Finset

namespace ModeFiveSelberg

/-- The squared operator budget from the three weighted circle row estimates.
The kernel is scaled so the row constants are rational. -/
theorem weighted_positive_kernel_budget {ι : Type} [Fintype ι]
    (δ u : ι → ℝ) (C : ι → ι → ℝ)
    (hδ : ∀ i, 0 < δ i) (hu : ∀ i, 0 ≤ u i) (hC : ∀ i j, 0 ≤ C i j)
    (hsym : ∀ i j, C i j = C j i) (hnorm : (∑ i, u i ^ 2 / δ i) = 1)
    (h1 : ∀ s, (∑ r, δ r * C r s) ≤ 4 / δ s)
    (h2 : ∀ s, (∑ r, δ r * C r s ^ 2) ≤ 6 / (δ s ^ 3))
    (h3 : ∀ ⦃s t⦄, s ≠ t → (∑ r, δ r * C r s * C r t) ≤
      4 * ((δ s)⁻¹ + (δ t)⁻¹) * C s t) :
    (∑ s, u s ^ 2 * ∑ r, δ r * C r s) +
      (∑ r, ∑ s, (δ r + δ s) * u r * u s * C r s) ≤ (43 / 2 : ℝ) := by
  classical
  let v (r : ι) := ∑ s, δ s * u s * C r s
  let T : ℝ := ∑ r, ∑ s, (δ r + δ s) * u r * u s * C r s
  have hdiag : (∑ s, u s ^ 2 * ∑ r, δ r * C r s) ≤ 4 := by
    calc
      _ ≤ ∑ s, u s ^ 2 * (4 / δ s) :=
        Finset.sum_le_sum (fun s _ => mul_le_mul_of_nonneg_left (h1 s) (sq_nonneg _))
      _ = 4 * (∑ s, u s ^ 2 / δ s) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun s _ => by ring)
      _ = 4 := by rw [hnorm, mul_one]
  have hT : T = 2 * ∑ r, u r * v r := by
    have hsplit : T = (∑ r, ∑ s, δ r * u r * u s * C r s) +
        (∑ r, ∑ s, δ s * u r * u s * C r s) := by
      unfold T
      simp_rw [add_mul, Finset.sum_add_distrib]
    have heq : (∑ r, ∑ s, δ r * u r * u s * C r s) =
        ∑ r, ∑ s, δ s * u r * u s * C r s := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      rw [hsym s r]
      ring
    have hv_sum : (∑ r, ∑ s, δ s * u r * u s * C r s) = ∑ r, u r * v r := by
      apply Finset.sum_congr rfl
      intro r _
      unfold v
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      ring
    rw [hsplit, heq, hv_sum, two_mul]
  let a (r : ι) := u r / Real.sqrt (δ r)
  let b (r : ι) := Real.sqrt (δ r) * v r
  have hab (r : ι) : a r * b r = u r * v r := by
    unfold a b
    rw [← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 (hδ r)).ne']
  have ha (r : ι) : a r ^ 2 = u r ^ 2 / δ r := by
    unfold a
    rw [div_pow, Real.sq_sqrt (hδ r).le]
  have hb (r : ι) : b r ^ 2 = δ r * v r ^ 2 := by
    unfold b
    rw [mul_pow, Real.sq_sqrt (hδ r).le]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) a b
  simp_rw [hab, ha, hb, hnorm, one_mul] at hcs
  have hTsq : T ^ 2 ≤ 4 * ∑ r, δ r * v r ^ 2 := by
    rw [hT, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact mul_le_mul_of_nonneg_left hcs (by norm_num)
  have hexpand : (∑ r, δ r * v r ^ 2) =
      ∑ s, ∑ t, (δ s * u s) * (δ t * u t) * (∑ r, δ r * C r s * C r t) := by
    have hh (r : ι) : δ r * v r ^ 2 =
        ∑ s, ∑ t, (δ s * u s) * (δ t * u t) * (δ r * C r s * C r t) := by
      unfold v
      simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro s _
      apply Finset.sum_congr rfl
      intro t _
      ring
    simp_rw [hh]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro t _
    rw [Finset.mul_sum]
  have hpoint (s t : ι) :
      (δ s * u s) * (δ t * u t) * (∑ r, δ r * C r s * C r t) ≤
      (if s = t then 6 / (δ s ^ 3) * ((δ s * u s) ^ 2) else 0) +
        4 * ((δ s + δ t) * u s * u t * C s t) := by
    have hst0 : 0 ≤ (δ s * u s) * (δ t * u t) :=
      mul_nonneg (mul_nonneg (hδ s).le (hu s)) (mul_nonneg (hδ t).le (hu t))
    have hterm : 0 ≤ (δ s + δ t) * u s * u t * C s t :=
      mul_nonneg (mul_nonneg (mul_nonneg (add_nonneg (hδ s).le (hδ t).le) (hu s)) (hu t)) (hC s t)
    by_cases h : s = t
    · subst t
      rw [ite_eq_left rfl]
      have hsup : (∑ r, δ r * C r s * C r s) ≤ 6 / δ s ^ 3 := by
        simpa only [pow_two, mul_assoc] using h2 s
      have hmul := mul_le_mul_of_nonneg_left hsup hst0
      nlinarith only [hmul, hterm]
    · rw [ite_eq_right h, zero_add]
      have hm := mul_le_mul_of_nonneg_left (h3 h) hst0
      have heq : (δ s * u s) * (δ t * u t) *
          (4 * ((δ s)⁻¹ + (δ t)⁻¹) * C s t) =
            4 * ((δ s + δ t) * u s * u t * C s t) := by
        field_simp [(hδ s).ne', (hδ t).ne']
        ring
      rwa [heq] at hm
  have hextra : (∑ r, δ r * v r ^ 2) ≤ 6 + 4 * T := by
    rw [hexpand]
    calc
      _ ≤ ∑ s, ∑ t, ((if s = t then 6 / (δ s ^ 3) * ((δ s * u s) ^ 2) else 0) +
            4 * ((δ s + δ t) * u s * u t * C s t)) :=
        Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun t _ => hpoint s t))
      _ = (∑ s, 6 / (δ s ^ 3) * ((δ s * u s) ^ 2)) + 4 * T := by
        unfold T
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
      _ = _ := by
        have heq (s : ι) : 6 / (δ s ^ 3) * ((δ s * u s) ^ 2) = 6 * (u s ^ 2 / δ s) := by
          field_simp [(hδ s).ne']
        simp_rw [heq, ← Finset.mul_sum, hnorm, mul_one]
  have ht : T ≤ 35 / 2 := by
    by_contra! h
    have hpos := mul_pos (sub_pos.mpr h) (show 0 < T + 3 / 2 by linarith)
    nlinarith only [hTsq, hextra, hpos]
  change _ + T ≤ _
  linarith

#print axioms weighted_positive_kernel_budget

end ModeFiveSelberg
end

section

open Finset

namespace ModeFiveSelberg

/-- The three-point partial fraction identity for the cosecant and cotangent. -/
theorem csc_cot_three_point (a b : ℝ) (ha : Real.sin a ≠ 0) (hb : Real.sin b ≠ 0)
    (hab : Real.sin (b - a) ≠ 0) :
    (Real.sin a)⁻¹ * (Real.sin b)⁻¹ =
      (Real.sin (b - a))⁻¹ * (Real.cos a / Real.sin a - Real.cos b / Real.sin b) := by
  have h : Real.cos a / Real.sin a - Real.cos b / Real.sin b =
      Real.sin (b - a) / (Real.sin a * Real.sin b) := by
    rw [Real.sin_sub]
    field_simp [ha, hb]
  rw [h]
  field_simp [ha, hb, hab]

/-- A weighted Gram matrix separates into a diagonal, a commutator, and
the two coincidences in the three-point identity. -/
theorem weighted_skew_kernel_gram {ι : Type} [Fintype ι] [DecidableEq ι] (H K : ι → ι → ℝ) (δ : ι → ℝ)
    (hdH : ∀ i, H i i = 0) (hdK : ∀ i, K i i = 0)
    (hskew : ∀ i j, K i j = -K j i)
    (hthree : ∀ ⦃r s t⦄, r ≠ s → r ≠ t → s ≠ t →
      H r s * H r t = H s t * (K r s - K r t)) (s t : ι) :
    (∑ r, δ r * H r s * H r t) =
      (if s = t then ∑ r, δ r * H r s ^ 2 else 0) +
        H s t * ((∑ r, δ r * K r s) - ∑ r, δ r * K r t) +
        (δ s + δ t) * H s t * K s t := by
  classical
  by_cases h : s = t
  · subst t
    simp [hdH, hdK, pow_two, mul_assoc]
  · rw [ite_eq_right h, zero_add]
    have he (r : ι) : δ r * H r s * H r t =
        (H s t * (δ r * K r s - δ r * K r t)) +
          (if r = s then δ s * H s t * K s t else 0) +
          (if r = t then δ t * H s t * K s t else 0) := by
      by_cases hrs : r = s
      · subst r
        simp only [hdH, hdK, mul_zero, zero_mul, zero_sub, ite_true, ite_eq_right h, add_zero]
        ring
      · by_cases hrt : r = t
        · subst r
          simp only [hdH, hdK, mul_zero, sub_zero, ite_true, ite_eq_right hrs, add_zero]
          rw [hskew t s]
          ring
        · rw [ite_eq_right hrs, ite_eq_right hrt, add_zero, add_zero, mul_assoc, hthree hrs hrt h]
          ring
    simp_rw [he]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    ring

/-- After taking the quadratic form on a generalized eigenvector, the
commutator contribution vanishes. -/
theorem weighted_kernel_commutator_cancel {ι : Type} [Fintype ι]
    (H : ι → ι → ℝ) (δ w : ι → ℝ) (b : ι → ℂ) (eigenvalue : ℝ)
    (hH : ∀ i j, H i j = -H j i)
    (he : ∀ s, (∑ t, (H s t : ℂ) * b t) =
      Complex.I * (eigenvalue : ℂ) / (δ s : ℂ) * b s) :
    (∑ s, ∑ t, star (b s) * b t * (H s t : ℂ) * ((w s : ℂ) - w t)) = 0 := by
  have hleft (t : ι) : (∑ s, star (b s) * (H s t : ℂ)) =
      Complex.I * (eigenvalue : ℂ) / (δ t : ℂ) * star (b t) := by
    calc
      _ = -star (∑ s, (H t s : ℂ) * b s) := by
        rw [star_sum, ← Finset.sum_neg_distrib]
        apply Finset.sum_congr rfl
        intro s _
        rw [hH s t]
        simp [star_mul]
      _ = _ := by
        rw [he t]
        simp only [Complex.star_def, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal]
        ring
  have hs (s t : ι) : star (b s) * b t * (H s t : ℂ) * ((w s : ℂ) - w t) =
      ((w s : ℂ) * star (b s)) * ((H s t : ℂ) * b t) -
        (star (b s) * (H s t : ℂ)) * ((w t : ℂ) * b t) := by ring
  simp_rw [hs, Finset.sum_sub_distrib]
  apply sub_eq_zero.mpr
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [← Finset.mul_sum, ← Finset.sum_mul, he s, hleft s]
  ring

#print axioms csc_cot_three_point
#print axioms weighted_skew_kernel_gram
#print axioms weighted_kernel_commutator_cancel

end ModeFiveSelberg
end

section

open Finset

namespace ModeFiveSelberg

private theorem weighted_gram_norm_expansion {ι : Type} [Fintype ι]
    (H : ι → ι → ℝ) (δ : ι → ℝ) (b : ι → ℂ) :
    ((∑ r, δ r * ‖∑ s, (H r s : ℂ) * b s‖ ^ 2 : ℝ) : ℂ) =
      ∑ s, ∑ t, star (b s) * b t * ((∑ r, δ r * H r s * H r t : ℝ) : ℂ) := by
  have hnorm (r : ι) : ((‖∑ s, (H r s : ℂ) * b s‖ ^ 2 : ℝ) : ℂ) =
      ∑ s, ∑ t, star (b s) * b t * ((H r s : ℂ) * H r t) := by
    rw [Complex.ofReal_pow, ← Complex.mul_conj', ← Complex.star_def, star_sum,
      Finset.sum_mul, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t _
    simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  simp_rw [Complex.ofReal_sum, Complex.ofReal_mul, hnorm, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  exact Finset.sum_congr rfl (fun r _ => by ring)

/-- The Gram expansion and the three row bounds control every normalized
generalized eigenvector of the skew kernel. -/
theorem weighted_kernel_eigenvalue_budget {ι : Type} [Fintype ι]
    (H K : ι → ι → ℝ) (δ : ι → ℝ) (b : ι → ℂ) (eigenvalue : ℝ)
    (hδ : ∀ i, 0 < δ i) (hH : ∀ i j, H i j = -H j i)
    (hdH : ∀ i, H i i = 0) (hdK : ∀ i, K i i = 0)
    (hskew : ∀ i j, K i j = -K j i) (hKH : ∀ i j, |K i j| ≤ |H i j|)
    (hthree : ∀ ⦃r s t⦄, r ≠ s → r ≠ t → s ≠ t →
      H r s * H r t = H s t * (K r s - K r t))
    (hnorm : (∑ i, ‖b i‖ ^ 2 / δ i) = 1)
    (he : ∀ s, (∑ t, (H s t : ℂ) * b t) =
      Complex.I * (eigenvalue : ℂ) / (δ s : ℂ) * b s)
    (h1 : ∀ s, (∑ r, δ r * H r s ^ 2) ≤ 4 / δ s)
    (h2 : ∀ s, (∑ r, δ r * (H r s ^ 2) ^ 2) ≤ 6 / (δ s ^ 3))
    (h3 : ∀ ⦃s t⦄, s ≠ t → (∑ r, δ r * H r s ^ 2 * H r t ^ 2) ≤
      4 * ((δ s)⁻¹ + (δ t)⁻¹) * H s t ^ 2) :
    eigenvalue ^ 2 ≤ 43 / 2 := by
  classical
  let w (s : ι) := ∑ r, δ r * K r s
  let E : ℝ := ∑ r, δ r * ‖∑ s, (H r s : ℂ) * b s‖ ^ 2
  let D : ℝ := ∑ s, ‖b s‖ ^ 2 * ∑ r, δ r * H r s ^ 2
  let U (s t : ι) : ℂ :=
    star (b s) * b t * (((δ s + δ t) * H s t * K s t : ℝ) : ℂ)
  have hpoint (s t : ι) : star (b s) * b t * ((∑ r, δ r * H r s * H r t : ℝ) : ℂ) =
      (if s = t then ((‖b s‖ ^ 2 * ∑ r, δ r * H r s ^ 2 : ℝ) : ℂ) else 0) +
      star (b s) * b t * (H s t : ℂ) * ((w s : ℂ) - w t) + U s t := by
    rw [weighted_skew_kernel_gram H K δ hdH hdK hskew hthree s t]
    by_cases h : s = t
    · subst t
      simp only [hdH, mul_zero, zero_mul, add_zero, ite_true, U]
      rw [show star (b s) * b s = ((‖b s‖ ^ 2 : ℝ) : ℂ) by
        rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]]
      push_cast
      ring
    · rw [ite_eq_right h, zero_add]
      unfold w U
      push_cast
      simp only [ite_eq_right h]
      ring
  have hid : (E : ℂ) = (D : ℂ) + ∑ s, ∑ t, U s t := by
    dsimp only [E]
    rw [weighted_gram_norm_expansion]
    simp_rw [hpoint, Finset.sum_add_distrib]
    rw [weighted_kernel_commutator_cancel H δ w b eigenvalue hH he, add_zero]
    simp [D]
  have hE0 : 0 ≤ E := Finset.sum_nonneg (fun r _ => mul_nonneg (hδ r).le (sq_nonneg _))
  have hD0 : 0 ≤ D := Finset.sum_nonneg
    (fun s _ => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg (fun r _ =>
      mul_nonneg (hδ r).le (sq_nonneg _))))
  have hU (s t : ι) : ‖U s t‖ ≤ (δ s + δ t) * ‖b s‖ * ‖b t‖ * H s t ^ 2 := by
    unfold U
    simp only [norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg (hδ s).le (hδ t).le)]
    have h := mul_le_mul_of_nonneg_left (hKH s t) (abs_nonneg (H s t))
    rw [← sq, sq_abs] at h
    calc
      _ = ((δ s + δ t) * ‖b s‖ * ‖b t‖) * (|H s t| * |K s t|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h
        (mul_nonneg (mul_nonneg (add_nonneg (hδ s).le (hδ t).le) (norm_nonneg _)) (norm_nonneg _))
  have hUtotal : ‖∑ s, ∑ t, U s t‖ ≤
      ∑ s, ∑ t, (δ s + δ t) * ‖b s‖ * ‖b t‖ * H s t ^ 2 :=
    (norm_sum_le Finset.univ _).trans
      (Finset.sum_le_sum (fun s _ => (norm_sum_le Finset.univ _).trans
        (Finset.sum_le_sum (fun t _ => hU s t))))
  have hEbudget : E ≤ D + ∑ s, ∑ t, (δ s + δ t) * ‖b s‖ * ‖b t‖ * H s t ^ 2 := by
    have h := norm_add_le (D : ℂ) (∑ s, ∑ t, U s t)
    rw [← hid, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hE0, abs_of_nonneg hD0] at h
    exact h.trans (add_le_add le_rfl hUtotal)
  have heq : E = eigenvalue ^ 2 := by
    unfold E
    have hnormterm (r : ι) : δ r * ‖∑ s, (H r s : ℂ) * b s‖ ^ 2 =
        eigenvalue ^ 2 * (‖b r‖ ^ 2 / δ r) := by
      rw [he r]
      simp only [norm_mul, norm_div, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
        one_mul, abs_of_pos (hδ r), mul_pow, div_pow, sq_abs]
      field_simp [(hδ r).ne']
    simp_rw [hnormterm, ← Finset.mul_sum, hnorm, mul_one]
  have hb := weighted_positive_kernel_budget δ (fun i => ‖b i‖) (fun i j => H i j ^ 2)
    hδ (fun i => norm_nonneg _) (fun i j => sq_nonneg _)
    (fun i j => by rw [hH i j, neg_sq]) hnorm h1 h2 h3
  rw [← heq]
  exact hEbudget.trans hb

#print axioms weighted_kernel_eigenvalue_budget

end ModeFiveSelberg
end

section

open Finset Matrix
open scoped Matrix.Norms.L2Operator

namespace ModeFiveSelberg

private theorem cosecant_nonzero_sine {ι : Type} (x δ : ι → ℝ) (hδ : ∀ i, 0 < δ i)
    (hsep : HasLocalCircleSpacing x δ) {i j : ι} (hij : i ≠ j) :
    Real.sin (Real.pi * (x i - x j)) ≠ 0 := by
  intro h
  obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h
  have hd : x i - x j = m := by
    apply mul_left_cancel₀ Real.pi_ne_zero
    simpa only [mul_comm] using hm.symm
  have hbad := hsep hij m
  rw [hd, sub_self, abs_zero] at hbad
  exact (not_le_of_gt (hδ i)) hbad

private noncomputable def scaledCsc (t : ℝ) : ℝ := Real.pi * realCosecant t
private noncomputable def scaledCot (t : ℝ) : ℝ := Real.pi * localCot (Real.pi * t)

private theorem scaledCsc_skew (t : ℝ) : scaledCsc (-t) = -scaledCsc t := by
  simp [scaledCsc, realCosecant, mul_neg, Real.sin_neg, inv_neg]

private theorem scaledCot_skew (t : ℝ) : scaledCot (-t) = -scaledCot t := by
  simp [scaledCot, localCot, mul_neg, Real.sin_neg, Real.cos_neg, div_neg]

private theorem scaledCot_le_csc (t : ℝ) : |scaledCot t| ≤ |scaledCsc t| := by
  unfold scaledCot scaledCsc localCot realCosecant
  simp only [abs_mul, abs_div, abs_of_pos Real.pi_pos, ← one_div]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (abs_le.mpr ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩)
      (abs_nonneg _)) Real.pi_pos.le

private theorem scaledCsc_sq (t : ℝ) : scaledCsc t ^ 2 = Real.pi ^ 2 * localCscSq (Real.pi * t) := by
  unfold scaledCsc realCosecant localCscSq
  rw [mul_pow, inv_pow]

private theorem scaled_csc_eigenvalue_bound {ι : Type} [Fintype ι]
    (x δ : ι → ℝ) (b : ι → ℂ) (eigenvalue : ℝ)
    (hδ : ∀ i, 0 < δ i) (hmax : ∀ i, δ i ≤ 1 / 360) (hsep : HasLocalCircleSpacing x δ)
    (hnorm : (∑ i, ‖b i‖ ^ 2 / δ i) = 1)
    (he : ∀ s, (∑ t, (scaledCsc (x s - x t) : ℂ) * b t) =
      Complex.I * (eigenvalue : ℂ) / (δ s : ℂ) * b s) :
    eigenvalue ^ 2 ≤ 43 / 2 := by
  classical
  let H (i j : ι) := scaledCsc (x i - x j)
  let K (i j : ι) := scaledCot (x i - x j)
  have hdH (i : ι) : H i i = 0 := by simp [H, scaledCsc, realCosecant]
  have hdK (i : ι) : K i i = 0 := by simp [K, scaledCot, localCot]
  have hH (i j : ι) : H i j = -H j i := by
    dsimp [H]
    rw [← neg_sub (x j) (x i), scaledCsc_skew]
  have hK (i j : ι) : K i j = -K j i := by
    dsimp [K]
    rw [← neg_sub (x j) (x i), scaledCot_skew]
  have hthree (r s t : ι) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
      H r s * H r t = H s t * (K r s - K r t) := by
    have h := csc_cot_three_point (Real.pi * (x r - x s)) (Real.pi * (x r - x t))
      (cosecant_nonzero_sine x δ hδ hsep hrs)
      (cosecant_nonzero_sine x δ hδ hsep hrt) (by
        rw [show Real.pi * (x r - x t) - Real.pi * (x r - x s) = Real.pi * (x s - x t) by ring]
        exact cosecant_nonzero_sine x δ hδ hsep hst)
    rw [show Real.pi * (x r - x t) - Real.pi * (x r - x s) = Real.pi * (x s - x t) by ring] at h
    dsimp [H, K, scaledCsc, realCosecant, scaledCot, localCot]
    nlinarith only [congrArg (fun y : ℝ => Real.pi ^ 2 * y) h]
  have h1 (s : ι) : (∑ r, δ r * H r s ^ 2) ≤ 4 / δ s := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s), hdH, zero_pow (by norm_num),
      mul_zero, add_zero]
    have heq (r : ι) : δ r * H r s ^ 2 = Real.pi ^ 2 * (δ r * localCscSq (Real.pi * (x r - x s))) := by
      unfold H
      rw [scaledCsc_sq]
      ring
    simp_rw [heq, ← Finset.mul_sum]
    have h := weighted_circle_cosecant_square_row (Finset.univ.erase s) x δ s hδ hmax hsep
      (Finset.notMem_erase _ _)
    have h' := mul_le_mul_of_nonneg_left h (sq_nonneg Real.pi)
    convert h' using 1
    field_simp [Real.pi_ne_zero, (hδ s).ne']
  have h2 (s : ι) : (∑ r, δ r * (H r s ^ 2) ^ 2) ≤ 6 / (δ s ^ 3) := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s), hdH, zero_pow (by norm_num),
      zero_pow (by norm_num), mul_zero, add_zero]
    have heq (r : ι) : δ r * (H r s ^ 2) ^ 2 =
        Real.pi ^ 4 * (δ r * localCscSq (Real.pi * (x r - x s)) ^ 2) := by
      unfold H
      rw [scaledCsc_sq]
      ring
    simp_rw [heq, ← Finset.mul_sum]
    have h := weighted_circle_cosecant_fourth_row (Finset.univ.erase s) x δ s hδ hmax hsep
      (Finset.notMem_erase _ _)
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.pi ^ 4)
    convert h' using 1
    field_simp [Real.pi_ne_zero, (hδ s).ne']
  have h3 (s t : ι) (hst : s ≠ t) : (∑ r, δ r * H r s ^ 2 * H r t ^ 2) ≤
      4 * ((δ s)⁻¹ + (δ t)⁻¹) * H s t ^ 2 := by
    have ht : t ∈ (Finset.univ : Finset ι).erase s :=
      Finset.mem_erase.mpr ⟨hst.symm, Finset.mem_univ t⟩
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s), hdH, zero_pow (by norm_num),
      mul_zero, zero_mul, add_zero, ← Finset.sum_erase_add _ _ ht, hdH,
      zero_pow (by norm_num), mul_zero, add_zero]
    let T := ((Finset.univ : Finset ι).erase s).erase t
    have hsT : s ∉ T := fun h => Finset.notMem_erase _ _ (Finset.mem_of_mem_erase h)
    have htT : t ∉ T := Finset.notMem_erase _ _
    have h := weighted_circle_cosecant_mixed_row T x δ hδ hsep hsT htT hst
    have heq (r : ι) : δ r * H r s ^ 2 * H r t ^ 2 =
        Real.pi ^ 4 * (δ r * localCscSq (Real.pi * (x r - x s)) *
          localCscSq (Real.pi * (x r - x t))) := by
      unfold H
      rw [scaledCsc_sq, scaledCsc_sq]
      ring
    simp_rw [heq, ← Finset.mul_sum]
    have h' := mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ Real.pi ^ 4)
    convert h' using 1
    rw [hH s t, neg_sq]
    unfold H
    rw [scaledCsc_sq]
    field_simp [Real.pi_ne_zero]
  exact weighted_kernel_eigenvalue_budget H K δ b eigenvalue hδ hH hdH hdK hK
    (fun i j => scaledCot_le_csc (x i - x j)) (fun _ _ _ => hthree _ _ _) hnorm he h1 h2
    (fun _ _ => h3 _ _)

/-- Montgomery–Vaughan's weighted cosecant inequality for local separation
radii at most 1/360. The proof uses real interval estimates for the rows. -/
theorem small_radius_cosecant_hilbert : SmallRadiusCosecantHilbert := by
  intro ι hι x δ b hδ hmax hsep
  classical
  let ρ (i : ι) := Real.sqrt (δ i)
  let H (i j : ι) := scaledCsc (x i - x j)
  let A : Matrix ι ι ℂ :=
    Matrix.of (fun i j => -Complex.I * (ρ i : ℂ) * (H i j : ℂ) * (ρ j : ℂ))
  have hρ (i : ι) : 0 < ρ i := Real.sqrt_pos.2 (hδ i)
  have hρsq (i : ι) : ρ i ^ 2 = δ i := Real.sq_sqrt (hδ i).le
  have hH (i j : ι) : H i j = -H j i := by
    unfold H
    rw [← neg_sub (x j) (x i), scaledCsc_skew]
  have hA : A.IsHermitian := by
    change Aᴴ = A
    ext i j
    simp only [A, conjTranspose_apply, Matrix.of_apply, star_mul, star_neg,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    rw [hH j i, Complex.ofReal_neg]
    ring
  have heigen (k : ι) : |hA.eigenvalues k| ≤ (3 / 2 : ℝ) * Real.pi := by
    let v : EuclideanSpace ℂ ι := hA.eigenvectorBasis k
    let u (i : ι) : ℂ := (ρ i : ℂ) * v i
    have hv : ‖v‖ = 1 := hA.eigenvectorBasis.orthonormal.1 k
    have hvsum : ∑ i, ‖v i‖ ^ 2 = 1 := by
      rw [← EuclideanSpace.norm_sq_eq, hv, one_pow]
    have hnorm : (∑ i, ‖u i‖ ^ 2 / δ i) = 1 := by
      have hu' (i : ι) : ‖u i‖ ^ 2 / δ i = ‖v i‖ ^ 2 := by
        simp only [u, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ i),
          mul_pow, hρsq]
        exact mul_div_cancel_left₀ _ (hδ i).ne'
      simpa only [hu'] using hvsum
    have he (s : ι) : (∑ t, (H s t : ℂ) * u t) =
        Complex.I * (hA.eigenvalues k : ℂ) / (δ s : ℂ) * u s := by
      have hv' := congrFun (hA.mulVec_eigenvectorBasis k) s
      have hs : (ρ s : ℂ) ≠ 0 := by exact_mod_cast (hρ s).ne'
      have hd : (δ s : ℂ) ≠ 0 := by exact_mod_cast (hδ s).ne'
      have hsq : (ρ s : ℂ) ^ 2 = δ s := by exact_mod_cast hρsq s
      have hline : -Complex.I * (ρ s : ℂ) * (∑ t, (H s t : ℂ) * u t) =
          (hA.eigenvalues k : ℂ) * v s := by
        change (∑ t, A s t * v t) = ((hA.eigenvalues k : ℝ) : ℂ) * v s at hv'
        rw [Finset.mul_sum, ← hv']
        apply Finset.sum_congr rfl
        intro t _
        unfold A u
        simp only [Matrix.of_apply]
        ring
      apply mul_left_cancel₀ (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) hs)
      rw [hline]
      unfold u
      have hi : -Complex.I * Complex.I = 1 := by rw [neg_mul, Complex.I_mul_I, neg_neg]
      calc
        _ = ((-Complex.I) * Complex.I) * ((hA.eigenvalues k : ℂ) * v s) *
              ((ρ s : ℂ) ^ 2 / (δ s : ℂ)) := by rw [hi, hsq, div_self hd, one_mul, mul_one]
        _ = _ := by ring
    have he2 := scaled_csc_eigenvalue_bound x δ u (hA.eigenvalues k) hδ hmax hsep hnorm he
    have hpi : 43 / 2 < ((3 / 2 : ℝ) * Real.pi) ^ 2 := by
      nlinarith only [Real.pi_gt_d2, sq_nonneg (Real.pi - 3.14)]
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    exact he2.trans hpi.le
  have hAop : ‖A‖ ≤ (3 / 2 : ℝ) * Real.pi := by
    rw [hA.spectral_theorem, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul, l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr (fun k => by simpa using heigen k)
  let d (i : ι) : ℂ := star (b i) / (ρ i : ℂ)
  let V : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm d
  let Y : EuclideanSpace ℂ ι := (EuclideanSpace.equiv ι ℂ).symm (A *ᵥ d)
  have hvNorm : ‖V‖ ^ 2 = ∑ i, ‖b i‖ ^ 2 / δ i := by
    rw [EuclideanSpace.norm_sq_eq]
    apply Finset.sum_congr rfl
    intro i _
    change ‖d i‖ ^ 2 = _
    simp [d, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hρ i),
      div_pow, hρsq]
  have hy : ‖Y‖ ≤ ‖A‖ * ‖V‖ := by
    have hv : V.ofLp = d := rfl
    have h := A.l2_opNorm_mulVec V
    change ‖(EuclideanSpace.equiv ι ℂ).symm (A *ᵥ V.ofLp)‖ ≤ ‖A‖ * ‖V‖ at h
    rw [hv] at h
    exact h
  have hinner : inner ℂ V Y =
      (-Complex.I * (Real.pi : ℂ)) *
        ∑ i, ∑ j, b i * star (b j) * (realCosecant (x i - x j) : ℂ) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    change star d ⬝ᵥ (A *ᵥ d) = _
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hi : (ρ i : ℂ) ≠ 0 := by exact_mod_cast (hρ i).ne'
    have hj : (ρ j : ℂ) ≠ 0 := by exact_mod_cast (hρ j).ne'
    simp only [d, A, Matrix.of_apply, H, scaledCsc, Complex.ofReal_mul,
      Complex.star_def, map_div₀, Complex.conj_conj, Complex.conj_ofReal]
    field_simp [hi, hj]
  have hcauchy : ‖inner ℂ V Y‖ ≤ ‖V‖ * ‖Y‖ := norm_inner_le_norm V Y
  have hbound := hcauchy.trans
    (mul_le_mul_of_nonneg_left (hy.trans (mul_le_mul_of_nonneg_right hAop (norm_nonneg V))) (norm_nonneg V))
  rw [hinner, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos Real.pi_pos] at hbound
  apply le_of_mul_le_mul_left (a := Real.pi) _ Real.pi_pos
  rw [← hvNorm]
  convert hbound using 1
  ring

/-- The unconditional all-range Brun–Titchmarsh bound with coefficient two. -/
theorem b29_unconditional : SharpBounds.target_pred 2 :=
  b29_of_small_radius_cosecant small_radius_cosecant_hilbert

#print axioms small_radius_cosecant_hilbert
#print axioms b29_unconditional

end ModeFiveSelberg
end

namespace SharpBounds

theorem target_bound : B21BtSmallModulusQX13Bound (2 : ℝ) :=
  b21_of_b29 ModeFiveSelberg.b29_unconditional

#print axioms target_bound

end SharpBounds

import Mathlib.Data.Nat.Totient
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Finset.Max
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Pomerance (1977) upper bound exponent `θ` on the count of
    composite Lehmer totient numbers `≤ x`:
    `#{n ≤ x : ¬ Prime n ∧ φ(n) ∣ (n - 1)} ≤ C * x^θ * (log x)^(3/4)` (Pomerance 1977: `θ = 1/2`). -/
def B22LehmerTotientCountPomeranceBound (θ : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 2 ≤ x →
    (((Finset.Icc 2 (Nat.floor x)).filter (fun n => ¬ Nat.Prime n ∧ Nat.totient n ∣ (n - 1))).card : ℝ) ≤
      C * x ^ θ * (Real.log x) ^ ((3 : ℝ) / 4)

end SharpBounds

namespace LehmerTotient

/-- The two congruences attached to a divisor of a Lehmer candidate force a
single residue class modulo the divisor times its totient. -/
theorem divisor_residue {m n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    (hm₁ : m ∣ n₁) (hm₂ : m ∣ n₂)
    (h₁ : n₁.totient ∣ n₁ - 1) (h₂ : n₂.totient ∣ n₂ - 1) :
    n₁ ≡ n₂ [MOD (m * m.totient)] := by
  have ht₁ := (Nat.totient_dvd_of_dvd hm₁).trans h₁
  have ht₂ := (Nat.totient_dvd_of_dvd hm₂).trans h₂
  have hg₁ : m.gcd m.totient ∣ n₁ := (Nat.gcd_dvd_left _ _).trans hm₁
  have hg₂ : m.gcd m.totient ∣ n₁ - 1 := (Nat.gcd_dvd_right _ _).trans ht₁
  have hg : m.gcd m.totient = 1 := by
    have hone : m.gcd m.totient ∣ 1 := by
      convert Nat.dvd_sub hg₁ hg₂ using 1; omega
    exact Nat.dvd_one.mp hone
  have hmlcm : m.lcm m.totient = m * m.totient := by
    simpa [hg] using (Nat.gcd_mul_lcm m m.totient)
  have hd (a b : ℕ) (ha : 2 ≤ a) (hab : a ≤ b)
      (hma : m ∣ a) (hmb : m ∣ b)
      (hta : m.totient ∣ a - 1) (htb : m.totient ∣ b - 1) :
      a ≡ b [MOD (m * m.totient)] := by
    apply (Nat.modEq_iff_dvd' hab).mpr
    rw [← hmlcm]
    apply Nat.lcm_dvd (Nat.dvd_sub hmb hma)
    convert Nat.dvd_sub htb hta using 1; omega
  rcases le_total n₁ n₂ with h | h
  · exact hd n₁ n₂ hn₁ h hm₁ hm₂ ht₁ ht₂
  · exact (hd n₂ n₁ hn₂ h hm₂ hm₁ ht₂ ht₁).symm

/-- With the given divisor fixed, the integer quotients distinguish every
candidate, including for a finite range that starts at two. -/
theorem fixed_divisor_card (X m : ℕ) :
    ((Finset.Icc 2 X).filter fun n =>
      ¬ n.Prime ∧ n.totient ∣ n - 1 ∧ m ∣ n).card ≤ X / (m * m.totient) + 1 := by
  classical
  let M := m * m.totient
  let s := (Finset.Icc 2 X).filter fun n =>
    ¬ n.Prime ∧ n.totient ∣ n - 1 ∧ m ∣ n
  have hcard : s.card ≤ (Finset.range (X / M + 1)).card := by
    apply Finset.card_le_card_of_injOn (fun n : ℕ => n / M)
    · intro n hn
      have hin := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hin.2))
    · intro a ha b hb hab
      have h₁ := Finset.mem_filter.mp ha
      have h₂ := Finset.mem_filter.mp hb
      have hmod : a % M = b % M :=
        divisor_residue (Finset.mem_Icc.mp h₁.1).1 (Finset.mem_Icc.mp h₂.1).1
          h₁.2.2.2 h₂.2.2.2 h₁.2.2.1 h₂.2.2.1
      have ha' := Nat.mod_add_div a M
      have hb' := Nat.mod_add_div b M
      change a / M = b / M at hab
      rw [hmod, hab, hb'] at ha'
      exact ha'.symm
  simpa [M, s] using hcard

/-- Prime factors are listed from largest to smallest. For each factor, the
product of the smaller factors bounds its size up to the same constant. -/
def HasBoundedFactorSteps (C : ℝ) : List ℕ → Prop
  | [] => True
  | p :: ps => 1 ≤ p ∧ (p : ℝ) ≤ C * (ps.prod : ℝ) ∧ HasBoundedFactorSteps C ps

/-- An interval of multiplicative width C below any target up to the full
product contains a divisor of that product. -/
theorem choose_divisor_near {C : ℝ} (hC : 1 ≤ C) (ps : List ℕ)
    (hps : HasBoundedFactorSteps C ps) (y : ℝ) (hy : 1 ≤ y)
    (hyprod : y ≤ (ps.prod : ℝ)) :
    ∃ m : ℕ, m ∣ ps.prod ∧ 0 < m ∧ (m : ℝ) ≤ y ∧ y ≤ C * (m : ℝ) := by
  induction ps generalizing y with
  | nil =>
    simp only [List.prod_nil, Nat.cast_one] at hyprod
    exact ⟨1, dvd_rfl, by decide, by simpa using hy, by simpa using hyprod.trans hC⟩
  | cons p ps ih =>
    obtain ⟨hp, hpBound, hps⟩ := hps
    have hpR : (1 : ℝ) ≤ p := by exact_mod_cast hp
    have hpPos : (0 : ℝ) < p := zero_lt_one.trans_le hpR
    simp only [List.prod_cons, Nat.cast_mul] at hyprod ⊢
    by_cases hyTail : y ≤ (ps.prod : ℝ)
    · obtain ⟨m, hm, hmpos, hmy, hym⟩ := ih hps y hy hyTail
      exact ⟨m, hm.trans (dvd_mul_left _ _), hmpos, hmy, hym⟩
    · by_cases hpy : (p : ℝ) ≤ y
      · have hd : 1 ≤ y / (p : ℝ) := (le_div_iff₀ hpPos).mpr (by simpa using hpy)
        have hdTail : y / (p : ℝ) ≤ (ps.prod : ℝ) :=
          (div_le_iff₀ hpPos).mpr (by simpa only [mul_comm] using hyprod)
        obtain ⟨m, hm, hmpos, hmy, hym⟩ := ih hps _ hd hdTail
        refine ⟨p * m, Nat.mul_dvd_mul_left _ hm, Nat.mul_pos hp hmpos, ?_, ?_⟩
        · rw [Nat.cast_mul, mul_comm]
          exact (le_div_iff₀ hpPos).mp hmy
        · rw [Nat.cast_mul]
          simpa only [mul_left_comm, mul_assoc, mul_comm] using
            (div_le_iff₀ hpPos).mp hym
      · exact ⟨ps.prod, dvd_mul_left _ _, by
          have hpos : (0 : ℝ) < C * (ps.prod : ℝ) := (zero_lt_one.trans_le hpR).trans_le hpBound
          have hCpos : 0 < C := zero_lt_one.trans_le hC
          have hpos := (mul_pos_iff_of_pos_left hCpos).mp hpos
          exact_mod_cast hpos, le_of_lt (lt_of_not_ge hyTail),
          (le_of_lt (lt_of_not_ge hpy)).trans hpBound⟩

open Finset

private theorem one_sub_sum_le_prod (s : Finset ℕ) (f : ℕ → ℚ)
    (hf : ∀ p ∈ s, 0 ≤ f p ∧ f p ≤ 1) :
    1 - ∑ p ∈ s, f p ≤ ∏ p ∈ s, (1 - f p) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    have hp' := hf p (mem_insert_self p s)
    have hs : ∀ q ∈ s, 0 ≤ f q ∧ f q ≤ 1 := fun q hq => hf q (mem_insert_of_mem hq)
    have hsum : 0 ≤ ∑ q ∈ s, f q := sum_nonneg fun q hq => (hs q hq).1
    have hmul := mul_le_mul_of_nonneg_left (ih hs) (sub_nonneg.mpr hp'.2)
    rw [sum_insert hp, prod_insert hp]
    nlinarith [mul_nonneg hp'.1 hsum]

/-- A proper coprime factorization of a Lehmer candidate forces the
smallest prime in its remaining factor to be small relative to the prefix. -/
theorem min_prime_of_remaining_factor {m u k p : ℕ} (hm : 0 < m) (hu : 1 < u)
    (hk : 2 ≤ k) (hcop : m.Coprime u)
    (heq : k * (m * u).totient + 1 = m * u)
    (hp : 0 < p) (hmin : ∀ q ∈ u.primeFactors, p ≤ q) :
    p < u.primeFactors.card * (m + 1) := by
  rw [Nat.totient_mul hcop, ← mul_assoc] at heq
  let a := k * m.totient
  change a * u.totient + 1 = m * u at heq
  have ha : m < a := by
    by_contra! h
    have ht : u.totient + 1 ≤ u := Nat.totient_lt _ hu
    have ha2 : 2 ≤ a := by
      exact le_trans (Nat.mul_le_mul_right 1 hk) (Nat.mul_le_mul_left k (Nat.totient_pos.mpr hm))
    have hleft := Nat.mul_le_mul_left a ht
    have hright := Nat.mul_le_mul_right u h
    rw [Nat.mul_add, Nat.mul_one] at hleft
    omega
  have hpQ : (0 : ℚ) < p := by exact_mod_cast hp
  have huQ : (0 : ℚ) < u := by exact_mod_cast (show 0 < u by omega)
  have hA : (m : ℚ) + 1 ≤ a := by exact_mod_cast ha
  have hapos : (0 : ℚ) < a := by positivity
  have hmQ : (0 : ℚ) ≤ m := by positivity
  have hprod := one_sub_sum_le_prod u.primeFactors (fun q => (q : ℚ)⁻¹) (by
    intro q hq
    have hq1 : (1 : ℚ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq).one_le
    exact ⟨by positivity, inv_le_one_of_one_le₀ hq1⟩)
  have hsum : (∑ q ∈ u.primeFactors, (q : ℚ)⁻¹) ≤ (u.primeFactors.card : ℚ) / p := by
    have h := sum_le_sum (s := u.primeFactors) fun q hq => by
      have hpq : (p : ℚ) ≤ (q : ℚ) := by exact_mod_cast hmin q hq
      exact (inv_le_inv₀ (hpQ.trans_le hpq) hpQ).2 hpq
    simpa [div_eq_mul_inv] using h
  have hfrac : 1 - (u.primeFactors.card : ℚ) / p ≤ (u.totient : ℚ) / u := by
    rw [Nat.totient_eq_mul_prod_factors, mul_div_cancel_left₀ _ huQ.ne']
    linarith
  have htot : (a : ℚ) * (u.totient : ℚ) + 1 = (m : ℚ) * (u : ℚ) := by exact_mod_cast heq
  have hratio : (u.totient : ℚ) / u < (m : ℚ) / a := by
    apply (div_lt_div_iff₀ huQ hapos).2
    linarith
  have hmratio : (m : ℚ) / a ≤ (m : ℚ) / (m + 1) :=
    div_le_div_of_nonneg_left hmQ (by positivity) hA
  have hmid : 1 / ((m : ℚ) + 1) < (u.primeFactors.card : ℚ) / p := by
    have h := hfrac.trans_lt (hratio.trans_le hmratio)
    have hm1 : (m : ℚ) + 1 ≠ 0 := by positivity
    have he : 1 - (m : ℚ) / (m + 1) = 1 / (m + 1) := by
      field_simp
      ring
    linarith
  have h := (div_lt_div_iff₀ (show (0 : ℚ) < (m : ℚ) + 1 by positivity) hpQ).1 hmid
  exact_mod_cast (by simpa using h : (p : ℚ) < (u.primeFactors.card : ℚ) * ((m : ℚ) + 1))

/-- A divisor interval which covers every candidate gives a finite sum for the
count. A cutoff accounts for small candidates before using the interval. -/
theorem count_of_divisor_cover (X cutoff : ℕ) (ds : Finset ℕ)
    (hcover : ∀ n ∈ Finset.Icc 2 X, ¬ n.Prime → n.totient ∣ n - 1 →
      cutoff < n → ∃ m ∈ ds, m ∣ n) :
    ((Finset.Icc 2 X).filter fun n => ¬ n.Prime ∧ n.totient ∣ n - 1).card ≤
      cutoff + ∑ m ∈ ds, (X / (m * m.totient) + 1) := by
  classical
  let fiber := fun m => (Finset.Icc 2 X).filter fun n =>
    ¬ n.Prime ∧ n.totient ∣ n - 1 ∧ m ∣ n
  let S := (Finset.Icc 2 X).filter fun n => ¬ n.Prime ∧ n.totient ∣ n - 1
  let U := Finset.Icc 1 cutoff ∪ ds.biUnion fiber
  have hsub : S ⊆ U := by
    intro n hn
    have h := Finset.mem_filter.mp hn
    by_cases hsmall : n ≤ cutoff
    · have hlow := (Finset.mem_Icc.mp h.1).1
      exact Finset.mem_union_left _ (Finset.mem_Icc.mpr
        ⟨(by omega : 1 ≤ n), hsmall⟩)
    · obtain ⟨m, hm, hmd⟩ := hcover n h.1 h.2.1 h.2.2 (Nat.lt_of_not_ge hsmall)
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨m, hm, Finset.mem_filter.mpr ⟨h.1, h.2.1, h.2.2, hmd⟩⟩)
  calc
    S.card ≤ U.card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 cutoff).card + (ds.biUnion fiber).card := Finset.card_union_le _ _
    _ ≤ cutoff + ∑ m ∈ ds, (X / (m * m.totient) + 1) := by
      rw [Nat.card_Icc]
      simp only [Nat.add_sub_cancel]
      exact Nat.add_le_add_left (Finset.card_biUnion_le.trans
        (Finset.sum_le_sum fun m _ => fixed_divisor_card X m)) cutoff

private theorem factor_steps_of_finset (C : ℝ) (s : Finset ℕ)
    (hpos : ∀ p ∈ s, 1 ≤ p)
    (hstep : ∀ p ∈ s, (p : ℝ) ≤ C * ((∏ q ∈ s.filter (· < p), q : ℕ) : ℝ)) :
    ∃ ps : List ℕ, ps.prod = ∏ p ∈ s, p ∧ HasBoundedFactorSteps C ps := by
  classical
  induction s using Finset.induction_on_max with
  | empty => exact ⟨[], by simp, trivial⟩
  | insert p s hmax ih =>
    have hp : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    have hsStep (q : ℕ) (hq : q ∈ s) :
        (q : ℝ) ≤ C * ((∏ a ∈ s.filter (· < q), a : ℕ) : ℝ) := by
      simpa only [filter_insert, ite_eq_right ((hmax q hq).asymm)] using
        hstep q (mem_insert_of_mem hq)
    obtain ⟨ps, hps, hsteps⟩ := ih (fun q hq => hpos q (mem_insert_of_mem hq)) hsStep
    refine ⟨p :: ps, by simp [prod_insert hp, hps], hpos p (mem_insert_self _ _), ?_, hsteps⟩
    rw [hps]
    simpa only [filter_insert, lt_irrefl, ite_false, filter_true_of_mem hmax] using
      hstep p (mem_insert_self _ _)

theorem squarefree_of_lehmer {n : ℕ} (hn : 2 ≤ n) (hd : n.totient ∣ n - 1) :
    Squarefree n := by
  apply Nat.squarefree_iff_prime_squarefree.mpr
  intro p hp hpd
  have hpn := (dvd_mul_right p p).trans hpd
  have ht := Nat.totient_dvd_of_dvd hpd
  rw [← pow_two, show (2 : ℕ) = 1 + 1 by decide, Nat.totient_prime_pow_succ hp, pow_one] at ht
  have hn1 := ((dvd_mul_right p (p - 1)).trans ht).trans hd
  have hone := Nat.dvd_sub hpn hn1
  rw [show n - (n - 1) = 1 by omega] at hone
  exact hp.not_dvd_one hone

private theorem lehmer_quotient {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (hd : n.totient ∣ n - 1) : ∃ k : ℕ, 2 ≤ k ∧ k * n.totient + 1 = n := by
  obtain ⟨k, hk⟩ := hd
  have heq : k * n.totient + 1 = n := by rw [mul_comm, ← hk]; omega
  refine ⟨k, ?_, heq⟩
  by_contra! h
  have hk01 : k = 0 ∨ k = 1 := by omega
  rcases hk01 with rfl | rfl
  · simp at heq
    omega
  · exact hnp ((Nat.totient_eq_iff_prime (by omega)).mp (by simpa using hk.symm))

/-- Every composite Lehmer candidate has a divisor within a factor of twice
its distinct-prime count below any target between one and the candidate. -/
theorem choose_lehmer_divisor_near {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (hd : n.totient ∣ n - 1) (y : ℝ) (hy : 1 ≤ y) (hyn : y ≤ n) :
    ∃ m : ℕ, m ∣ n ∧ 0 < m ∧ (m : ℝ) ≤ y ∧ y ≤ (2 * n.primeFactors.card : ℝ) * m := by
  have hsq := squarefree_of_lehmer hn hd
  obtain ⟨k, hk, heq⟩ := lehmer_quotient hn hnp hd
  let s := n.primeFactors
  have hsProd : (∏ p ∈ s, p) = n := Nat.prod_primeFactors_of_squarefree hsq
  have hsPos (p : ℕ) (hp : p ∈ s) : 1 ≤ p := (Nat.prime_of_mem_primeFactors hp).one_le
  have hsNonempty : 0 < s.card := by
    by_contra! h
    have hempty : s = ∅ := card_eq_zero.mp (by omega)
    simp [hempty] at hsProd
    omega
  let C : ℝ := 2 * (s.card : ℝ)
  have hC : 1 ≤ C := by
    have h : (1 : ℝ) ≤ s.card := by exact_mod_cast hsNonempty
    dsimp [C]
    linarith
  obtain ⟨ps, hps, hsteps⟩ := factor_steps_of_finset C s hsPos (by
    intro p hp
    let lo := s.filter (· < p)
    let hi := s.filter (fun q => ¬ q < p)
    let m := ∏ q ∈ lo, q
    let u := ∏ q ∈ hi, q
    have hm : 0 < m := prod_pos fun q hq => Nat.pos_of_mem_primeFactors (mem_filter.mp hq).1
    have hmu : m * u = n := (prod_filter_mul_prod_filter_not s (· < p) (fun q => q)).trans hsProd
    have hh : p ∈ hi := mem_filter.mpr ⟨hp, lt_irrefl p⟩
    have hup : p ∣ u := dvd_prod_of_mem (fun q => q) hh
    have hu : 1 < u := by
      have hu0 : 0 < u := prod_pos fun q hq => Nat.pos_of_mem_primeFactors (mem_filter.mp hq).1
      exact (Nat.prime_of_mem_primeFactors hp).one_lt.trans_le (Nat.le_of_dvd hu0 hup)
    have huSet : u.primeFactors = hi :=
      Nat.primeFactors_prod fun q hq => Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1
    have hhcard : u.primeFactors.card ≤ s.card := by rw [huSet]; exact card_filter_le _ _
    have hmin : ∀ q ∈ u.primeFactors, p ≤ q := by
      rw [huSet]
      intro q hq
      exact Nat.le_of_not_gt (mem_filter.mp hq).2
    have hsqmu : Squarefree (m * u) := hmu ▸ hsq
    have hcap := min_prime_of_remaining_factor hm hu hk (Nat.coprime_of_squarefree_mul hsqmu)
      (hmu ▸ heq) (Nat.pos_of_mem_primeFactors hp) hmin
    have hm2 : m + 1 ≤ 2 * m := by omega
    have hbound : p ≤ (2 * s.card) * m := calc
      p ≤ u.primeFactors.card * (m + 1) := hcap.le
      _ ≤ s.card * (2 * m) := Nat.mul_le_mul hhcard hm2
      _ = (2 * s.card) * m := by ring
    change (p : ℝ) ≤ C * (m : ℝ)
    dsimp [C]
    exact_mod_cast hbound)
  have he : ps.prod = n := hps.trans hsProd
  have hyps : y ≤ (ps.prod : ℝ) := he ▸ hyn
  simpa only [he] using (choose_divisor_near hC ps hsteps y hy hyps)

private theorem prod_odd_ratio_sq (s : Finset ℕ)
    (hs : ∀ p ∈ s, 3 ≤ p ∧ p % 2 = 1) :
    (∏ p ∈ s, ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) ≤ 2 * (s.card : ℝ) + 1 := by
  classical
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s hmax ih =>
    have hp : p ∉ s := fun h => (lt_irrefl p) (hmax p h)
    have hpp := hs p (mem_insert_self _ _)
    have htail (q : ℕ) (hq : q ∈ s) := hs q (mem_insert_of_mem hq)
    have hcard : s.card ≤ (p - 3) / 2 := by
      rw [← card_range ((p - 3) / 2)]
      apply Finset.card_le_card_of_injOn (fun q : ℕ => (q - 3) / 2)
      · intro q hq
        have hlt := hmax q hq
        have hq' := htail q hq
        change (q - 3) / 2 ∈ Finset.range ((p - 3) / 2)
        exact mem_range.mpr (by omega)
      · intro q hq r hr h
        have hq' := htail q hq
        have hr' := htail r hr
        change (q - 3) / 2 = (r - 3) / 2 at h
        omega
    have hpc : 2 * s.card + 3 ≤ p := by omega
    let K : ℝ := s.card
    have hK : 0 ≤ K := by positivity
    have hpR : 2 * K + 3 ≤ (p : ℝ) := by
      dsimp [K]
      exact_mod_cast hpc
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hK2 : 0 < 2 * K + 2 := by positivity
    have hK1 : 0 < 2 * K + 1 := by positivity
    have hr : (p : ℝ) / ((p : ℝ) - 1) ≤ (2 * K + 3) / (2 * K + 2) := by
      apply (div_le_div_iff₀ hp1 hK2).2
      nlinarith
    have hrsq := pow_le_pow_left₀ (show 0 ≤ (p : ℝ) / ((p : ℝ) - 1) by positivity) hr 2
    rw [prod_insert hp, card_insert_of_notMem hp, Nat.cast_add, Nat.cast_one]
    change ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * _ ≤ 2 * (K + 1) + 1
    calc
      _ ≤ ((2 * K + 3) / (2 * K + 2)) ^ 2 * (2 * K + 1) :=
        mul_le_mul hrsq (ih htail) (prod_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
      _ ≤ 2 * (K + 1) + 1 := by
        rw [div_pow, div_mul_eq_mul_div]
        apply (div_le_iff₀ (sq_pos_of_pos hK2)).2
        nlinarith

/-- The squared Euler ratio is bounded using just the spacing of odd
integers. No prime-distribution estimate is needed. -/
theorem totient_ratio_sq_le_of_odd {n : ℕ} (hn : 0 < n) (ho : Odd n) :
    ((n : ℝ) / n.totient) ^ 2 ≤ 2 * (n.primeFactors.card : ℝ) + 1 := by
  have hpOdd (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ≤ p ∧ p % 2 = 1 := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 := hpp.two_le
    have hd := Nat.dvd_of_mem_primeFactors hp
    have hpO : Odd p := by
      rcases hd with ⟨q, hq⟩
      rw [hq, Nat.odd_mul] at ho
      exact ho.1
    have hm := Nat.odd_iff.mp hpO
    omega
  have hf := Nat.totient_mul_prod_primeFactors n
  have hc : (n.totient : ℝ) * (∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ) * (∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ)) := by
    simpa only [Nat.cast_mul, Nat.cast_prod] using congrArg (fun a : ℕ => (a : ℝ)) hf
  have hsub : (∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ)) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    apply prod_congr rfl
    intro p hp
    exact Nat.cast_sub (Nat.pos_of_mem_primeFactors hp)
  have hden : 0 < ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
    apply prod_pos
    intro p hp
    have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast (hpOdd p hp).1
    linarith
  have htot : (0 : ℝ) < n.totient := by exact_mod_cast Nat.totient_pos.mpr hn
  rw [hsub] at hc
  have hr : (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, (p : ℝ) / ((p : ℝ) - 1) := by
    rw [prod_div_distrib]
    apply (div_eq_div_iff htot.ne' hden.ne').2
    simpa only [mul_comm] using hc.symm
  rw [hr, ← prod_pow]
  exact prod_odd_ratio_sq _ hpOdd

theorem three_pow_card_le_of_odd {n : ℕ} (ho : Odd n) :
    3 ^ n.primeFactors.card ≤ n := by
  have hp (p : ℕ) (hp : p ∈ n.primeFactors) : 3 ≤ p := by
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 := hpp.two_le
    obtain ⟨q, hq⟩ := Nat.dvd_of_mem_primeFactors hp
    rw [hq, Nat.odd_mul] at ho
    have hm := Nat.odd_iff.mp ho.1
    omega
  calc
    3 ^ n.primeFactors.card = ∏ p ∈ n.primeFactors, (3 : ℕ) := (prod_const _).symm
    _ ≤ ∏ p ∈ n.primeFactors, p := prod_le_prod hp
    _ ≤ n := Nat.le_of_dvd (show 0 < n by obtain ⟨a, ha⟩ := ho; omega) n.prod_primeFactors_dvd

theorem odd_of_lehmer_composite {n : ℕ} (hn : 2 ≤ n) (hnp : ¬ n.Prime)
    (hd : n.totient ∣ n - 1) : Odd n := by
  have hn2 : 2 < n := Nat.lt_of_le_of_ne hn (fun he => hnp (he ▸ Nat.prime_two))
  have he := Nat.totient_even hn2
  have he' : 2 ∣ n - 1 := (even_iff_two_dvd.mp he).trans hd
  exact Nat.odd_iff.mpr (by omega)

private theorem sum_inv_sq_le (s : Finset ℕ) {a b : ℕ} (ha : 0 < a)
    (hs : s ⊆ Ico a b) : ∑ m ∈ s, (1 : ℝ) / (m : ℝ)^2 ≤ 2 / (a : ℝ) := by
  by_cases hab : a ≤ b
  · let f : ℕ → ℝ := fun m => (1 : ℝ) / (m : ℝ)
    calc
      _ ≤ ∑ m ∈ Ico a b, (1 : ℝ) / (m : ℝ)^2 :=
        sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by positivity)
      _ ≤ ∑ m ∈ Ico a b, 2 * (f m - f (m + 1)) := by
        apply sum_le_sum
        intro m hm
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast ha.trans_le (mem_Ico.mp hm).1
        have hmR : (0 : ℝ) < m := zero_lt_one.trans_le hm1
        dsimp [f]
        rw [Nat.cast_add, Nat.cast_one]
        field_simp [hmR, show (0 : ℝ) < (m : ℝ) + 1 by positivity]
        nlinarith
      _ = 2 * (f a - f b) := by
        rw [← mul_sum, sum_Ico_eq_sub _ hab, sum_range_sub', sum_range_sub']
        ring
      _ ≤ 2 / (a : ℝ) := by
        have hf : 0 ≤ f b := by dsimp [f]; positivity
        dsimp [f] at *
        simp only [div_eq_mul_inv, one_mul] at *
        linarith
  · have he : Ico a b = ∅ := Ico_eq_empty_of_le (by omega)
    have hs0 : s = ∅ := by simpa [he] using hs
    simp only [hs0, sum_empty]
    positivity

/-- Sum the CRT counts over an odd divisor interval using uniform bounds
for the prime-factor count and the Euler ratio. -/
theorem count_from_uniform_bounds (X : ℕ) {Y C B : ℝ} (hY : 1 ≤ Y) (hC : 0 < C)
    (hB : 0 ≤ B)
    (hcard : ∀ n ∈ Icc 2 X, ¬ n.Prime → n.totient ∣ n - 1 → 2 * (n.primeFactors.card : ℝ) ≤ C)
    (hratio : ∀ m : ℕ, 0 < m → Odd m → (m : ℝ) ≤ Y → (m : ℝ) / m.totient ≤ B) :
    (((Finset.Icc 2 X).filter fun n => ¬ n.Prime ∧ n.totient ∣ n - 1).card : ℝ) ≤
      2 * Y + 2 * (X : ℝ) * B * C / Y := by
  classical
  have hY0 := zero_lt_one.trans_le hY
  let a := ⌈Y/C⌉₊
  let b := ⌊Y⌋₊ + 1
  let ds := (Ico a b).filter Odd
  have ha : 0 < a := Nat.ceil_pos.mpr (div_pos hY0 hC)
  have hYcap : Y / C ≤ (a : ℝ) := Nat.le_ceil _
  have hcover : ∀ n ∈ Icc 2 X, ¬ n.Prime → n.totient ∣ n - 1 →
      ⌊Y⌋₊ < n → ∃ m ∈ ds, m ∣ n := by
    intro n hn hnp hd hlt
    have hn2 := (mem_Icc.mp hn).1
    have hYn : Y ≤ (n : ℝ) := le_of_lt ((Nat.floor_lt hY0.le).mp hlt)
    obtain ⟨m, hmd, hmpos, hmY, hYm⟩ := choose_lehmer_divisor_near hn2 hnp hd Y hY hYn
    have hcM := mul_le_mul_of_nonneg_right (hcard n hn hnp hd) (Nat.cast_nonneg m)
    have hmA : a ≤ m := Nat.ceil_le.mpr ((div_le_iff₀ hC).2
      (by rw [mul_comm]; exact hYm.trans hcM))
    have hmo : Odd m := by
      have ho := odd_of_lehmer_composite hn2 hnp hd
      obtain ⟨k, hk⟩ := hmd
      rw [hk, Nat.odd_mul] at ho
      exact ho.1
    have hmb : m < b := Nat.lt_succ_of_le ((Nat.le_floor_iff hY0.le).mpr hmY)
    exact ⟨m, mem_filter.mpr ⟨mem_Ico.mpr ⟨hmA, hmb⟩, hmo⟩, hmd⟩
  have hh := count_of_divisor_cover X ⌊Y⌋₊ ds hcover
  have hhR : (((Icc 2 X).filter fun n => ¬ n.Prime ∧ n.totient ∣ n - 1).card : ℝ) ≤
      (⌊Y⌋₊ : ℝ) + ∑ m ∈ ds, ((X / (m * m.totient) : ℕ) : ℝ) + (ds.card : ℝ) := by
    rw [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, mul_one, ← add_assoc] at hh
    exact_mod_cast hh
  have hds : (ds.card : ℝ) ≤ Y := by
    have hss : ds ⊆ Icc 1 ⌊Y⌋₊ := by
      intro m hm
      have h := mem_Ico.mp (mem_filter.mp hm).1
      change a ≤ m ∧ m < ⌊Y⌋₊ + 1 at h
      exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hcard := card_le_card hss
    rw [Nat.card_Icc, Nat.add_sub_cancel] at hcard
    exact (by exact_mod_cast hcard : (ds.card : ℝ) ≤ (⌊Y⌋₊ : ℝ)).trans (Nat.floor_le hY0.le)
  have hpoint (m : ℕ) (hm : m ∈ ds) :
      ((X / (m * m.totient) : ℕ) : ℝ) ≤ (X : ℝ) * B * ((1 : ℝ) / (m : ℝ)^2) := by
    have him := mem_Ico.mp (mem_filter.mp hm).1
    have hmpos : 0 < m := ha.trans_le him.1
    have hmR : (0 : ℝ) < m := by exact_mod_cast hmpos
    have htR : (0 : ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hmpos
    have hmy : (m : ℝ) ≤ Y := by
      apply (Nat.le_floor_iff hY0.le).mp
      exact Nat.le_of_lt_succ him.2
    have hr := hratio m hmpos (mem_filter.mp hm).2 hmy
    calc
      _ ≤ (X : ℝ) / ((m : ℝ) * m.totient) := by simpa only [Nat.cast_mul] using Nat.cast_div_le (m := X) (n := m*m.totient)
      _ = (X : ℝ) * ((m : ℝ) / m.totient) * ((1 : ℝ) / (m : ℝ)^2) := by
        field_simp
      _ ≤ _ := by gcongr
  have hsInv := sum_inv_sq_le ds ha (fun _ h => (mem_filter.mp h).1)
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hInv : (2 : ℝ) / a ≤ 2 * C / Y := by
    apply (div_le_div_iff₀ haR hY0).2
    have hYa := (div_le_iff₀ hC).mp hYcap
    nlinarith
  have hsumB : (∑ m ∈ ds, ((X / (m * m.totient) : ℕ) : ℝ)) ≤
      (X : ℝ) * B * (2 * C / Y) := calc
    _ ≤ ∑ m ∈ ds, (X : ℝ) * B * ((1 : ℝ) / (m : ℝ)^2) := sum_le_sum hpoint
    _ = _ := (mul_sum _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hsInv.trans hInv)
      (mul_nonneg (Nat.cast_nonneg X) hB)
  have he : (X : ℝ) * B * (2 * C / Y) = 2 * (X : ℝ) * B * C / Y := by ring
  rw [he] at hsumB
  linarith [Nat.floor_le hY0.le]

private theorem card_primeFactors_le_of_odd {x : ℝ} {n : ℕ}
    (hno : Odd n) (hnx : (n : ℝ) ≤ x) :
    (n.primeFactors.card : ℝ) ≤ 2 * Real.log x := by
  have hp : (3 : ℝ)^n.primeFactors.card ≤ x := by
    apply le_trans _ hnx
    exact_mod_cast three_pow_card_le_of_odd hno
  have hl := Real.log_le_log (by positivity) hp
  rw [Real.log_pow] at hl
  have hl3 : (1 : ℝ) / 2 ≤ Real.log 3 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 3)
    norm_num at h
    linarith
  have hK : (0 : ℝ) ≤ n.primeFactors.card := by positivity
  nlinarith [mul_nonneg hK (sub_nonneg.mpr hl3)]

theorem pomerance_count (x : ℝ) (hx : 2 ≤ x) :
    (((Icc 2 ⌊x⌋₊).filter fun n => ¬ n.Prime ∧ n.totient ∣ n - 1).card : ℝ) ≤
      78 * x ^ ((1 : ℝ) / 2) * Real.log x ^ ((3 : ℝ) / 4) := by
  have hx0 : 0 < x := by linarith
  have hxlog : (1 : ℝ) / 2 ≤ Real.log x := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
    have h' := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
    norm_num at h
    linarith
  let L : ℝ := Real.log x + 1
  have hL : 1 ≤ L := by dsimp [L]; linarith
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  let Y : ℝ := x ^ ((1 : ℝ) / 2) * L ^ ((3 : ℝ) / 4)
  let C : ℝ := 4 * L
  let B : ℝ := 3 * Real.sqrt L
  have hY : 1 ≤ Y := by
    change 1 ≤ x^((1 : ℝ) / 2) * L^((3 : ℝ) / 4)
    exact one_le_mul_of_one_le_of_one_le
      (Real.one_le_rpow (by linarith) (by norm_num)) (Real.one_le_rpow hL (by norm_num))
  have hY0 := zero_lt_one.trans_le hY
  have hC : 0 < C := by dsimp [C]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let A := (((Icc 2 ⌊x⌋₊).filter fun n => ¬ n.Prime ∧ n.totient ∣ n - 1).card : ℝ)
  have hA : A ≤ 26 * Y := by
    by_cases hYx : Y ≤ x
    · have h := count_from_uniform_bounds ⌊x⌋₊ hY hC hB (by
        intro n hn hnp hnd
        have hno := odd_of_lehmer_composite (mem_Icc.mp hn).1 hnp hnd
        have hnx := (Nat.le_floor_iff hx0.le).mp (mem_Icc.mp hn).2
        have hc := card_primeFactors_le_of_odd hno hnx
        dsimp [C, L]
        linarith) (by
        intro m hm hmo hmY
        have hmx := hmY.trans hYx
        have hc := card_primeFactors_le_of_odd hmo hmx
        have hsq := totient_ratio_sq_le_of_odd hm hmo
        have hBsq : B ^ 2 = 9 * L := by
          dsimp [B]
          rw [mul_pow, Real.sq_sqrt hL0.le]
          norm_num
        apply (pow_le_pow_iff_left₀ (by positivity) hB (by decide : (2 : ℕ) ≠ 0)).1
        rw [hBsq]
        dsimp [L]
        linarith)
      have hLpow : L^((3 : ℝ)/4) * L^((3 : ℝ)/4) = L * Real.sqrt L := calc
        _ = L ^ (((3 : ℝ)/4) + ((3 : ℝ)/4)) := (Real.rpow_add hL0 _ _).symm
        _ = L ^ (1 + ((1 : ℝ)/2)) := by congr 1; norm_num
        _ = _ := by rw [Real.rpow_add hL0, Real.rpow_one, ← Real.sqrt_eq_rpow]
      have hxpow : x^((1 : ℝ)/2) * x^((1 : ℝ)/2) = x := by
        rw [← Real.rpow_add hx0, show (1 : ℝ)/2 + 1/2 = 1 by norm_num, Real.rpow_one]
      have hYY : Y * Y = x * L * Real.sqrt L := calc
        _ = (x^((1 : ℝ)/2) * x^((1 : ℝ)/2)) * (L^((3 : ℝ)/4) * L^((3 : ℝ)/4)) := by
          dsimp [Y]
          ring
        _ = _ := by rw [hxpow, hLpow]; ring
      have hterm : 2 * x * B * C / Y = 24 * Y := by
        apply (div_eq_iff hY0.ne').2
        calc
          _ = 24 * (x * L * Real.sqrt L) := by dsimp [B, C]; ring
          _ = _ := by rw [← hYY]; ring
      calc
        A ≤ 2 * Y + 2 * (⌊x⌋₊ : ℝ) * B * C / Y := h
        _ ≤ 2 * Y + 2 * x * B * C / Y := by
          gcongr
          exact Nat.floor_le hx0.le
        _ = 26 * Y := by rw [hterm]; ring
    · have hAX : A ≤ x := by
        apply le_trans _ (Nat.floor_le hx0.le)
        have hc := card_le_card (filter_subset (fun n => ¬ n.Prime ∧ n.totient ∣ n - 1) (Icc 2 ⌊x⌋₊))
        rw [Nat.card_Icc] at hc
        dsimp [A]
        exact_mod_cast (by omega : ((Icc 2 ⌊x⌋₊).filter fun n => ¬ n.Prime ∧ n.totient ∣ n - 1).card ≤ ⌊x⌋₊)
      linarith
  have hLlog : L ≤ 3 * Real.log x := by dsimp [L]; linarith
  have hlog0 : 0 ≤ Real.log x := by linarith
  have hLpow : L ^ ((3 : ℝ) / 4) ≤ 3 * Real.log x ^ ((3 : ℝ) / 4) := calc
    _ ≤ (3 * Real.log x) ^ ((3 : ℝ) / 4) := Real.rpow_le_rpow hL0.le hLlog (by norm_num)
    _ = (3 : ℝ) ^ ((3 : ℝ) / 4) * Real.log x ^ ((3 : ℝ) / 4) := Real.mul_rpow (by norm_num) hlog0
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) (by norm_num))
      (Real.rpow_nonneg hlog0 _)
  calc
    A ≤ 26 * Y := hA
    _ ≤ 26 * (x^((1 : ℝ)/2) * (3 * Real.log x^((3 : ℝ)/4))) := by
      dsimp [Y]
      gcongr
    _ = _ := by ring

end LehmerTotient

namespace SharpBounds

theorem target_bound : B22LehmerTotientCountPomeranceBound (1 / 2) :=
  ⟨78, by norm_num, LehmerTotient.pomerance_count⟩

set_option pp.fullNames true in
#print axioms target_bound

end SharpBounds

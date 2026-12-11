module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.SumPrimeReciprocals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

public section
open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: natural density `A(2)` of abundant numbers (`σ(n) > 2n`)
    lies in a certified rational interval `[lo, hi]` (`lo, hi : ℚ`) of width `(hi : ℝ) - (lo : ℝ) ≤ W` (Kobayashi 2010: `3.04e-5`). -/
def B12AbundantNumberDensityWidthBound (W : ℝ) : Prop :=
  ∃ (A2 : ℝ) (lo hi : ℚ),
    Filter.Tendsto
      (fun N : ℕ => (((Finset.Icc 1 N).filter (fun n => 2 * n < ∑ d ∈ n.divisors, d)).card : ℝ) / (N : ℝ))
      Filter.atTop (nhds A2) ∧
    (lo : ℝ) ≤ A2 ∧ A2 ≤ (hi : ℝ) ∧ (hi : ℝ) - (lo : ℝ) ≤ W

open Finset Filter ArithmeticFunction
open scoped Topology
noncomputable section

private def mult (d m : ℕ) : ℝ := if d ∣ m then 1 else 0
private def mass (B : ℕ) := ∑ p ∈ B.primesBelow, (1:ℝ) / p
private def hits (B m : ℕ) := ∑ p ∈ B.primesBelow, mult p m

private theorem unbounded_mass (M : ℝ) : ∃ B, M < mass B := by
  by_contra! h
  apply not_summable_one_div_on_primes
  apply summable_of_sum_range_le (c := M)
  · intro n
    simp only [Set.indicator, Set.mem_ofPred_eq]
    split <;> positivity
  · intro B
    simpa only [mass, Nat.primesBelow, sum_filter, Set.indicator, Set.mem_ofPred_eq] using h B

private theorem multiples (d N : ℕ) :
    ∑ m ∈ Icc 1 N, mult d m = ((N/d : ℕ) : ℝ) := by
  simp only [mult, sum_boole, ← Nat.card_multiples' N d]
  congr 2
  ext m
  simp only [mem_filter, mem_Icc, mem_range]
  omega

private theorem first_moment (B N : ℕ) :
    (N:ℝ)*mass B - B.primesBelow.card ≤ ∑ m ∈ Icc 1 N, hits B m := by
  unfold hits mass
  rw [sum_comm, mul_sum, sub_le_iff_le_add]
  have hc : (B.primesBelow.card:ℝ) = ∑ _p ∈ B.primesBelow, (1:ℝ) := by simp
  rw [hc, ← sum_add_distrib]
  apply sum_le_sum
  intro p hp
  rw [multiples, mul_one_div]
  have h := (Nat.prime_of_mem_primesBelow hp).pos
  rw [div_le_iff₀ (by exact_mod_cast h : (0:ℝ) < p)]
  exact_mod_cast ((Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self (N/p))).le

private theorem joint (N p q : ℕ) (hp : p.Prime) (hq : q.Prime) :
    ∑ m ∈ Icc 1 N, mult p m * mult q m ≤
      (N:ℝ) * (1/p) * (1/q) + if q = p then (N:ℝ)*(1/p) else 0 := by
  by_cases he : q = p
  · subst q
    have hh (m : ℕ) : mult p m * mult p m = mult p m := by
      unfold mult; split <;> norm_num
    simp only [hh, multiples, ↓reduceIte, mul_one_div]
    exact (Nat.cast_div_le).trans (le_add_of_nonneg_left (by positivity))
  rw [ite_eq_right he, add_zero]
  have hc := (Nat.coprime_primes hp hq).mpr (Ne.symm he)
  have hh (m : ℕ) : mult p m * mult q m = mult (p*q) m := by
    have h : p*q ∣ m ↔ p ∣ m ∧ q ∣ m :=
      ⟨fun z => ⟨dvd_trans (dvd_mul_right _ _) z, dvd_trans (dvd_mul_left _ _) z⟩,
       fun z => hc.mul_dvd_of_dvd_of_dvd z.1 z.2⟩
    simp only [mult, h]
    split_ifs <;> first | norm_num; done | tauto
  simp_rw [hh]
  rw [multiples, mul_one_div, mul_one_div, ← div_mul_eq_div_div]
  simpa only [Nat.cast_mul] using (Nat.cast_div_le (m := N) (n := p*q) (α := ℝ))

private theorem second_moment (B N : ℕ) :
    ∑ m ∈ Icc 1 N, hits B m ^ 2 ≤ (N:ℝ)*mass B*mass B + N*mass B := by
  let P := B.primesBelow
  calc
    _ = ∑ p ∈ P, ∑ q ∈ P, ∑ m ∈ Icc 1 N, mult p m * mult q m := by
      simp only [hits, P, pow_two, sum_mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_comm
    _ ≤ ∑ p ∈ P, ∑ q ∈ P, ((N:ℝ)*(1/p)*(1/q) + if q = p then (N:ℝ)*(1/p) else 0) :=
      sum_le_sum fun p hp => sum_le_sum fun q hq => joint N p q
        (Nat.prime_of_mem_primesBelow hp) (Nat.prime_of_mem_primesBelow hq)
    _ = _ := by
      have inner (p : ℕ) (hp : p ∈ P) :
          (∑ q ∈ P, ((N:ℝ)*(1/p)*(1/q) + if q = p then (N:ℝ)*(1/p) else 0)) =
            (N:ℝ)*(1/p)*mass B + (N:ℝ)*(1/p) := by
        rw [sum_add_distrib, ← mul_sum, sum_ite_eq', ite_eq_left hp]
        rfl
      rw [sum_congr rfl inner, sum_add_distrib, ← sum_mul, ← mul_sum]
      rfl

private theorem variance (B N : ℕ) (hN : B.primesBelow.card ≤ N) :
    ∑ m ∈ Icc 1 N, (hits B m - mass B)^2 ≤ 3 * N * mass B := by
  have hS : 0 ≤ mass B := sum_nonneg fun _ _ => by positivity
  have l := first_moment B N
  have h : (B.primesBelow.card:ℝ) ≤ N := by exact_mod_cast hN
  simp only [sub_sq, sum_add_distrib, sum_sub_distrib, ← sum_mul, ← mul_sum, sum_const,
    Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  nlinarith only [second_moment B N, mul_le_mul_of_nonneg_right l hS,
    mul_le_mul_of_nonneg_right h hS]

-- The same reciprocal-square tail bounds the square factors and the average
-- truncation error for the abundancy index.
private theorem tail (D N : ℕ) (hD : 0 < D) :
    ∑ d ∈ Ioc D N, (1:ℝ)/d^2 ≤ 1/(D:ℝ) := by
  by_cases h : D ≤ N
  · suffices (∑ d ∈ Ioc D N, (1:ℝ)/d^2) + 1/(N:ℝ) ≤ 1/(D:ℝ) from
      (le_add_of_nonneg_right (by positivity)).trans this
    induction N, h using Nat.le_induction with
    | base => simp only [Ioc_self, sum_empty, zero_add, le_refl]
    | succ n hn ih =>
      have hpos : (0:ℝ) < n := by exact_mod_cast hD.trans_le hn
      have est : (1:ℝ)/((n:ℝ)+1)^2 + 1/((n:ℝ)+1) ≤ 1/(n:ℝ) := by
        field_simp
        linarith
      rw [sum_Ioc_succ_top hn, Nat.cast_succ, add_assoc]
      exact (add_le_add_right est _).trans ih
  · rw [Ioc_eq_empty_of_le (by omega), sum_empty]
    positivity

private theorem squares (B N : ℕ) :
    ∑ m ∈ Icc 1 N, ∑ p ∈ B.primesBelow, mult (p*p) m ≤ N := by
  rw [sum_comm]
  calc
    _ ≤ ∑ p ∈ B.primesBelow, (N:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum
      intro p _
      rw [multiples, mul_one_div]
      simpa only [Nat.cast_mul, pow_two] using (Nat.cast_div_le (m := N) (n := p*p) (α := ℝ))
    _ ≤ ∑ p ∈ Ioc 1 B, (N:ℝ)*(1/(p:ℝ)^2) := by
      apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => by positivity)
      intro p hp
      obtain ⟨hlt,hp⟩ := Nat.mem_primesBelow.mp hp
      exact mem_Ioc.mpr ⟨hp.one_lt,hlt.le⟩
    _ ≤ _ := by
      rw [← mul_sum]
      simpa using mul_le_mul_of_nonneg_left (tail 1 B (by decide)) (Nat.cast_nonneg N : (0:ℝ) ≤ N)

private def ratio (m : ℕ) : ℝ := (sigma 1 m : ℝ) / m
private def near (B m : ℕ) : Prop := 2 < ratio m ∧ (ratio m - 2) * (B:ℝ)^2 ≤ 1

private theorem scale (p k : ℕ) (hp : p.Prime) (hc : ¬ p ∣ k) :
    ratio (p*k) * p = ratio k * (p+1) := by
  have h : sigma 1 p = p+1 := by
    rw [sigma_one_apply, hp.divisors, sum_pair hp.ne_one.symm, Nat.add_comm]
  have hk : k ≠ 0 := fun hz => hc (hz.symm ▸ dvd_zero _)
  have hp0 := hp.pos
  unfold ratio
  rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hc), h]
  push_cast
  field_simp

private theorem separated {p q k B : ℕ} (hp : p ∈ B.primesBelow) (hq : q ∈ B.primesBelow)
    (cp : ¬ p ∣ k) (cq : ¬ q ∣ k) (ap : near B (p*k)) (aq : near B (q*k)) (lt : p < q) :
    False := by
  obtain ⟨pb, pp⟩ := Nat.mem_primesBelow.mp hp
  obtain ⟨qb, pq⟩ := Nat.mem_primesBelow.mp hq
  have lt' : (p:ℝ)+1 ≤ q := by exact_mod_cast lt
  have bound : (p:ℝ)*(q+1) ≤ (B:ℝ)^2 := by
    rw [pow_two]
    gcongr; exact_mod_cast (by omega : q + 1 ≤ B)
  have h1 := (mul_le_mul_of_nonneg_left bound (sub_nonneg.mpr ap.1.le)).trans ap.2
  have h2 := mul_lt_mul_of_pos_right aq.1
    (show (0:ℝ) < q * ((p:ℝ)+1) from mul_pos (by exact_mod_cast pq.pos) (by positivity))
  have eq : ratio (p*k) * p * (q+1) = ratio (q*k) * q * (p+1) := by
    rw [scale p k pp cp, scale q k pq cq]
    ring
  linarith only [h1,h2,eq,lt']

-- Deleting a prime that occurs just once is injective on near-threshold incidences.
private def good (B m p : ℕ) : Prop := near B m ∧ p ∣ m ∧ ¬ p ∣ m/p

private theorem injection (B N : ℕ) :
    (∑ m ∈ Icc 1 N, ∑ p ∈ B.primesBelow, if good B m p then (1:ℝ) else 0) ≤ N := by
  let T := ((Icc 1 N) ×ˢ B.primesBelow).filter (fun x => good B x.1 x.2)
  have bound : T.card ≤ (Icc 1 N).card := by
    apply card_le_card_of_injOn (fun x => x.1 / x.2)
    · rintro ⟨m,p⟩ hm
      obtain ⟨hm, ha, hd, hc⟩ := mem_filter.mp hm
      obtain ⟨hm',hp⟩ := mem_product.mp hm
      obtain ⟨lo,hi⟩ := mem_Icc.mp hm'
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd lo hd)
        (Nat.prime_of_mem_primesBelow hp).pos, (Nat.div_le_self _ _).trans hi⟩
    · rintro ⟨m,p⟩ hm ⟨n,q⟩ hn h
      obtain ⟨hm, ha, hd, hc⟩ := mem_filter.mp hm
      obtain ⟨hn, hb, he, hf⟩ := mem_filter.mp hn
      have hp := (mem_product.mp hm).2
      have hq := (mem_product.mp hn).2
      change m/p = n/q at h
      have m1 : p*(m/p) = m := Nat.mul_div_cancel' hd
      have n1 : q*(m/p) = n := h.symm ▸ Nat.mul_div_cancel' he
      have u : near B (p*(m/p)) := m1.symm ▸ ha
      have v : near B (q*(m/p)) := n1.symm ▸ hb
      have cq : ¬ q ∣ m/p := by rw [h]; exact hf
      rcases lt_trichotomy p q with lt | eq | gt
      · exact (separated hp hq hc cq u v lt).elim
      · subst q; exact Prod.ext (m1.symm.trans n1) rfl
      · exact (separated hq hp cq hc v u gt).elim
  rw [Nat.card_Icc, Nat.add_sub_cancel] at bound
  have h : (T.card : ℝ) ≤ N := by exact_mod_cast bound
  unfold T at h
  rw [← sum_boole, sum_product] at h
  exact h

private theorem weighted (B N : ℕ) :
    (∑ m ∈ Icc 1 N, if near B m then hits B m else 0) ≤ 2*N := by
  refine le_trans (b := (∑ m ∈ Icc 1 N, ∑ p ∈ B.primesBelow,
      if good B m p then (1:ℝ) else 0) + ∑ m ∈ Icc 1 N, ∑ p ∈ B.primesBelow, mult (p*p) m)
    ?_ (by rw [two_mul]; exact add_le_add (injection B N) (squares B N))
  rw [← sum_add_distrib]
  refine sum_le_sum fun m _ => ?_
  rw [← sum_add_distrib]
  by_cases hm : near B m
  · rw [ite_eq_left hm]
    apply sum_le_sum
    intro p hp
    by_cases h : p ∣ m
    · by_cases h' : p ∣ m/p
      · have h2 : p*p ∣ m := (Nat.mul_dvd_mul_left p h').trans (Nat.mul_div_cancel' h).dvd
        simp [mult, good, h, h', h2]
      · simp only [mult, good, h, h', hm, not_false_eq_true, and_self, ↓reduceIte]
        split <;> norm_num
    · simp only [mult, good, h, false_and, and_false, ↓reduceIte, zero_add]
      split <;> norm_num
  · rw [ite_eq_right hm]
    apply sum_nonneg
    intro p _
    unfold mult
    split_ifs <;> norm_num

private theorem near_bound (B N : ℕ) (hN : B.primesBelow.card ≤ N) (hB : 0 < mass B) :
    (∑ m ∈ Icc 1 N, if near B m then (1:ℝ) else 0) * mass B ≤ 7*N := by
  have h := sum_le_sum (s := Icc 1 N) (f := fun m =>
      (if near B m then (1:ℝ) else 0) * mass B * mass B)
      (g := fun m => (hits B m - mass B)^2 +
        (if near B m then hits B m else 0) * (2 * mass B)) (by
    intro m _
    split
    · nlinarith only [sq_nonneg (hits B m)]
    · rw [zero_mul, zero_mul, zero_mul, add_zero]; exact sq_nonneg _)
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, ← sum_mul] at h
  apply le_of_mul_le_mul_right _ hB
  linarith only [h, variance B N hN,
    mul_le_mul_of_nonneg_right (weighted B N) (show 0 ≤ 2 * mass B by positivity)]

private def part (D m : ℕ) := ∑ d ∈ Ioc 0 D, mult d m / (d:ℝ)

private theorem full (m N : ℕ) (hm : 0 < m) (hle : m ≤ N) : ratio m = part N m := by
  have hd : (Ioc 0 N).filter (fun d => d ∣ m) = m.divisors := by
    ext d
    rw [mem_filter, mem_Ioc, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hm.ne'⟩, fun h => ⟨⟨Nat.pos_of_dvd_of_pos h.1 hm,
      (Nat.le_of_dvd hm h.1).trans hle⟩, h.1⟩⟩
  have hpart : part N m = ∑ d ∈ m.divisors, (1:ℝ)/d := by
    rw [← hd, sum_filter]
    unfold part mult
    apply sum_congr rfl
    intro d _
    split <;> simp only [zero_div]
  rw [ratio, sigma_one_apply, ← Nat.sum_div_divisors m (fun d => d), Nat.cast_sum, hpart,
    div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro d hd'
  have hp := Nat.pos_of_mem_divisors hd'
  rw [Nat.cast_div (Nat.mem_divisors.mp hd').1 (by positivity)]
  field_simp

private theorem diff (m D N : ℕ) (hm : m ∈ Icc 1 N) (hle : D ≤ N) :
    ratio m - part D m = ∑ d ∈ Ioc D N, mult d m / (d:ℝ) := by
  obtain ⟨lo,hi⟩ := mem_Icc.mp hm
  rw [full m N lo hi, sub_eq_iff_eq_add, add_comm]
  exact (sum_Ioc_consecutive _ (Nat.zero_le _) hle).symm

private theorem error_sum (D N : ℕ) (hD : 0 < D) (hle : D ≤ N) :
    ∑ m ∈ Icc 1 N, (ratio m - part D m) ≤ (N:ℝ) * (1/(D:ℝ)) := by
  rw [sum_congr rfl (fun m hm => diff m D N hm hle), sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tail D N hD) (Nat.cast_nonneg N))
  rw [mul_sum]
  apply sum_le_sum
  intro d hd
  simp only [div_eq_mul_inv, ← sum_mul, multiples]
  have h := mul_le_mul_of_nonneg_right (Nat.cast_div_le (m := N) (n := d) (α := ℝ))
    (inv_nonneg.mpr (Nat.cast_nonneg d))
  simpa only [div_eq_mul_inv, mul_assoc, one_mul, inv_pow, pow_two, mul_inv_rev] using h

private def freq (D d : ℕ) (c : ℝ) (N : ℕ) :=
  (∑ m ∈ Icc 1 N, if c < part D m then mult d m else 0) / (N:ℝ)

private theorem div_limit (d : ℕ) (hd : 0 < d) :
    Tendsto (fun N : ℕ => ((N/d : ℕ):ℝ) / N) atTop (𝓝 (1/(d:ℝ))) := by
  have h1 : Tendsto (fun N : ℕ => 1/(d:ℝ) - 1/(N:ℝ)) atTop (𝓝 (1/(d:ℝ))) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := 1/(d:ℝ))).sub
      (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with N hN
    have h : (N:ℝ) < (d:ℝ)*(((N/d : ℕ):ℝ)+1) := by exact_mod_cast Nat.lt_mul_div_succ N hd
    field_simp
    linarith
  · filter_upwards [eventually_gt_atTop 0] with N hN
    field_simp
    exact_mod_cast Nat.div_mul_le_self N d

-- Inclusion-exclusion on divisibility by D+1 gives a limit for each finite cutoff.
private theorem freq_limit (D d : ℕ) (hd : 0 < d) (c : ℝ) :
    ∃ x, Tendsto (freq D d c) atTop (𝓝 x) := by
  induction D generalizing d c with
  | zero =>
    by_cases h : c < 0
    · refine ⟨1/(d:ℝ), ?_⟩
      unfold freq
      simpa only [freq, part, Ioc_self, sum_empty, h, ↓reduceIte, multiples] using div_limit d hd
    · refine ⟨0, ?_⟩
      unfold freq
      simp only [part, Ioc_self, sum_empty, h, ↓reduceIte, sum_const_zero, zero_div]
      exact tendsto_const_nhds
  | succ D ih =>
    let l := Nat.lcm d (D+1)
    have hl : 0 < l := Nat.lcm_pos hd (Nat.succ_pos D)
    obtain ⟨a,ha⟩ := ih d hd c
    obtain ⟨b,hb⟩ := ih l hl (c - 1/((D+1:ℕ):ℝ))
    obtain ⟨z,hz⟩ := ih l hl c
    refine ⟨a+b-z, ((ha.add hb).sub hz).congr fun N => ?_⟩
    simp only [freq, ← add_div, ← sub_div, ← sum_add_distrib, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun m _ => ?_
    have step : part (D+1) m = part D m + mult (D+1) m / ((D+1:ℕ):ℝ) :=
      sum_Ioc_succ_top (Nat.zero_le D) _
    rw [step]
    by_cases h : D+1 ∣ m
    · have eq : mult l m = mult d m := by simp only [mult, l, Nat.lcm_dvd_iff, h, and_true]
      rw [eq, show mult (D+1) m = 1 by simp [mult,h]]
      simp only [sub_lt_iff_lt_add]
      ring
    · have eq : mult l m = 0 := by simp [mult,l,Nat.lcm_dvd_iff,h]
      rw [eq, show mult (D+1) m = 0 by simp [mult,h]]
      simp only [zero_div, add_zero, ite_self, sub_zero]

private def rate (N : ℕ) :=
  (∑ m ∈ Icc 1 N, if 2 < ratio m then (1:ℝ) else 0) / (N:ℝ)

private theorem approximate (B D N : ℕ) (hB : 0 < mass B) (hD : 0 < D)
    (hN : B.primesBelow.card ≤ N) (hle : D ≤ N) :
    freq D 1 2 N ≤ rate N ∧ rate N ≤ freq D 1 2 N + (7/mass B + (B:ℝ)^2/D) := by
  have pos : (0:ℝ) < N := by exact_mod_cast hD.trans_le hle
  have lo (m : ℕ) (hm : m ∈ Icc 1 N) : part D m ≤ ratio m := by
    rw [← sub_nonneg, diff m D N hm hle]
    apply sum_nonneg
    intro d _
    unfold mult
    split <;> positivity
  have one (m : ℕ) : mult 1 m = 1 := by simp [mult]
  unfold freq rate
  simp only [one]
  constructor
  · apply div_le_div_of_nonneg_right _ pos.le
    refine sum_le_sum fun m hm => ?_
    by_cases h : 2 < part D m
    · simp only [h, h.trans_le (lo m hm), ↓reduceIte, le_refl]
    · rw [ite_eq_right h]; split <;> norm_num
  · have pointwise (m : ℕ) (hm : m ∈ Icc 1 N) :
        (if 2 < ratio m then (1:ℝ) else 0) ≤
          (if 2 < part D m then (1:ℝ) else 0) +
          ((if near B m then (1:ℝ) else 0) + (ratio m - part D m) * (B:ℝ)^2) := by
      have h := mul_nonneg (sub_nonneg.mpr (lo m hm)) (sq_nonneg (B:ℝ))
      by_cases hr : 2 < ratio m
      · rw [ite_eq_left hr]
        by_cases ht : 2 < part D m
        · rw [ite_eq_left ht]; split <;> linarith
        rw [ite_eq_right ht, zero_add]
        by_cases hn : near B m
        · rw [ite_eq_left hn]; linarith
        rw [ite_eq_right hn, zero_add]
        have hu : 1 < (ratio m - 2) * (B:ℝ)^2 := lt_of_not_ge fun u => hn ⟨hr,u⟩
        exact hu.le.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
      · rw [ite_eq_right hr]
        split_ifs <;> linarith
    have h := sum_le_sum pointwise
    rw [sum_add_distrib, sum_add_distrib, ← sum_mul] at h
    have near' : (∑ m ∈ Icc 1 N, if near B m then (1:ℝ) else 0) ≤ (7*N) / mass B :=
      (le_div_iff₀ hB).mpr (near_bound B N hN hB)
    rw [div_le_iff₀ pos, add_mul, div_mul_cancel₀ _ pos.ne']
    refine h.trans (add_le_add le_rfl ((add_le_add near'
      (mul_le_mul_of_nonneg_right (error_sum D N hD hle) (sq_nonneg (B:ℝ)))).trans ?_))
    exact le_of_eq (by ring)

private theorem converge : ∃ x, Tendsto rate atTop (𝓝 x) := by
  apply cauchySeq_tendsto_of_complete
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨B,hB⟩ := unbounded_mass (28 / ε)
  have pos := lt_trans (by positivity : (0:ℝ) < 28 / ε) hB
  have small : 7 / mass B < ε/4 := by
    rw [div_lt_iff₀ pos]
    linarith only [(div_lt_iff₀ hε).mp hB]
  obtain ⟨D,hD⟩ := exists_nat_gt (4 * (B:ℝ)^2 / ε)
  have dpos : (0:ℝ) < D := lt_of_le_of_lt (by positivity) hD
  have small' : (B:ℝ)^2 / D < ε/4 := by
    rw [div_lt_iff₀ dpos]
    linarith only [(div_lt_iff₀ hε).mp hD]
  obtain ⟨x,lim⟩ := freq_limit D 1 (by decide) 2
  obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp lim.cauchySeq (ε/2) (by positivity)
  refine ⟨M + B.primesBelow.card + D, ?_⟩
  intro m hm n hn
  have hd : 0 < D := by exact_mod_cast dpos
  obtain ⟨lm,um⟩ := approximate B D m pos hd (by omega) (by omega)
  obtain ⟨ln,un⟩ := approximate B D n pos hd (by omega) (by omega)
  have hmn := hM m (by omega) n (by omega)
  rw [Real.dist_eq, abs_lt] at hmn ⊢
  constructor <;> linarith

private theorem abundant_density : ∃ x, Tendsto
    (fun N : ℕ => (((Icc 1 N).filter (fun n => 2*n < ∑ d ∈ n.divisors, d)).card : ℝ) / (N:ℝ))
      atTop (𝓝 x) := by
  obtain ⟨x,hx⟩ := converge
  refine ⟨x, hx.congr fun N => ?_⟩
  unfold rate
  rw [sum_boole]
  congr 3
  ext m
  rw [mem_filter, mem_filter]
  refine and_congr_right fun hm => ?_
  have hm' : (0:ℝ) < m := by exact_mod_cast (mem_Icc.mp hm).1
  rw [ratio, lt_div_iff₀ hm', sigma_one_apply]
  norm_cast

end

-- The predicate quantifies the endpoints existentially. Density existence
-- therefore suffices for every strictly positive requested width.
theorem every_positive_width {W : ℝ} (hW : 0 < W) :
    B12AbundantNumberDensityWidthBound W := by
  obtain ⟨x,hx⟩ := abundant_density
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (show x-W/2 < x by linarith)
  obtain ⟨u,hu,hu'⟩ := exists_rat_btwn (show x < x+W/2 by linarith)
  exact ⟨x,l,u,hx,hl'.le,hu.le,by linarith⟩

theorem target_bound : B12AbundantNumberDensityWidthBound (1/1000000000000) :=
  every_positive_width (by norm_num)

end SharpBounds

#print axioms SharpBounds.target_bound

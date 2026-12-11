import Mathlib.Basic.Real.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24ErdosMoserMoreeBernoulliBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24ErdosMoserMoreeBernoulliBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/b24-erdos-moser-moree-bernoulli/ (exclude .lake/) -/


namespace SharpBounds

/-- Moree–te Riele–Urbanowicz divisibility criterion for Erdős–Moser solutions `∑_{j=1}^{m-1} j^k = m^k`
    (`C = 1` exact). -/
def B24ErdosMoserMoreeBernoulliBound (C : ℝ) : Prop :=
  C = 1 ∧
  ∀ m k : ℕ, 4 ≤ m → 1 ≤ k →
    (∑ j ∈ Finset.Icc 1 (m - 1), j ^ k) = m ^ k →
      2 ∣ k ∧ ∀ p : ℕ, Nat.Prime p → p ∣ m → ¬ ((p - 1) ∣ k)

private theorem sum_ico_from_one {A : Type*} [AddCommMonoid A]
    (f : ℕ → A) (h : f 0 = 0) (m : ℕ) :
    (∑ j ∈ Finset.Ico 1 m, f j) = ∑ j ∈ Finset.range m, f j := by
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp hj).2
  · intro j hj hn
    have hj' := Finset.mem_range.mp hj
    have hz : j = 0 := by
      by_contra hne
      exact hn (Finset.mem_Ico.mpr ⟨by omega, hj'⟩)
    simpa only [hz] using h

private theorem erdos_moser_even (m k : ℕ) (hm : 3 < m) (_hk : 1 ≤ k)
    (h : (∑ j ∈ Finset.range m, j ^ k) = m^k) : 2 ∣ k := by
  by_contra hne
  have ho : Odd k := Nat.odd_iff.mpr (by omega)
  let R := ZMod (m - 1)
  have hs0 := congrArg (fun a : ℕ => (a : R)) h
  push_cast at hs0
  have hz : ((m - 1 : ℕ) : R) = 0 := ZMod.natCast_self _
  have hm1 : (m : R) = 1 := by
    have he : (m - 1) + 1 = m := by omega
    have hh := congrArg (fun a : ℕ => (a : R)) he
    push_cast at hh
    rw [hz, zero_add] at hh
    exact hh.symm
  have hs : (∑ j ∈ Finset.range m, (j : R)^k) = 1 := by
    simpa only [hm1, one_pow] using hs0
  have href : (∑ j ∈ Finset.range m, ((m - 1 - j : ℕ) : R)^k) =
      ∑ j ∈ Finset.range m, (j : R)^k :=
    Finset.sum_range_reflect (fun j : ℕ => (j : R)^k) m
  have hh : (∑ j ∈ Finset.range m, ((m - 1 - j : ℕ) : R)^k) =
      ∑ j ∈ Finset.range m, -((j : R)^k) := by
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := Finset.mem_range.mp hj
    have he : ((m-1-j : ℕ) : R) = -(j : R) := by
      rw [Nat.cast_sub (show j ≤ m-1 by omega), hz, zero_sub]
    rw [he, ho.neg_pow]
  rw [hh, Finset.sum_neg_distrib, hs] at href
  have hd := ZMod.neg_one_eq_one_iff.mp href
  omega


private theorem sum_blocks {R : Type*} [AddCommMonoid R] (f : ℕ → R) (t q : ℕ) :
    (∑ j ∈ Finset.range (t*q), f j) =
      ∑ i ∈ Finset.range t, ∑ j ∈ Finset.range q, f (i*q+j) := by
  induction t with
  | zero => simp only [zero_mul, Finset.range_zero, Finset.sum_empty]
  | succ t ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]

private theorem pow_add_sq_zero {R : Type*} [CommRing R] (x z : R) (hz : z*z = 0) (k : ℕ) :
    (x+z)^(k+1) = x^(k+1) + ((k : R)+1)*x^k*z := by
  induction k with
  | zero => simp only [pow_one, pow_zero, Nat.cast_zero, zero_add, one_mul]
  | succ k ih =>
    simp only [pow_succ (x+z) (k+1), ih, Nat.cast_succ, pow_succ x]
    calc
      _ = (x^k*x*x + ((k : R)+1+1)*(x^k*x)*z) + ((k : R)+1)*x^k*(z*z) := by ring
      _ = _ := by rw [hz, mul_zero, add_zero]

private theorem prime_block_base {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (hd : (p-1) ∣ k) : p ∣ (∑ j ∈ Finset.range p, j^k) + 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  apply (ZMod.natCast_eq_zero_iff _ _).1
  push_cast
  have hsum : (∑ j ∈ Finset.range p, (j : ZMod p)^k) =
      ∑ _ ∈ Finset.Ico 1 p, (1 : ZMod p) := by
    rw [← sum_ico_from_one (fun j : ℕ => (j : ZMod p)^k) (by simp only [Nat.cast_zero, zero_pow hk.ne'])]
    apply Finset.sum_congr rfl
    intro j hj
    obtain ⟨hj₁,hj₂⟩ := Finset.mem_Ico.mp hj
    have hne : (j : ZMod p) ≠ 0 := fun hz =>
      (not_le_of_gt hj₂) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).1 hz))
    obtain ⟨l, hl⟩ := hd
    rw [hl, pow_mul, ZMod.pow_card_sub_one_eq_one hne, one_pow]
  rw [hsum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
  rw [Nat.cast_sub hp.one_le, Nat.cast_one, ZMod.natCast_self, zero_sub, neg_add_cancel]

private theorem prime_block {p k : ℕ} (hp : p.Prime) (hk : 0 < k)
    (heven : 2 ∣ k) (hd : (p-1) ∣ k) (a : ℕ) :
    p^(a+1) ∣ (∑ j ∈ Finset.range (p^(a+1)), j^k) + p^a := by
  induction a with
  | zero =>
    simpa only [zero_add, pow_one, pow_zero] using prime_block_base hp hk hd
  | succ a ih =>
    let q : ℕ := p^(a+1)
    let R := ZMod (p*q)
    change p^(a+1+1) ∣ (∑ j ∈ Finset.range (p^(a+1+1)), j^k) + q
    rw [pow_succ' p (a+1)]
    apply (ZMod.natCast_eq_zero_iff _ _).1
    push_cast
    have hpq : (p : R)*(q : R) = 0 := by rw [← Nat.cast_mul, ZMod.natCast_self]
    have hqcast : (q : R) = (p : R) * (p : R)^a := by
      have h := congrArg (fun n : ℕ => (n : R)) (show q = p*p^a by exact pow_succ' p a)
      exact h.trans (by push_cast; rfl)
    have hsquare : (q : R)*(q : R) = 0 := by
      calc
        _ = ((p : R)*(q : R)) * (p : R)^a := by
          conv_lhs => arg 1; rw [hqcast]
          ring
        _ = _ := by rw [hpq, zero_mul]
    have hprev := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.mul_dvd_mul_left p ih)
    change (((p * ((∑ j ∈ Finset.range q, j^k) + p^a) : ℕ) : R)) = 0 at hprev
    push_cast at hprev
    have hcoef : p ∣ k * ∑ i ∈ Finset.range p, i := by
      obtain ⟨l, hl⟩ := heven
      rw [hl, show 2*l*(∑ i ∈ Finset.range p, i) = l*((∑ i ∈ Finset.range p, i)*2) by ring,
        Finset.sum_range_id_mul_two]
      exact dvd_mul_of_dvd_right (dvd_mul_right p (p-1)) l
    have hvanish : (k : R) * (∑ i ∈ Finset.range p, (i : R)) * (q : R) = 0 := by
      obtain ⟨v,hv⟩ := hcoef
      have hc := congrArg (fun b : ℕ => (b : R)) hv
      push_cast at hc
      calc
        _ = ((p : R)*(q : R)) * (v : R) := by rw [hc]; ring
        _ = _ := by rw [hpq, zero_mul]
    have hsum : (∑ j ∈ Finset.range (p*q), (j : R)^k) =
        (p : R) * (∑ j ∈ Finset.range q, (j : R)^k) := by
      rw [sum_blocks, Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      calc
        _ = ∑ i ∈ Finset.range p,
            ((j : R)^k + (i : R)*((k : R)*(j : R)^(k-1)*(q : R))) := by
          apply Finset.sum_congr rfl
          intro i _
          have hh : ((i : R)*(q : R))*((i : R)*(q : R)) = 0 := by
            calc
              _ = (i : R)^2 * ((q : R)*(q : R)) := by ring
              _ = _ := by rw [hsquare, mul_zero]
          push_cast
          rw [add_comm ((i : R)*(q : R)) (j : R)]
          have h := pow_add_sq_zero (j : R) ((i : R)*(q : R)) hh (k-1)
          rw [Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
          rw [← Nat.cast_add_one, Nat.sub_add_cancel (show 1 ≤ k by omega)] at h
          rw [h]
          ring
        _ = _ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
            nsmul_eq_mul, ← Finset.sum_mul]
          have hz : (∑ i ∈ Finset.range p, (i : R)) *
              ((k : R)*(j : R)^(k-1)*(q : R)) = 0 := by
            calc
              _ = ((k : R)*(∑ i ∈ Finset.range p, (i : R))*(q : R))*(j : R)^(k-1) := by ring
              _ = _ := by rw [hvanish, zero_mul]
          rw [hz, add_zero]
    rw [hsum, hqcast, ← mul_add]
    exact hprev

private theorem prime_divisor_exclusion {m k p : ℕ} (hm : m ≠ 0) (hk : 0 < k)
    (heven : 2 ∣ k) (heq : (∑ j ∈ Finset.range m, j^k) = m^k)
    (hp : p.Prime) (hpm : p ∣ m) : ¬ (p-1) ∣ k := by
  intro hd
  let b := m.factorization p
  have hb : 0 < b := by
    apply (hp.pow_dvd_iff_le_factorization hm).1
    simpa only [pow_one] using hpm
  let a := b - 1
  have ha : a+1 = b := Nat.sub_add_cancel (by omega)
  let q := p^(a+1)
  have hqm : q ∣ m := (hp.pow_dvd_iff_le_factorization hm).2 ha.le
  obtain ⟨c,hc⟩ := hqm
  let R := ZMod q
  have hq : (q : R) = 0 := ZMod.natCast_self _
  have hcast : (m : R) = 0 := by rw [hc, Nat.cast_mul, hq, zero_mul]
  have hprime := (ZMod.natCast_eq_zero_iff _ _).2 (prime_block hp hk heven hd a)
  change (((∑ j ∈ Finset.range q, j^k) + p^a : ℕ) : R) = 0 at hprime
  push_cast at hprime
  have hS : (∑ j ∈ Finset.range q, (j : R)^k) = -(p : R)^a :=
    eq_neg_of_add_eq_zero_left hprime
  have hj := congrArg (fun n : ℕ => (n : R)) heq
  push_cast at hj
  rw [hcast, zero_pow hk.ne'] at hj
  rw [hc, Nat.mul_comm q c, sum_blocks] at hj
  have htotal : (∑ i ∈ Finset.range c, ∑ j ∈ Finset.range q, ((i*q+j : ℕ) : R)^k) =
      (c : R) * (∑ j ∈ Finset.range q, (j : R)^k) := by
    simp only [Nat.cast_add, Nat.cast_mul, hq, mul_zero, zero_add,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [htotal, hS, mul_neg, neg_eq_zero] at hj
  have hpq : p^a * p ∣ p^a * c := by
    rw [← pow_succ, Nat.mul_comm (p^a) c]
    apply (ZMod.natCast_eq_zero_iff _ q).1
    push_cast
    exact hj
  have hdpc : p ∣ c := (Nat.mul_dvd_mul_iff_left (Nat.pow_pos hp.pos)).1 hpq
  have hcontr : p^(b+1) ∣ m := by
    rw [hc, ← ha, pow_succ]
    exact Nat.mul_dvd_mul_left _ hdpc
  have hb' := (hp.pow_dvd_iff_le_factorization hm).1 hcontr
  change b+1 ≤ b at hb'
  omega

theorem target_bound : B24ErdosMoserMoreeBernoulliBound (1) := by
  refine ⟨rfl, ?_⟩
  intro m k hm hk h
  rw [show Finset.Icc 1 (m - 1) = Finset.Ico 1 m by
    ext j; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega] at h
  rw [sum_ico_from_one (fun j : ℕ => j ^ k) (zero_pow (by omega))] at h
  have heven := erdos_moser_even m k (by omega) hk h
  exact ⟨heven, fun p hp hpm => prime_divisor_exclusion (by omega) (by omega) heven h hp hpm⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

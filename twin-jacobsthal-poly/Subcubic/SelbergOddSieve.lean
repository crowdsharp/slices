import Subcubic.SelbergSieveExpansion
import Subcubic.SelbergGlobalRemainder
import Subcubic.PowerOddBoard
import Subcubic.SubcubicWeightApplication

/-! Equation (5) for odd boards and the paper's real power interval.
The product-modulus remainder is used directly, retaining no extra +1. -/
namespace Subcubic
open scoped BigOperators
open Oppermann

theorem selberg_lcm_odd {W : ℝ} (hW : 0 ≤ W) {d e : ℕ}
    (hd : d ∈ oddRadicals W) (he : e ∈ oddRadicals W) : Odd (d.lcm e) :=
  (((mem_oddRadicals hW).mp hd).2.2.1.mul ((mem_oddRadicals hW).mp he).2.2.1).of_dvd_nat
    (Nat.lcm_dvd_mul d e)

theorem selberg_prime_coprime_lcm {W : ℝ} (hW : 0 ≤ W) {p d e : ℕ}
    (hp : p.Prime) (hWp : W < p) (hd : d ∈ oddRadicals W) (he : e ∈ oddRadicals W) :
    p.Coprime (d.lcm e) := by
  apply hp.coprime_iff_not_dvd.mpr
  intro h
  have hmul := h.trans (Nat.lcm_dvd_mul d e)
  rcases hp.dvd_mul.mp hmul with hpd | hpe
  · obtain ⟨hd0,hdW,_,_⟩ := (mem_oddRadicals hW).mp hd
    have hh : (p:ℝ) ≤ d := by exact_mod_cast Nat.le_of_dvd hd0 hpd
    linarith
  · obtain ⟨he0,heW,_,_⟩ := (mem_oddRadicals hW).mp he
    have hh : (p:ℝ) ≤ e := by exact_mod_cast Nat.le_of_dvd he0 hpe
    linarith

theorem selberg_divisible_remainder {W K : ℝ} (hW : 0 ≤ W) (A : Finset ℕ) {p : ℕ}
    (hp : p.Prime) (hpo : Odd p) (hWp : W < p)
    (hr : ∀ q : ℕ, Odd q → |((divisibleSet A q).card:ℝ)-K/q| < 1)
    {d e : ℕ} (hd : d ∈ oddRadicals W) (he : e ∈ oddRadicals W) :
    |((divisibleSet (divisibleSet A p) (d.lcm e)).card:ℝ)-(K/p)/(d.lcm e:ℝ)| < 1 := by
  rw [divisibleSet_nested_of_coprime (selberg_prime_coprime_lcm hW hp hWp hd he),div_div]
  simpa only [Nat.cast_mul] using hr (p*d.lcm e) (hpo.mul (selberg_lcm_odd hW hd he))

theorem selberg_divisible_sieve_upper {W z K : ℝ} (hW : 1 ≤ W) (hWz : W < z)
    (A : Finset ℕ) {p : ℕ} (hp : p.Prime) (hpo : Odd p) (hWp : W < p)
    (hr : ∀ q : ℕ, Odd q → |((divisibleSet A q).card:ℝ)-K/q| < 1) :
    ((siftedSet (divisibleSet A p) z).card:ℝ) ≤ (K/p)/oddSelbergDenominator W+
      (∑ d ∈ oddRadicals W, |oddSelbergWeight W d|)^2 := by
  apply selberg_sieve_upper hW hWz
  intro d hd e he
  exact (selberg_divisible_remainder (by linarith) A hp hpo hWp hr hd he).le

theorem oddBoard_selberg_sieve_upper {W z : ℝ} (hW : 1 ≤ W) (hWz : W < z)
    {p : ℕ} (hp : p.Prime) (hpo : Odd p) (hWp : W < p) (m K : ℕ) :
    ((siftedSet (divisibleSet (oddBoard m K) p) z).card:ℝ) ≤
      ((K:ℝ)/p)/oddSelbergDenominator W+
        (∑ d ∈ oddRadicals W, |oddSelbergWeight W d|)^2 :=
  selberg_divisible_sieve_upper hW hWz _ hp hpo hWp
    (fun q hq => oddBoard_divisibility_error hq m K)

theorem powerOddInterval_selberg_sieve_upper {x β W z : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100:ℝ) ≤ β) (hβhi : β ≤ 5/2) (hX : (132*10^40:ℝ) ≤ x^β)
    (hW : 1 ≤ W) (hWz : W < z) {p : ℕ} (hp : p.Prime) (hpo : Odd p) (hWp : W < p) :
    ((siftedSet (divisibleSet (powerOddInterval β x) p) z).card:ℝ) ≤
      (((powerOddInterval β x).card:ℝ)/p)/oddSelbergDenominator W+
        (∑ d ∈ oddRadicals W, |oddSelbergWeight W d|)^2 :=
  selberg_divisible_sieve_upper hW hWz _ hp hpo hWp
    (fun q hq => powerOddInterval_divisibility_error hx hβlo hβhi hX hq)

theorem powerOddInterval_selberg_numerical_upper {x β W z : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100:ℝ) ≤ β) (hβhi : β ≤ 5/2) (hX : (132*10^40:ℝ) ≤ x^β)
    (hW : 9 ≤ W) (hWz : W < z) {p : ℕ} (hp : p.Prime) (hpo : Odd p) (hWp : W < p) :
    ((siftedSet (divisibleSet (powerOddInterval β x) p) z).card:ℝ) <
      (((powerOddInterval β x).card:ℝ)/p)/oddSelbergDenominator W+
        (6241/10000:ℝ)*W^2/(oddSelbergDenominator W)^2 := by
  have h := powerOddInterval_selberg_sieve_upper hx hβlo hβhi hX (by linarith) hWz hp hpo hWp
  exact h.trans_lt (add_lt_add_left (oddSelbergWeight_remainder_lt_6241 hW) _)

theorem powerOddInterval_selberg_equation5 {x β W z : ℝ} (hx : 1 ≤ x)
    (hβlo : (247/100:ℝ) ≤ β) (hβhi : β ≤ 5/2) (hX : (132*10^40:ℝ) ≤ x^β)
    (hW : 1 ≤ W) (hWz : W < z) {p : ℕ} (hp : p.Prime) (hpo : Odd p) (hzp : z ≤ p) :
    ((siftedSet (divisibleSet (powerOddInterval β x) p) z).card:ℝ) ≤
      (∑ a ∈ divisibleSet (powerOddInterval β x) p,
        (selbergDivisorWeightSum W (oddSelbergWeight W) a)^2) ∧
    (∑ a ∈ divisibleSet (powerOddInterval β x) p,
        (selbergDivisorWeightSum W (oddSelbergWeight W) a)^2) ≤
      (((powerOddInterval β x).card:ℝ)/p)/oddSelbergDenominator W+
        (∑ d ∈ oddRadicals W, |oddSelbergWeight W d|)^2 := by
  refine ⟨selberg_sifted_card_le_square_sum hW hWz _ (oddSelbergWeight_one hW),?_⟩
  have h := selberg_square_sum_upper W (((powerOddInterval β x).card:ℝ)/p)
    (oddSelbergWeight W) (divisibleSet (powerOddInterval β x) p) (by
      intro d hd e he
      exact (selberg_divisible_remainder (by linarith) _ hp hpo (hWz.trans_le hzp)
        (fun q hq => powerOddInterval_divisibility_error hx hβlo hβhi hX hq) hd he).le)
  rw [oddSelbergWeight_quadratic hW] at h
  simpa only [div_eq_mul_inv,one_mul] using h

theorem siftedSet_eq_odd_product_filter {A : Finset ℕ} {z : ℝ}
    (hA : ∀ a ∈ A, Odd a) :
    siftedSet A z = A.filter (fun a => a.Coprime (∏ p ∈ primeWindow 3 z, p)) := by
  classical
  ext a
  simp only [siftedSet,Finset.mem_filter]
  exact and_congr_right (fun ha => sifted_iff_coprime_odd_product (hA a ha))

end Subcubic

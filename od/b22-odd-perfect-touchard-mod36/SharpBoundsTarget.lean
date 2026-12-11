import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Touchard's theorem (1953) — every odd perfect number `n`
    satisfies `n % 12 = 1 ∨ n % 36 = 9` (exact modulus `M = 36`). -/
def B22OddPerfectTouchardMod36Bound (M : ℝ) : Prop :=
  M = 36 ∧ ∀ n : ℕ, Odd n → 0 < n → (∑ d ∈ n.divisors, d) = 2 * n →
    n % 12 = 1 ∨ n % 36 = 9

end SharpBounds

namespace SharpBounds
private theorem geomStep (p a : ℕ) :
    (∑ j ∈ Finset.range ((a+1)+1), p^j) =
      1+p*(∑ j ∈ Finset.range (a+1), p^j) := by
  rw [Finset.sum_range_succ',Finset.mul_sum]
  simp only [pow_succ',pow_zero,add_comm]

private theorem geomModStep (p a m : ℕ) :
    (∑ j ∈ Finset.range ((a+1)+1), p^j)%m =
      (1%m+(p%m)*((∑ j ∈ Finset.range (a+1), p^j)%m))%m := by
  rw [geomStep]
  let S := ∑ j ∈ Finset.range (a+1), p^j
  calc
    (1+p*S)%m = (1%m+(p*S)%m)%m := Nat.add_mod _ _ _
    _ = (1%m+((p%m)*(S%m))%m)%m := by rw [Nat.mul_mod]
    _ = _ := by
      have h := Nat.add_mod (1%m) ((p%m)*(S%m)) m
      simpa only [Nat.mod_mod] using h.symm

private theorem geomResidueOne (p m : ℕ) (hm : 1 < m) (hp : p%m=1) (a : ℕ) :
    (∑ j ∈ Finset.range (a+1), p^j)%m = (a+1)%m := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [geomModStep,hp,ih,one_mul,Nat.mod_eq_of_lt hm]
    have h := Nat.add_mod 1 (a+1) m
    rw [Nat.mod_eq_of_lt hm] at h
    exact h.symm.trans (congrArg (fun n : ℕ => n%m) (by omega))

private theorem geomResidueNegFour (p : ℕ) (hp : p%4=3) (a : ℕ) :
    (∑ j ∈ Finset.range (a+1),p^j)%4 = (a+1)%2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [geomModStep,hp,ih]
    rcases (show (a+1)%2=0 ∨ (a+1)%2=1 by omega) with h | h <;>
      rw [h] <;> norm_num <;> omega

private theorem geometricParity :
    ∀ p a : ℕ, p % 2 = 1 →
      ((∑ j ∈ Finset.range (a + 1), p ^ j) % 2 = (a + 1) % 2) ∧
      ((∑ j ∈ Finset.range (a + 1), p ^ j) % 4 = 2 → p % 4 = 1 ∧ a % 4 = 1) := by
  intro p a hp
  refine ⟨geomResidueOne p 2 (by decide) hp a,?_⟩
  intro h
  rcases (show p%4=1 ∨ p%4=3 by omega) with hp'|hp'
  · rw [geomResidueOne p 4 (by decide) hp' a] at h
    exact ⟨hp',by omega⟩
  · rw [geomResidueNegFour p hp' a] at h
    omega


open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem oddPerfectEuler {n : ℕ} (hnOdd : Odd n) (hn : 0 < n)
    (hs : (∑ d ∈ n.divisors, d) = 2*n) :
    ∃ p a m : ℕ, p.Prime ∧ p%4=1 ∧ a%4=1 ∧ ¬p∣m ∧ n=p^a*m^2 := by
  classical
  let F := n.primeFactors
  let a (p : ℕ) := n.factorization p
  let S (p : ℕ) := ∑ j ∈ Finset.range (a p+1), p^j
  have hprod : (∏ p ∈ F, S p) = 2*n := (Nat.sum_divisors hn.ne').symm.trans hs
  have hnmod : n%2=1 := Nat.odd_iff.mp hnOdd
  have hnot4 : ¬ 4∣2*n := by
    intro h
    obtain ⟨k,hk⟩ := h
    omega
  have hEvenProd : 2 ∣ ∏ q ∈ F, S q := ⟨n,hprod⟩
  obtain ⟨p,hpF,hpS⟩ := (Nat.prime_two.prime.dvd_finsetProd_iff S).mp hEvenProd
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpF
  have hsplit : S p * (∏ q ∈ F.erase p, S q) = 2*n :=
    (Finset.mul_prod_erase F S hpF).trans hprod
  have hS4 : S p % 4 = 2 := by
    have h2 := Nat.mod_eq_zero_of_dvd hpS
    have h4 : S p%4 ≠ 0 := by
      intro h
      have hd' := dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) (∏ q ∈ F.erase p, S q)
      rw [hsplit] at hd'
      exact hnot4 hd'
    omega
  have hParity (q : ℕ) (hq : q ∈ F) :
      (S q % 2 = (a q+1)%2) ∧ (S q%4=2 → q%4=1 ∧ a q%4=1) := by
    have hqN : q∣n := Nat.dvd_of_mem_primeFactors hq
    have hqOdd : q%2=1 := by
      by_contra! h
      have hh : q%2=0 := by omega
      have hd := (Nat.dvd_of_mod_eq_zero hh).trans hqN
      have he := Nat.mod_eq_zero_of_dvd hd
      omega
    exact geometricParity q (a q) hqOdd
  obtain ⟨hp4,ha4⟩ := (hParity p hpF).2 hS4
  have hEven (q : ℕ) (hq : q∈F.erase p) : a q % 2 = 0 := by
    by_contra! h
    have ha : (a q+1)%2=0 := by omega
    have hsQ : S q%2=0 := (hParity q (Finset.mem_erase.mp hq).2).1.trans ha
    have hd : 2∣∏ j ∈ F.erase p, S j :=
      (Nat.dvd_of_mod_eq_zero hsQ).trans (Finset.dvd_prod_of_mem S hq)
    have he := Nat.mul_dvd_mul hpS hd
    rw [hsplit] at he
    exact hnot4 he
  let m := ∏ q ∈ F.erase p, q^(a q/2)
  have hprod2 : (∏ q ∈ F.erase p, q^a q) = m^2 := by
    dsimp [m]
    rw [← Finset.prod_pow]
    apply Finset.prod_congr rfl
    intro q hq
    rw [← pow_mul]
    have hh := Nat.mod_add_div (a q) 2
    rw [hEven q hq,zero_add] at hh
    rw [Nat.mul_comm (a q / 2),hh]
  have hpNot : ¬ p∣m := by
    intro h
    obtain ⟨q,hq,hdiv⟩ := (hp.prime.dvd_finsetProd_iff (fun q => q^(a q/2))).mp h
    obtain ⟨hne,hqF⟩ := Finset.mem_erase.mp hq
    have hqPrime : q.Prime := Nat.prime_of_mem_primeFactors hqF
    exact hne (((Nat.prime_dvd_prime_iff_eq hp hqPrime).mp (hp.dvd_of_dvd_pow hdiv)).symm)
  refine ⟨p,a p,m,hp,hp4,ha4,hpNot,?_⟩
  rw [← hprod2,Finset.mul_prod_erase F (fun q => q^a q) hpF]
  exact Nat.prod_primeFactors_pow_factorization hn.ne'


private theorem geomResidueNegThree (p : ℕ) (hp : p%3=2) (a : ℕ) :
    (∑ j ∈ Finset.range (a+1),p^j)%3 = (a+1)%2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [geomModStep,hp,ih]
    rcases (show (a+1)%2=0 ∨ (a+1)%2=1 by omega) with h | h <;>
      rw [h] <;> norm_num <;> omega

theorem target_bound : B22OddPerfectTouchardMod36Bound (36 : ℝ) := by
  refine ⟨rfl,?_⟩
  intro n hnOdd hn hs
  obtain ⟨p,a,m,hp,hp4,ha4,hpNot,hEq⟩ := oddPerfectEuler hnOdd hn hs
  have hn2 := Nat.odd_iff.mp hnOdd
  have hm2 : m%2=1 := by
    by_contra! hh
    have hd : 2∣m := Nat.dvd_of_mod_eq_zero (by omega)
    have hx : 2∣n := hEq ▸ dvd_mul_of_dvd_right (dvd_pow hd (by decide : 2≠0)) (p^a)
    have := Nat.mod_eq_zero_of_dvd hx
    omega
  have hm4 : m^2%4=1 := by
    rw [pow_two,Nat.mul_mod]
    rcases (show m%4=1 ∨ m%4=3 by omega) with h|h <;> rw [h] <;> decide
  have hp4' : p ≡ 1 [MOD 4] := hp4
  have hm4' : m^2 ≡ 1 [MOD 4] := hm4
  have hn4 : n%4=1 := by
    have h := (hp4'.pow a).mul hm4'
    simpa only [← hEq,Nat.ModEq,one_pow,one_mul,Nat.reduceMod] using h
  by_cases hd3 : 3∣n
  · right
    have hpf : ¬ 3∣p := by
      intro h
      have he := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h
      rw [← he] at hp4
      omega
    rw [hEq] at hd3
    have hDivM := (Nat.prime_three.dvd_mul.mp hd3).resolve_left
      (fun h => hpf (Nat.prime_three.dvd_of_dvd_pow h))
    obtain ⟨k,hk⟩ := Nat.prime_three.dvd_of_dvd_pow hDivM
    have hm9 : 9 ∣ m^2 := ⟨k^2,by rw [hk,mul_pow]; rfl⟩
    have h9 : 9∣n := by rw [hEq]; exact dvd_mul_of_dvd_right hm9 _
    have := Nat.mod_eq_zero_of_dvd h9
    omega
  · left
    have ha0 : a ≠ 0 := by omega
    have hp3n : p%3≠0 := by
      intro h
      apply hd3
      rw [hEq]
      exact dvd_mul_of_dvd_left (dvd_pow (Nat.dvd_of_mod_eq_zero h) ha0) _
    have hm3n : m%3≠0 := by
      intro h
      apply hd3
      rw [hEq]
      exact dvd_mul_of_dvd_right (dvd_pow (Nat.dvd_of_mod_eq_zero h) (by decide : 2≠0)) _
    have hp3 : p%3=1 := by
      by_contra! h
      have hp3' : p%3=2 := by omega
      have hpow : σ 1 (p^a) %3=0 := by
        rw [sigma_one_apply_prime_pow hp,geomResidueNegThree p hp3' a]
        omega
      have hc := ((hp.coprime_iff_not_dvd.mpr hpNot).pow_left a).pow_right 2
      have hσ : σ 1 n = σ 1 (p^a)*σ 1 (m^2) := by
        rw [hEq,isMultiplicative_sigma.map_mul_of_coprime hc]
      have h3 : 3 ∣ σ 1 n := by
        rw [hσ]
        exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero hpow) _
      rw [sigma_one_apply,hs] at h3
      exact hd3 ((Nat.prime_three.dvd_mul.mp h3).resolve_left (by decide))
    have hm3 : m^2%3=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases (show m%3=1 ∨ m%3=2 by omega) with h|h <;> rw [h] <;> decide
    have h : p ≡ 1 [MOD 3] := hp3
    have h' : m^2 ≡ 1 [MOD 3] := hm3
    have h3 := (h.pow a).mul h'
    have hn3 : n%3=1 := by
      simpa only [← hEq,Nat.ModEq,one_pow,one_mul,Nat.reduceMod] using h3
    omega

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

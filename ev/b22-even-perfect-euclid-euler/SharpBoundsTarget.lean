import Mathlib.Basic.Real.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Airtight Mathlib-bound spec: Euclid–Euler characterization of even perfect numbers
    (`N ≥ 2` even is perfect iff `N = 2^(p-1) * (2^p - 1)` with `2^p - 1` prime). -/
def B22EvenPerfectEuclidEulerBound (C : ℝ) : Prop :=
  C = 2 ∧ ∀ n : ℕ, Even n → 0 < n →
    ((∑ d ∈ n.divisors, d) = 2 * n ↔
      ∃ p : ℕ, 2 ≤ p ∧ (2 ^ p - 1).Prime ∧ n = 2 ^ (p - 1) * (2 ^ p - 1))

end SharpBounds

namespace SharpBounds

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem sigma_two_pow (a : ℕ) : σ 1 (2^a) = 2^(a+1)-1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_two]
  induction a with
  | zero => decide
  | succ a ih =>
    rw [Finset.sum_range_succ,ih,pow_succ 2 (a+1)]
    have h : 0 < (2:ℕ)^(a+1) := Nat.pow_pos (by decide)
    omega

private theorem three_divisors_sum_le {m d : ℕ} (hm : 0 < m) (hd : d∣m)
    (hd1 : 1 < d) (hl : d < m) : 1+d+m ≤ σ 1 m := by
  have hset : ({1,d,m} : Finset ℕ) ⊆ m.divisors := by
    intro x hx
    simp only [Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Nat.mem_divisors.mpr ⟨one_dvd _,hm.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨hd,hm.ne'⟩
    · exact Nat.mem_divisors.mpr ⟨dvd_refl _,hm.ne'⟩
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun x : ℕ => x) hset
    (fun x _ _ => Nat.zero_le x)
  rw [sigma_one_apply]
  simpa [Finset.sum_insert,ne_of_lt hd1,ne_of_lt (hd1.trans hl),ne_of_lt hl,add_assoc] using h

theorem target_bound : B22EvenPerfectEuclidEulerBound (2 : ℝ) := by
  refine ⟨rfl,?_⟩
  intro n hEven hn
  rw [← sigma_one_apply]
  constructor
  · intro hs
    let a := n.factorization 2
    let m := n/(2^a)
    have hmul : 2^a*m=n := Nat.ordProj_mul_ordCompl_eq_self n 2
    have hm : 0 < m := Nat.ordCompl_pos 2 hn.ne'
    have hmd : ¬ 2∣m := Nat.not_dvd_ordCompl Nat.prime_two hn.ne'
    have ha : 0 < a := Nat.prime_two.factorization_pos_of_dvd hn.ne'
      (even_iff_two_dvd.mp hEven)
    have hcop : (2^a).Coprime m :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hmd).pow_left _
    let S := 2^(a+1)-1
    have hbig : 4 ≤ (2:ℕ)^(a+1) := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show 2 ≤ a+1 by omega)
    have hsplus : S+1=2^(a+1) := by dsimp [S]; omega
    have hS : 2 ≤ S := by dsimp [S]; omega
    have hS0 : 0 < S := by omega
    have hf : S * σ 1 m = (S+1)*m := by
      have hf := (isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop
      rw [hmul,hs,sigma_two_pow] at hf
      rw [← hf,← hmul,hsplus,pow_succ']
      ring
    have hdS : S ∣ (S+1)*m := ⟨_,hf.symm⟩
    have hdm : S∣m := by
      have hh := Nat.dvd_sub hdS (dvd_mul_right S m)
      rwa [Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel_left] at hh
    obtain ⟨r,hr⟩ := hdm
    have hr0 : 0 < r := by
      by_contra! h
      have he : r=0 := by omega
      rw [he,mul_zero] at hr
      omega
    have hsSum : σ 1 m = m+r := by
      apply Nat.eq_of_mul_eq_mul_left hS0
      rw [hf,hr]
      ring
    have hr1 : r=1 := by
      by_contra h
      have hr' : 1<r := by omega
      have hlt : r < m := by
        rw [hr]
        have h := Nat.mul_le_mul_right r hS
        omega
      have hd : r∣m := ⟨S,by simpa only [mul_comm] using hr⟩
      have hh := three_divisors_sum_le hm hd hr' hlt
      omega
    have hmS : m=S := by simpa [hr1] using hr
    have hp : m.Prime := by
      apply Nat.prime_def_lt'.mpr
      refine ⟨by simpa only [hmS] using hS,?_⟩
      intro d hd hlt hdv
      have hh := three_divisors_sum_le hm hdv (by omega) hlt
      omega
    refine ⟨a+1,by omega,?_ ,?_⟩
    · change S.Prime
      rw [← hmS]
      exact hp
    · rw [Nat.add_sub_cancel]
      exact hmul.symm.trans (congrArg ((2^a) * ·) hmS)
  · rintro ⟨p,hp,hM,hnM⟩
    let m := 2^p-1
    have hp0 : 0 < p := by omega
    have hp1 : (p-1)+1=p := by omega
    have hmp : m+1=2^p := by
      have h : 0 < (2:ℕ)^p := Nat.pow_pos (by decide)
      dsimp [m]
      omega
    have hmd : ¬ (2:ℕ)∣m := by
      intro hf
      have hd : 2∣m+1 := by rw [hmp]; exact dvd_pow_self 2 hp0.ne'
      have he := Nat.dvd_sub hd hf
      rw [Nat.add_sub_cancel_left] at he
      exact (by decide : ¬ (2:ℕ)∣1) he
    have hcop : (2^(p-1)).Coprime m :=
      (Nat.prime_two.coprime_iff_not_dvd.mpr hmd).pow_left _
    have hσm : σ 1 m = 1+m := by
      have h := sigma_one_apply_prime_pow (i := 1) hM
      simpa [m,Finset.sum_range_succ] using h
    change n=2^(p-1)*m at hnM
    rw [hnM,isMultiplicative_sigma.map_mul_of_coprime hcop,sigma_two_pow,hp1]
    change m*σ 1 m = 2*(2^(p-1)*m)
    have hpow : (2:ℕ)^p = 2*2^(p-1) := by
      conv_lhs => rw [← hp1,pow_succ']
    rw [hσm,add_comm 1 m,hmp,hpow]
    ring

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

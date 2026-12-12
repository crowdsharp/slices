import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.PrimeFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Maximum abc-Quality q(a, b, c) = ln c / ln rad(abc) ≤ C for Coprime a + b = c ≤ 200 (`max_{1 <= a < b, a+b=c<=200, gcd(a,b)=1} ln(c) / ln(rad(a*b*c)) <= C  (3/2 = 1.5 -> 1.4265653...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ c ∈ Finset.Icc 3 200, ∀ a ∈ Finset.Icc 1 c, a < c - a → Nat.Coprime a (c - a) → Real.log (c : ℝ) ≤ C * Real.log ((((Finset.Icc 2 c).filter (fun p => Nat.Prime p ∧ p ∣ (a * (c - a) * c))).prod id : ℕ) : ℝ)

end SharpBounds

namespace SharpBounds
private def radical (n : ℕ) : ℕ := ∏ p ∈ n.primeFactors, p

private theorem radical_mul {m n : ℕ} (hc : Nat.Coprime m n) :
    radical (m*n)=radical m*radical n := by
  unfold radical
  rw [hc.primeFactors_mul,Finset.prod_union hc.disjoint_primeFactors]

private theorem radical_pow {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    radical (p^k)=p := by simp [radical,Nat.primeFactors_prime_pow hk hp]

private theorem rad_factor {m n p k : ℕ} (he : m=p^k*n) (hp : p.Prime) (hk : k ≠ 0)
    (hn : ¬ p ∣ n) : radical m = p*radical n := by
  rw [he, radical_mul,radical_pow hp hk]
  exact (hp.coprime_iff_not_dvd.mpr hn).pow_left _

private theorem abc_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    Nat.Coprime (a*b) (a+b) := by
  have ha : Nat.Coprime a (a+b) := (Nat.coprime_self_add_right).2 h
  have hb : Nat.Coprime b (a+b) := (Nat.coprime_add_self_right).2 h.symm
  exact ha.mul_left hb

private theorem lockedRad {c a : ℕ} (hc : 3 ≤ c) (ha : 1 ≤ a) (hab : a < c-a) :
    ((Finset.Icc 2 c).filter (fun p => p.Prime ∧ p ∣ (a*(c-a)*c))).prod id =
      radical (a*(c-a)*c) := by
  have hc0 : c ≠ 0 := by omega
  have ha0 : a ≠ 0 := by omega
  have hb0 : c-a ≠ 0 := by omega
  have hn0 : a*(c-a)*c ≠ 0 := mul_ne_zero (mul_ne_zero ha0 hb0) hc0
  unfold radical
  congr 1
  ext p
  simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_primeFactors]
  refine ⟨fun h => ⟨h.2.1,h.2.2,hn0⟩,?_⟩
  rintro ⟨hp,hd,_⟩
  refine ⟨⟨hp.two_le,?_⟩,hp,hd⟩
  rcases hp.dvd_mul.mp hd with hdab|hdc
  · rcases hp.dvd_mul.mp hdab with hda|hdb
    · exact (Nat.le_of_dvd (by omega) hda).trans (by omega)
    · exact (Nat.le_of_dvd (by omega) hdb).trans (by omega)
  · exact Nat.le_of_dvd (by omega) hdc

private def radTable : List ℕ := [1,1,2,3,2,5,6,7,2,3,10,11,6,13,14,15,2,17,6,19,10,21,22,23,6,5,26,3,14,29,30,31,2,33,34,35,6,37,38,39,10,41,42,43,22,15,46,47,6,7,10,51,26,53,6,55,14,57,58,59,30,61,62,21,2,65,66,67,34,69,70,71,6,73,74,15,38,77,78,79,10,3,82,83,42,85,86,87,22,89,30,91,46,93,94,95,6,97,14,33,10,101,102,103,26,105,106,107,6,109,110,111,14,113,114,115,58,39,118,119,30,11,122,123,62,5,42,127,2,129,130,131,66,133,134,15,34,137,138,139,70,141,142,143,6,145,146,21,74,149,30,151,38,51,154,155,78,157,158,159,10,161,6,163,82,165,166,167,42,13,170,57,86,173,174,35,22,177,178,179,30,181,182,183,46,185,186,187,94,21,190,191,6,193,194,195,14,197,66,199,10]

private def smallRad (n : ℕ) : ℕ := radTable[n]?.getD 0


private theorem radAt1 {n : ℕ} (h : 1 ≤ n) (h' : n ≤ 5) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 1 = 1
    simp [radical]
  · change radical 2 = 2
    rw [rad_factor (m := 2) (n := 1) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 3 = 3
    rw [rad_factor (m := 3) (n := 1) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 4 = 2
    rw [rad_factor (m := 4) (n := 1) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 5 = 5
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt6 {n : ℕ} (h : 6 ≤ n) (h' : n ≤ 10) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 6 = 6
    rw [rad_factor (m := 6) (n := 3) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 3) (n := 1) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 7 = 7
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 8 = 2
    rw [rad_factor (m := 8) (n := 1) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 9 = 3
    rw [rad_factor (m := 9) (n := 1) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 10 = 10
    rw [rad_factor (m := 10) (n := 5) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt11 {n : ℕ} (h : 11 ≤ n) (h' : n ≤ 15) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 11 = 11
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 12 = 6
    rw [rad_factor (m := 12) (n := 3) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 3) (n := 1) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 13 = 13
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 14 = 14
    rw [rad_factor (m := 14) (n := 7) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 15 = 15
    rw [rad_factor (m := 15) (n := 5) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt16 {n : ℕ} (h : 16 ≤ n) (h' : n ≤ 20) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 16 = 2
    rw [rad_factor (m := 16) (n := 1) (p := 2) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 17 = 17
    rw [rad_factor (m := 17) (n := 1) (p := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 18 = 6
    rw [rad_factor (m := 18) (n := 9) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 9) (n := 1) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 19 = 19
    rw [rad_factor (m := 19) (n := 1) (p := 19) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 20 = 10
    rw [rad_factor (m := 20) (n := 5) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt21 {n : ℕ} (h : 21 ≤ n) (h' : n ≤ 25) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 21 = 21
    rw [rad_factor (m := 21) (n := 7) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 22 = 22
    rw [rad_factor (m := 22) (n := 11) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 23 = 23
    rw [rad_factor (m := 23) (n := 1) (p := 23) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 24 = 6
    rw [rad_factor (m := 24) (n := 3) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 3) (n := 1) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 25 = 5
    rw [rad_factor (m := 25) (n := 1) (p := 5) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt26 {n : ℕ} (h : 26 ≤ n) (h' : n ≤ 30) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 26 = 26
    rw [rad_factor (m := 26) (n := 13) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 27 = 3
    rw [rad_factor (m := 27) (n := 1) (p := 3) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 28 = 14
    rw [rad_factor (m := 28) (n := 7) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 29 = 29
    rw [rad_factor (m := 29) (n := 1) (p := 29) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 30 = 30
    rw [rad_factor (m := 30) (n := 15) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 15) (n := 5) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt31 {n : ℕ} (h : 31 ≤ n) (h' : n ≤ 35) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 31 = 31
    rw [rad_factor (m := 31) (n := 1) (p := 31) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 32 = 2
    rw [rad_factor (m := 32) (n := 1) (p := 2) (k := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 33 = 33
    rw [rad_factor (m := 33) (n := 11) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 34 = 34
    rw [rad_factor (m := 34) (n := 17) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 17) (n := 1) (p := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 35 = 35
    rw [rad_factor (m := 35) (n := 7) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt36 {n : ℕ} (h : 36 ≤ n) (h' : n ≤ 40) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 36 = 6
    rw [rad_factor (m := 36) (n := 9) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 9) (n := 1) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 37 = 37
    rw [rad_factor (m := 37) (n := 1) (p := 37) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 38 = 38
    rw [rad_factor (m := 38) (n := 19) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 19) (n := 1) (p := 19) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 39 = 39
    rw [rad_factor (m := 39) (n := 13) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 40 = 10
    rw [rad_factor (m := 40) (n := 5) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt41 {n : ℕ} (h : 41 ≤ n) (h' : n ≤ 45) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 41 = 41
    rw [rad_factor (m := 41) (n := 1) (p := 41) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 42 = 42
    rw [rad_factor (m := 42) (n := 21) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 21) (n := 7) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 43 = 43
    rw [rad_factor (m := 43) (n := 1) (p := 43) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 44 = 22
    rw [rad_factor (m := 44) (n := 11) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 45 = 15
    rw [rad_factor (m := 45) (n := 5) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt46 {n : ℕ} (h : 46 ≤ n) (h' : n ≤ 50) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 46 = 46
    rw [rad_factor (m := 46) (n := 23) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 23) (n := 1) (p := 23) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 47 = 47
    rw [rad_factor (m := 47) (n := 1) (p := 47) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 48 = 6
    rw [rad_factor (m := 48) (n := 3) (p := 2) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 3) (n := 1) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 49 = 7
    rw [rad_factor (m := 49) (n := 1) (p := 7) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 50 = 10
    rw [rad_factor (m := 50) (n := 25) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 25) (n := 1) (p := 5) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt51 {n : ℕ} (h : 51 ≤ n) (h' : n ≤ 55) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 51 = 51
    rw [rad_factor (m := 51) (n := 17) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 17) (n := 1) (p := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 52 = 26
    rw [rad_factor (m := 52) (n := 13) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 53 = 53
    rw [rad_factor (m := 53) (n := 1) (p := 53) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 54 = 6
    rw [rad_factor (m := 54) (n := 27) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 27) (n := 1) (p := 3) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 55 = 55
    rw [rad_factor (m := 55) (n := 11) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt56 {n : ℕ} (h : 56 ≤ n) (h' : n ≤ 60) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 56 = 14
    rw [rad_factor (m := 56) (n := 7) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 57 = 57
    rw [rad_factor (m := 57) (n := 19) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 19) (n := 1) (p := 19) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 58 = 58
    rw [rad_factor (m := 58) (n := 29) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 29) (n := 1) (p := 29) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 59 = 59
    rw [rad_factor (m := 59) (n := 1) (p := 59) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 60 = 30
    rw [rad_factor (m := 60) (n := 15) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 15) (n := 5) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt61 {n : ℕ} (h : 61 ≤ n) (h' : n ≤ 65) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 61 = 61
    rw [rad_factor (m := 61) (n := 1) (p := 61) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 62 = 62
    rw [rad_factor (m := 62) (n := 31) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 31) (n := 1) (p := 31) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 63 = 21
    rw [rad_factor (m := 63) (n := 7) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 64 = 2
    rw [rad_factor (m := 64) (n := 1) (p := 2) (k := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 65 = 65
    rw [rad_factor (m := 65) (n := 13) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt66 {n : ℕ} (h : 66 ≤ n) (h' : n ≤ 70) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 66 = 66
    rw [rad_factor (m := 66) (n := 33) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 33) (n := 11) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 67 = 67
    rw [rad_factor (m := 67) (n := 1) (p := 67) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 68 = 34
    rw [rad_factor (m := 68) (n := 17) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 17) (n := 1) (p := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 69 = 69
    rw [rad_factor (m := 69) (n := 23) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 23) (n := 1) (p := 23) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 70 = 70
    rw [rad_factor (m := 70) (n := 35) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 35) (n := 7) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt71 {n : ℕ} (h : 71 ≤ n) (h' : n ≤ 75) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 71 = 71
    rw [rad_factor (m := 71) (n := 1) (p := 71) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 72 = 6
    rw [rad_factor (m := 72) (n := 9) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 9) (n := 1) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 73 = 73
    rw [rad_factor (m := 73) (n := 1) (p := 73) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 74 = 74
    rw [rad_factor (m := 74) (n := 37) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 37) (n := 1) (p := 37) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 75 = 15
    rw [rad_factor (m := 75) (n := 25) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 25) (n := 1) (p := 5) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt76 {n : ℕ} (h : 76 ≤ n) (h' : n ≤ 80) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 76 = 38
    rw [rad_factor (m := 76) (n := 19) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 19) (n := 1) (p := 19) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 77 = 77
    rw [rad_factor (m := 77) (n := 11) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 78 = 78
    rw [rad_factor (m := 78) (n := 39) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 39) (n := 13) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 79 = 79
    rw [rad_factor (m := 79) (n := 1) (p := 79) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 80 = 10
    rw [rad_factor (m := 80) (n := 5) (p := 2) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt81 {n : ℕ} (h : 81 ≤ n) (h' : n ≤ 85) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 81 = 3
    rw [rad_factor (m := 81) (n := 1) (p := 3) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 82 = 82
    rw [rad_factor (m := 82) (n := 41) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 41) (n := 1) (p := 41) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 83 = 83
    rw [rad_factor (m := 83) (n := 1) (p := 83) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 84 = 42
    rw [rad_factor (m := 84) (n := 21) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 21) (n := 7) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 85 = 85
    rw [rad_factor (m := 85) (n := 17) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 17) (n := 1) (p := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt86 {n : ℕ} (h : 86 ≤ n) (h' : n ≤ 90) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 86 = 86
    rw [rad_factor (m := 86) (n := 43) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 43) (n := 1) (p := 43) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 87 = 87
    rw [rad_factor (m := 87) (n := 29) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 29) (n := 1) (p := 29) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 88 = 22
    rw [rad_factor (m := 88) (n := 11) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 89 = 89
    rw [rad_factor (m := 89) (n := 1) (p := 89) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 90 = 30
    rw [rad_factor (m := 90) (n := 45) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 45) (n := 5) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt91 {n : ℕ} (h : 91 ≤ n) (h' : n ≤ 95) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 91 = 91
    rw [rad_factor (m := 91) (n := 13) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 92 = 46
    rw [rad_factor (m := 92) (n := 23) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 23) (n := 1) (p := 23) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 93 = 93
    rw [rad_factor (m := 93) (n := 31) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 31) (n := 1) (p := 31) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 94 = 94
    rw [rad_factor (m := 94) (n := 47) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 47) (n := 1) (p := 47) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 95 = 95
    rw [rad_factor (m := 95) (n := 19) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 19) (n := 1) (p := 19) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt96 {n : ℕ} (h : 96 ≤ n) (h' : n ≤ 100) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 96 = 6
    rw [rad_factor (m := 96) (n := 3) (p := 2) (k := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 3) (n := 1) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 97 = 97
    rw [rad_factor (m := 97) (n := 1) (p := 97) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 98 = 14
    rw [rad_factor (m := 98) (n := 49) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 49) (n := 1) (p := 7) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 99 = 33
    rw [rad_factor (m := 99) (n := 11) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 100 = 10
    rw [rad_factor (m := 100) (n := 25) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 25) (n := 1) (p := 5) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt101 {n : ℕ} (h : 101 ≤ n) (h' : n ≤ 105) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 101 = 101
    rw [rad_factor (m := 101) (n := 1) (p := 101) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 102 = 102
    rw [rad_factor (m := 102) (n := 51) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 51) (n := 17) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 17) (n := 1) (p := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 103 = 103
    rw [rad_factor (m := 103) (n := 1) (p := 103) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 104 = 26
    rw [rad_factor (m := 104) (n := 13) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 105 = 105
    rw [rad_factor (m := 105) (n := 35) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 35) (n := 7) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt106 {n : ℕ} (h : 106 ≤ n) (h' : n ≤ 110) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 106 = 106
    rw [rad_factor (m := 106) (n := 53) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 53) (n := 1) (p := 53) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 107 = 107
    rw [rad_factor (m := 107) (n := 1) (p := 107) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 108 = 6
    rw [rad_factor (m := 108) (n := 27) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 27) (n := 1) (p := 3) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 109 = 109
    rw [rad_factor (m := 109) (n := 1) (p := 109) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 110 = 110
    rw [rad_factor (m := 110) (n := 55) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 55) (n := 11) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt111 {n : ℕ} (h : 111 ≤ n) (h' : n ≤ 115) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 111 = 111
    rw [rad_factor (m := 111) (n := 37) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 37) (n := 1) (p := 37) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 112 = 14
    rw [rad_factor (m := 112) (n := 7) (p := 2) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 113 = 113
    rw [rad_factor (m := 113) (n := 1) (p := 113) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 114 = 114
    rw [rad_factor (m := 114) (n := 57) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 57) (n := 19) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 19) (n := 1) (p := 19) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 115 = 115
    rw [rad_factor (m := 115) (n := 23) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 23) (n := 1) (p := 23) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt116 {n : ℕ} (h : 116 ≤ n) (h' : n ≤ 120) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 116 = 58
    rw [rad_factor (m := 116) (n := 29) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 29) (n := 1) (p := 29) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 117 = 39
    rw [rad_factor (m := 117) (n := 13) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 118 = 118
    rw [rad_factor (m := 118) (n := 59) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 59) (n := 1) (p := 59) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 119 = 119
    rw [rad_factor (m := 119) (n := 17) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 17) (n := 1) (p := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 120 = 30
    rw [rad_factor (m := 120) (n := 15) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 15) (n := 5) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt121 {n : ℕ} (h : 121 ≤ n) (h' : n ≤ 125) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 121 = 11
    rw [rad_factor (m := 121) (n := 1) (p := 11) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 122 = 122
    rw [rad_factor (m := 122) (n := 61) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 61) (n := 1) (p := 61) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 123 = 123
    rw [rad_factor (m := 123) (n := 41) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 41) (n := 1) (p := 41) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 124 = 62
    rw [rad_factor (m := 124) (n := 31) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 31) (n := 1) (p := 31) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 125 = 5
    rw [rad_factor (m := 125) (n := 1) (p := 5) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt126 {n : ℕ} (h : 126 ≤ n) (h' : n ≤ 130) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 126 = 42
    rw [rad_factor (m := 126) (n := 63) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 63) (n := 7) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 127 = 127
    rw [rad_factor (m := 127) (n := 1) (p := 127) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 128 = 2
    rw [rad_factor (m := 128) (n := 1) (p := 2) (k := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 129 = 129
    rw [rad_factor (m := 129) (n := 43) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 43) (n := 1) (p := 43) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 130 = 130
    rw [rad_factor (m := 130) (n := 65) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 65) (n := 13) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt131 {n : ℕ} (h : 131 ≤ n) (h' : n ≤ 135) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 131 = 131
    rw [rad_factor (m := 131) (n := 1) (p := 131) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 132 = 66
    rw [rad_factor (m := 132) (n := 33) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 33) (n := 11) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 133 = 133
    rw [rad_factor (m := 133) (n := 19) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 19) (n := 1) (p := 19) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 134 = 134
    rw [rad_factor (m := 134) (n := 67) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 67) (n := 1) (p := 67) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 135 = 15
    rw [rad_factor (m := 135) (n := 5) (p := 3) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt136 {n : ℕ} (h : 136 ≤ n) (h' : n ≤ 140) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 136 = 34
    rw [rad_factor (m := 136) (n := 17) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 17) (n := 1) (p := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 137 = 137
    rw [rad_factor (m := 137) (n := 1) (p := 137) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 138 = 138
    rw [rad_factor (m := 138) (n := 69) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 69) (n := 23) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 23) (n := 1) (p := 23) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 139 = 139
    rw [rad_factor (m := 139) (n := 1) (p := 139) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 140 = 70
    rw [rad_factor (m := 140) (n := 35) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 35) (n := 7) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt141 {n : ℕ} (h : 141 ≤ n) (h' : n ≤ 145) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 141 = 141
    rw [rad_factor (m := 141) (n := 47) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 47) (n := 1) (p := 47) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 142 = 142
    rw [rad_factor (m := 142) (n := 71) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 71) (n := 1) (p := 71) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 143 = 143
    rw [rad_factor (m := 143) (n := 13) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 144 = 6
    rw [rad_factor (m := 144) (n := 9) (p := 2) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 9) (n := 1) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 145 = 145
    rw [rad_factor (m := 145) (n := 29) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 29) (n := 1) (p := 29) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt146 {n : ℕ} (h : 146 ≤ n) (h' : n ≤ 150) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 146 = 146
    rw [rad_factor (m := 146) (n := 73) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 73) (n := 1) (p := 73) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 147 = 21
    rw [rad_factor (m := 147) (n := 49) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 49) (n := 1) (p := 7) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 148 = 74
    rw [rad_factor (m := 148) (n := 37) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 37) (n := 1) (p := 37) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 149 = 149
    rw [rad_factor (m := 149) (n := 1) (p := 149) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 150 = 30
    rw [rad_factor (m := 150) (n := 75) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 75) (n := 25) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 25) (n := 1) (p := 5) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt151 {n : ℕ} (h : 151 ≤ n) (h' : n ≤ 155) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 151 = 151
    rw [rad_factor (m := 151) (n := 1) (p := 151) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 152 = 38
    rw [rad_factor (m := 152) (n := 19) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 19) (n := 1) (p := 19) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 153 = 51
    rw [rad_factor (m := 153) (n := 17) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 17) (n := 1) (p := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 154 = 154
    rw [rad_factor (m := 154) (n := 77) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 77) (n := 11) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 155 = 155
    rw [rad_factor (m := 155) (n := 31) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 31) (n := 1) (p := 31) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt156 {n : ℕ} (h : 156 ≤ n) (h' : n ≤ 160) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 156 = 78
    rw [rad_factor (m := 156) (n := 39) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 39) (n := 13) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 157 = 157
    rw [rad_factor (m := 157) (n := 1) (p := 157) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 158 = 158
    rw [rad_factor (m := 158) (n := 79) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 79) (n := 1) (p := 79) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 159 = 159
    rw [rad_factor (m := 159) (n := 53) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 53) (n := 1) (p := 53) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 160 = 10
    rw [rad_factor (m := 160) (n := 5) (p := 2) (k := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt161 {n : ℕ} (h : 161 ≤ n) (h' : n ≤ 165) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 161 = 161
    rw [rad_factor (m := 161) (n := 23) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 23) (n := 1) (p := 23) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 162 = 6
    rw [rad_factor (m := 162) (n := 81) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 81) (n := 1) (p := 3) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 163 = 163
    rw [rad_factor (m := 163) (n := 1) (p := 163) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 164 = 82
    rw [rad_factor (m := 164) (n := 41) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 41) (n := 1) (p := 41) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 165 = 165
    rw [rad_factor (m := 165) (n := 55) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 55) (n := 11) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt166 {n : ℕ} (h : 166 ≤ n) (h' : n ≤ 170) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 166 = 166
    rw [rad_factor (m := 166) (n := 83) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 83) (n := 1) (p := 83) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 167 = 167
    rw [rad_factor (m := 167) (n := 1) (p := 167) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 168 = 42
    rw [rad_factor (m := 168) (n := 21) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 21) (n := 7) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 169 = 13
    rw [rad_factor (m := 169) (n := 1) (p := 13) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 170 = 170
    rw [rad_factor (m := 170) (n := 85) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 85) (n := 17) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 17) (n := 1) (p := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt171 {n : ℕ} (h : 171 ≤ n) (h' : n ≤ 175) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 171 = 57
    rw [rad_factor (m := 171) (n := 19) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 19) (n := 1) (p := 19) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 172 = 86
    rw [rad_factor (m := 172) (n := 43) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 43) (n := 1) (p := 43) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 173 = 173
    rw [rad_factor (m := 173) (n := 1) (p := 173) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 174 = 174
    rw [rad_factor (m := 174) (n := 87) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 87) (n := 29) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 29) (n := 1) (p := 29) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 175 = 35
    rw [rad_factor (m := 175) (n := 7) (p := 5) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt176 {n : ℕ} (h : 176 ≤ n) (h' : n ≤ 180) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 176 = 22
    rw [rad_factor (m := 176) (n := 11) (p := 2) (k := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 177 = 177
    rw [rad_factor (m := 177) (n := 59) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 59) (n := 1) (p := 59) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 178 = 178
    rw [rad_factor (m := 178) (n := 89) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 89) (n := 1) (p := 89) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 179 = 179
    rw [rad_factor (m := 179) (n := 1) (p := 179) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 180 = 30
    rw [rad_factor (m := 180) (n := 45) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 45) (n := 5) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 5) (n := 1) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt181 {n : ℕ} (h : 181 ≤ n) (h' : n ≤ 185) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 181 = 181
    rw [rad_factor (m := 181) (n := 1) (p := 181) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 182 = 182
    rw [rad_factor (m := 182) (n := 91) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 91) (n := 13) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 183 = 183
    rw [rad_factor (m := 183) (n := 61) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 61) (n := 1) (p := 61) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 184 = 46
    rw [rad_factor (m := 184) (n := 23) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 23) (n := 1) (p := 23) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 185 = 185
    rw [rad_factor (m := 185) (n := 37) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 37) (n := 1) (p := 37) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt186 {n : ℕ} (h : 186 ≤ n) (h' : n ≤ 190) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 186 = 186
    rw [rad_factor (m := 186) (n := 93) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 93) (n := 31) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 31) (n := 1) (p := 31) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 187 = 187
    rw [rad_factor (m := 187) (n := 17) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 17) (n := 1) (p := 17) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 188 = 94
    rw [rad_factor (m := 188) (n := 47) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 47) (n := 1) (p := 47) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 189 = 21
    rw [rad_factor (m := 189) (n := 7) (p := 3) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 7) (n := 1) (p := 7) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 190 = 190
    rw [rad_factor (m := 190) (n := 95) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 95) (n := 19) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 19) (n := 1) (p := 19) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt191 {n : ℕ} (h : 191 ≤ n) (h' : n ≤ 195) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 191 = 191
    rw [rad_factor (m := 191) (n := 1) (p := 191) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 192 = 6
    rw [rad_factor (m := 192) (n := 3) (p := 2) (k := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 3) (n := 1) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 193 = 193
    rw [rad_factor (m := 193) (n := 1) (p := 193) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 194 = 194
    rw [rad_factor (m := 194) (n := 97) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 97) (n := 1) (p := 97) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 195 = 195
    rw [rad_factor (m := 195) (n := 65) (p := 3) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 65) (n := 13) (p := 5) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 13) (n := 1) (p := 13) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radAt196 {n : ℕ} (h : 196 ≤ n) (h' : n ≤ 200) :
    radical n = smallRad n := by
  interval_cases n
  · change radical 196 = 14
    rw [rad_factor (m := 196) (n := 49) (p := 2) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 49) (n := 1) (p := 7) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 197 = 197
    rw [rad_factor (m := 197) (n := 1) (p := 197) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 198 = 66
    rw [rad_factor (m := 198) (n := 99) (p := 2) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 99) (n := 11) (p := 3) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 11) (n := 1) (p := 11) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 199 = 199
    rw [rad_factor (m := 199) (n := 1) (p := 199) (k := 1) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]
  · change radical 200 = 10
    rw [rad_factor (m := 200) (n := 25) (p := 2) (k := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    rw [rad_factor (m := 25) (n := 1) (p := 5) (k := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num [radical]

private theorem radTable_eq {n : ℕ} (h : 1 ≤ n) (h' : n ≤ 200) :
    radical n = smallRad n := by
  by_cases h5 : n ≤ 5
  · exact radAt1 (by omega) h5
  by_cases h10 : n ≤ 10
  · exact radAt6 (by omega) h10
  by_cases h15 : n ≤ 15
  · exact radAt11 (by omega) h15
  by_cases h20 : n ≤ 20
  · exact radAt16 (by omega) h20
  by_cases h25 : n ≤ 25
  · exact radAt21 (by omega) h25
  by_cases h30 : n ≤ 30
  · exact radAt26 (by omega) h30
  by_cases h35 : n ≤ 35
  · exact radAt31 (by omega) h35
  by_cases h40 : n ≤ 40
  · exact radAt36 (by omega) h40
  by_cases h45 : n ≤ 45
  · exact radAt41 (by omega) h45
  by_cases h50 : n ≤ 50
  · exact radAt46 (by omega) h50
  by_cases h55 : n ≤ 55
  · exact radAt51 (by omega) h55
  by_cases h60 : n ≤ 60
  · exact radAt56 (by omega) h60
  by_cases h65 : n ≤ 65
  · exact radAt61 (by omega) h65
  by_cases h70 : n ≤ 70
  · exact radAt66 (by omega) h70
  by_cases h75 : n ≤ 75
  · exact radAt71 (by omega) h75
  by_cases h80 : n ≤ 80
  · exact radAt76 (by omega) h80
  by_cases h85 : n ≤ 85
  · exact radAt81 (by omega) h85
  by_cases h90 : n ≤ 90
  · exact radAt86 (by omega) h90
  by_cases h95 : n ≤ 95
  · exact radAt91 (by omega) h95
  by_cases h100 : n ≤ 100
  · exact radAt96 (by omega) h100
  by_cases h105 : n ≤ 105
  · exact radAt101 (by omega) h105
  by_cases h110 : n ≤ 110
  · exact radAt106 (by omega) h110
  by_cases h115 : n ≤ 115
  · exact radAt111 (by omega) h115
  by_cases h120 : n ≤ 120
  · exact radAt116 (by omega) h120
  by_cases h125 : n ≤ 125
  · exact radAt121 (by omega) h125
  by_cases h130 : n ≤ 130
  · exact radAt126 (by omega) h130
  by_cases h135 : n ≤ 135
  · exact radAt131 (by omega) h135
  by_cases h140 : n ≤ 140
  · exact radAt136 (by omega) h140
  by_cases h145 : n ≤ 145
  · exact radAt141 (by omega) h145
  by_cases h150 : n ≤ 150
  · exact radAt146 (by omega) h150
  by_cases h155 : n ≤ 155
  · exact radAt151 (by omega) h155
  by_cases h160 : n ≤ 160
  · exact radAt156 (by omega) h160
  by_cases h165 : n ≤ 165
  · exact radAt161 (by omega) h165
  by_cases h170 : n ≤ 170
  · exact radAt166 (by omega) h170
  by_cases h175 : n ≤ 175
  · exact radAt171 (by omega) h175
  by_cases h180 : n ≤ 180
  · exact radAt176 (by omega) h180
  by_cases h185 : n ≤ 185
  · exact radAt181 (by omega) h185
  by_cases h190 : n ≤ 190
  · exact radAt186 (by omega) h190
  by_cases h195 : n ≤ 195
  · exact radAt191 (by omega) h195
  exact radAt196 (by omega) h'

private def withinEnvelope (c R : ℕ) : Bool :=
  ((6 ≤ R) && (c ≤ 9)) || ((10 ≤ R) && (c ≤ 8)) ||
  ((30 ≤ R) && (c ≤ 128)) || (43 ≤ R)

private def checkA (c a : ℕ) : Bool :=
  if a = 0 ∨ ¬(a < c-a) ∨ Nat.gcd a (c-a) ≠ 1 then true
  else withinEnvelope c (smallRad a*smallRad (c-a)*smallRad c)

private theorem checkC3 {c : ℕ} (h : 3 ≤ c) (h' : c ≤ 5) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC6 {c : ℕ} (h : 6 ≤ c) (h' : c ≤ 8) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC9 {c : ℕ} (h : 9 ≤ c) (h' : c ≤ 11) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC12 {c : ℕ} (h : 12 ≤ c) (h' : c ≤ 14) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC15 {c : ℕ} (h : 15 ≤ c) (h' : c ≤ 17) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC18 {c : ℕ} (h : 18 ≤ c) (h' : c ≤ 20) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC21 {c : ℕ} (h : 21 ≤ c) (h' : c ≤ 23) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC24 {c : ℕ} (h : 24 ≤ c) (h' : c ≤ 26) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC27 {c : ℕ} (h : 27 ≤ c) (h' : c ≤ 29) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC30 {c : ℕ} (h : 30 ≤ c) (h' : c ≤ 32) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC33 {c : ℕ} (h : 33 ≤ c) (h' : c ≤ 35) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC36 {c : ℕ} (h : 36 ≤ c) (h' : c ≤ 38) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC39 {c : ℕ} (h : 39 ≤ c) (h' : c ≤ 41) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC42 {c : ℕ} (h : 42 ≤ c) (h' : c ≤ 44) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC45 {c : ℕ} (h : 45 ≤ c) (h' : c ≤ 47) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC48 {c : ℕ} (h : 48 ≤ c) (h' : c ≤ 50) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC51 {c : ℕ} (h : 51 ≤ c) (h' : c ≤ 53) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC54 {c : ℕ} (h : 54 ≤ c) (h' : c ≤ 56) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC57 {c : ℕ} (h : 57 ≤ c) (h' : c ≤ 59) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC60 {c : ℕ} (h : 60 ≤ c) (h' : c ≤ 62) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC63 {c : ℕ} (h : 63 ≤ c) (h' : c ≤ 65) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC66 {c : ℕ} (h : 66 ≤ c) (h' : c ≤ 68) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC69 {c : ℕ} (h : 69 ≤ c) (h' : c ≤ 71) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC72 {c : ℕ} (h : 72 ≤ c) (h' : c ≤ 74) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC75 {c : ℕ} (h : 75 ≤ c) (h' : c ≤ 77) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC78 {c : ℕ} (h : 78 ≤ c) (h' : c ≤ 80) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC81 {c : ℕ} (h : 81 ≤ c) (h' : c ≤ 83) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC84 {c : ℕ} (h : 84 ≤ c) (h' : c ≤ 86) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC87 {c : ℕ} (h : 87 ≤ c) (h' : c ≤ 89) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC90 {c : ℕ} (h : 90 ≤ c) (h' : c ≤ 92) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC93 {c : ℕ} (h : 93 ≤ c) (h' : c ≤ 95) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC96 {c : ℕ} (h : 96 ≤ c) (h' : c ≤ 98) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC99 {c : ℕ} (h : 99 ≤ c) (h' : c ≤ 101) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC102 {c : ℕ} (h : 102 ≤ c) (h' : c ≤ 104) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC105 {c : ℕ} (h : 105 ≤ c) (h' : c ≤ 107) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC108 {c : ℕ} (h : 108 ≤ c) (h' : c ≤ 110) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC111 {c : ℕ} (h : 111 ≤ c) (h' : c ≤ 113) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC114 {c : ℕ} (h : 114 ≤ c) (h' : c ≤ 116) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC117 {c : ℕ} (h : 117 ≤ c) (h' : c ≤ 119) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC120 {c : ℕ} (h : 120 ≤ c) (h' : c ≤ 122) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC123 {c : ℕ} (h : 123 ≤ c) (h' : c ≤ 125) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC126 {c : ℕ} (h : 126 ≤ c) (h' : c ≤ 128) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC129 {c : ℕ} (h : 129 ≤ c) (h' : c ≤ 131) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC132 {c : ℕ} (h : 132 ≤ c) (h' : c ≤ 134) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC135 {c : ℕ} (h : 135 ≤ c) (h' : c ≤ 137) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC138 {c : ℕ} (h : 138 ≤ c) (h' : c ≤ 140) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC141 {c : ℕ} (h : 141 ≤ c) (h' : c ≤ 143) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC144 {c : ℕ} (h : 144 ≤ c) (h' : c ≤ 146) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC147 {c : ℕ} (h : 147 ≤ c) (h' : c ≤ 149) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC150 {c : ℕ} (h : 150 ≤ c) (h' : c ≤ 152) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC153 {c : ℕ} (h : 153 ≤ c) (h' : c ≤ 155) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC156 {c : ℕ} (h : 156 ≤ c) (h' : c ≤ 158) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC159 {c : ℕ} (h : 159 ≤ c) (h' : c ≤ 161) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC162 {c : ℕ} (h : 162 ≤ c) (h' : c ≤ 164) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC165 {c : ℕ} (h : 165 ≤ c) (h' : c ≤ 167) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC168 {c : ℕ} (h : 168 ≤ c) (h' : c ≤ 170) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC171 {c : ℕ} (h : 171 ≤ c) (h' : c ≤ 173) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC174 {c : ℕ} (h : 174 ≤ c) (h' : c ≤ 176) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC177 {c : ℕ} (h : 177 ≤ c) (h' : c ≤ 179) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC180 {c : ℕ} (h : 180 ≤ c) (h' : c ≤ 182) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC183 {c : ℕ} (h : 183 ≤ c) (h' : c ≤ 185) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC186 {c : ℕ} (h : 186 ≤ c) (h' : c ≤ 188) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC189 {c : ℕ} (h : 189 ≤ c) (h' : c ≤ 191) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC192 {c : ℕ} (h : 192 ≤ c) (h' : c ≤ 194) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC195 {c : ℕ} (h : 195 ≤ c) (h' : c ≤ 197) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checkC198 {c : ℕ} (h : 198 ≤ c) (h' : c ≤ 200) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  interval_cases c <;> rfl

private theorem checked {c : ℕ} (h : 3 ≤ c) (h' : c ≤ 200) :
    ((List.range (c/2+1)).all (checkA c)) = true := by
  by_cases h5 : c ≤ 5
  · exact checkC3 (by omega) h5
  by_cases h8 : c ≤ 8
  · exact checkC6 (by omega) h8
  by_cases h11 : c ≤ 11
  · exact checkC9 (by omega) h11
  by_cases h14 : c ≤ 14
  · exact checkC12 (by omega) h14
  by_cases h17 : c ≤ 17
  · exact checkC15 (by omega) h17
  by_cases h20 : c ≤ 20
  · exact checkC18 (by omega) h20
  by_cases h23 : c ≤ 23
  · exact checkC21 (by omega) h23
  by_cases h26 : c ≤ 26
  · exact checkC24 (by omega) h26
  by_cases h29 : c ≤ 29
  · exact checkC27 (by omega) h29
  by_cases h32 : c ≤ 32
  · exact checkC30 (by omega) h32
  by_cases h35 : c ≤ 35
  · exact checkC33 (by omega) h35
  by_cases h38 : c ≤ 38
  · exact checkC36 (by omega) h38
  by_cases h41 : c ≤ 41
  · exact checkC39 (by omega) h41
  by_cases h44 : c ≤ 44
  · exact checkC42 (by omega) h44
  by_cases h47 : c ≤ 47
  · exact checkC45 (by omega) h47
  by_cases h50 : c ≤ 50
  · exact checkC48 (by omega) h50
  by_cases h53 : c ≤ 53
  · exact checkC51 (by omega) h53
  by_cases h56 : c ≤ 56
  · exact checkC54 (by omega) h56
  by_cases h59 : c ≤ 59
  · exact checkC57 (by omega) h59
  by_cases h62 : c ≤ 62
  · exact checkC60 (by omega) h62
  by_cases h65 : c ≤ 65
  · exact checkC63 (by omega) h65
  by_cases h68 : c ≤ 68
  · exact checkC66 (by omega) h68
  by_cases h71 : c ≤ 71
  · exact checkC69 (by omega) h71
  by_cases h74 : c ≤ 74
  · exact checkC72 (by omega) h74
  by_cases h77 : c ≤ 77
  · exact checkC75 (by omega) h77
  by_cases h80 : c ≤ 80
  · exact checkC78 (by omega) h80
  by_cases h83 : c ≤ 83
  · exact checkC81 (by omega) h83
  by_cases h86 : c ≤ 86
  · exact checkC84 (by omega) h86
  by_cases h89 : c ≤ 89
  · exact checkC87 (by omega) h89
  by_cases h92 : c ≤ 92
  · exact checkC90 (by omega) h92
  by_cases h95 : c ≤ 95
  · exact checkC93 (by omega) h95
  by_cases h98 : c ≤ 98
  · exact checkC96 (by omega) h98
  by_cases h101 : c ≤ 101
  · exact checkC99 (by omega) h101
  by_cases h104 : c ≤ 104
  · exact checkC102 (by omega) h104
  by_cases h107 : c ≤ 107
  · exact checkC105 (by omega) h107
  by_cases h110 : c ≤ 110
  · exact checkC108 (by omega) h110
  by_cases h113 : c ≤ 113
  · exact checkC111 (by omega) h113
  by_cases h116 : c ≤ 116
  · exact checkC114 (by omega) h116
  by_cases h119 : c ≤ 119
  · exact checkC117 (by omega) h119
  by_cases h122 : c ≤ 122
  · exact checkC120 (by omega) h122
  by_cases h125 : c ≤ 125
  · exact checkC123 (by omega) h125
  by_cases h128 : c ≤ 128
  · exact checkC126 (by omega) h128
  by_cases h131 : c ≤ 131
  · exact checkC129 (by omega) h131
  by_cases h134 : c ≤ 134
  · exact checkC132 (by omega) h134
  by_cases h137 : c ≤ 137
  · exact checkC135 (by omega) h137
  by_cases h140 : c ≤ 140
  · exact checkC138 (by omega) h140
  by_cases h143 : c ≤ 143
  · exact checkC141 (by omega) h143
  by_cases h146 : c ≤ 146
  · exact checkC144 (by omega) h146
  by_cases h149 : c ≤ 149
  · exact checkC147 (by omega) h149
  by_cases h152 : c ≤ 152
  · exact checkC150 (by omega) h152
  by_cases h155 : c ≤ 155
  · exact checkC153 (by omega) h155
  by_cases h158 : c ≤ 158
  · exact checkC156 (by omega) h158
  by_cases h161 : c ≤ 161
  · exact checkC159 (by omega) h161
  by_cases h164 : c ≤ 164
  · exact checkC162 (by omega) h164
  by_cases h167 : c ≤ 167
  · exact checkC165 (by omega) h167
  by_cases h170 : c ≤ 170
  · exact checkC168 (by omega) h170
  by_cases h173 : c ≤ 173
  · exact checkC171 (by omega) h173
  by_cases h176 : c ≤ 176
  · exact checkC174 (by omega) h176
  by_cases h179 : c ≤ 179
  · exact checkC177 (by omega) h179
  by_cases h182 : c ≤ 182
  · exact checkC180 (by omega) h182
  by_cases h185 : c ≤ 185
  · exact checkC183 (by omega) h185
  by_cases h188 : c ≤ 188
  · exact checkC186 (by omega) h188
  by_cases h191 : c ≤ 191
  · exact checkC189 (by omega) h191
  by_cases h194 : c ≤ 194
  · exact checkC192 (by omega) h194
  by_cases h197 : c ≤ 197
  · exact checkC195 (by omega) h197
  exact checkC198 (by omega) h'

private theorem log_le_of_power {u v : ℝ} {p q : ℕ} (hu : 0 < u) (_hv : 0 < v)
    (hp : 0 < p) (h : u^p ≤ v^q) : Real.log u ≤ (q:ℝ)/p*Real.log v := by
  have hl := Real.log_le_log (pow_pos hu p) h
  rw [Real.log_pow,Real.log_pow] at hl
  have hp' : 0 < (p:ℝ) := by exact_mod_cast hp
  calc
    _ ≤ ((q:ℝ)*Real.log v)/p := (le_div_iff₀ hp').mpr (by simpa [mul_comm] using hl)
    _ = _ := by ring

private theorem criticalLog : Real.log 128 ≤ (7132826648167717/5000000000000000:ℝ)*Real.log 30 := by
  have h2 : (2:ℝ)*(138001631902615613903429579/398188539960975420978031425:ℝ) ≤ Real.log 2 := by
    have h := Real.sum_range_le_log_div (x := (1:ℝ)/3) (by norm_num) (by norm_num) 17
    norm_num [Finset.sum_range_succ] at h
    linarith only [h]
  have h3 : Real.log (16/15) ≤ (2:ℝ)*(181823854018194172903/5634583836546735322560:ℝ) := by
    have h := Real.log_div_le_sum_range_add (x := (1:ℝ)/31) (by norm_num) (by norm_num) 6
    norm_num [Finset.sum_range_succ] at h
    linarith only [h]
  have h128 : Real.log 128 = 7*Real.log 2 := by
    rw [show (128:ℝ)=2^7 by norm_num, Real.log_pow]
    norm_num
  have h30 : Real.log 30 = 5*Real.log 2-Real.log (16/15) := by
    rw [show (30:ℝ)=2^5/(16/15) by norm_num,Real.log_div (by norm_num) (by norm_num),Real.log_pow]
    norm_num
  rw [h128,h30]
  linarith only [h2,h3]

private theorem logEnvelope {c R : ℕ} (hc0 : 0 < c) (hc : c ≤ 200)
    (h : withinEnvelope c R = true) : Real.log (c:ℝ) ≤ (7132826648167717/5000000000000000:ℝ)*Real.log (R:ℝ) := by
  have finish {u v : ℕ} (hu : c ≤ u) (hv0 : 0 < v) (hv : v ≤ R)
      (huv : Real.log (u:ℝ) ≤ (7132826648167717/5000000000000000:ℝ)*Real.log (v:ℝ)) :
      Real.log (c:ℝ) ≤ (7132826648167717/5000000000000000:ℝ)*Real.log (R:ℝ) :=
    (Real.log_le_log (by exact_mod_cast hc0) (by exact_mod_cast hu)).trans
      (huv.trans (mul_le_mul_of_nonneg_left
        (Real.log_le_log (by exact_mod_cast hv0) (by exact_mod_cast hv)) (by norm_num)))
  have relax {u v : ℝ} {t : ℝ} (hv : 1 ≤ v) (ht : t ≤ (7132826648167717/5000000000000000:ℝ))
      (h : Real.log u ≤ t*Real.log v) : Real.log u ≤ (7132826648167717/5000000000000000:ℝ)*Real.log v :=
    h.trans (mul_le_mul_of_nonneg_right ht (Real.log_nonneg hv))
  simp only [withinEnvelope,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
  rcases h with ((h|h)|h)|h
  · apply finish h.2 (by norm_num) h.1
    exact relax (by norm_num) (by norm_num)
      (log_le_of_power (u:=9) (v:=6) (p:=3) (q:=4) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · apply finish h.2 (by norm_num) h.1
    exact relax (by norm_num) (show (1:ℝ) ≤ _ by norm_num)
      (by simpa using Real.log_le_log (show 0 < (8:ℝ) by norm_num) (show (8:ℝ) ≤ 10 by norm_num))
  · exact finish h.2 (by norm_num) h.1 (by exact_mod_cast criticalLog)
  · apply finish hc (by norm_num) h
    exact relax (by norm_num) (by norm_num)
      (log_le_of_power (u:=200) (v:=43) (p:=12) (q:=17) (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem target_bound : target_pred (7132826648167717/5000000000000000) := by
  intro c hc a ha hlt hp
  obtain ⟨hc0,hc1⟩ := Finset.mem_Icc.mp hc
  obtain ⟨ha0,ha1⟩ := Finset.mem_Icc.mp ha
  have hb0 : 1 ≤ c-a := by omega
  have hb1 : c-a ≤ 200 := by omega
  have he : a + (c-a) = c := by omega
  have hprod := abc_coprime hp
  rw [he] at hprod
  rw [lockedRad hc0 ha0 hlt,radical_mul hprod,radical_mul hp,
    radTable_eq ha0 (ha1.trans hc1),radTable_eq hb0 hb1,radTable_eq (by omega : 1≤c) hc1]
  apply logEnvelope (by omega) hc1
  have hchecked := List.all_eq_true.mp (checked hc0 hc1) a (List.mem_range.mpr (by omega))
  simpa [checkA,show a≠0 by omega,hlt,Nat.coprime_iff_gcd_eq_one.mp hp] using hchecked


end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

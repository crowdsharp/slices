import Goldbach.GoldbachRichertDeletion
import Goldbach.Wheel

/-! An explicit finite prime window discharges Richert factor coverage for
both manuscript wheel progressions, with t=k-1 and their actual lengths. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting
open ArithmeticSupports ProductCRT

def richertPrimeWindow (N : ℕ) (P : Finset ℕ) (A : ℝ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun q => q.Prime ∧ 5 ≤ q ∧ q ∉ P ∧ Real.log q < A)

theorem mem_richertPrimeWindow {N q : ℕ} {P : Finset ℕ} {A : ℝ} :
    q ∈ richertPrimeWindow N P A ↔ q ≤ N ∧ q.Prime ∧ 5 ≤ q ∧ q ∉ P ∧ Real.log q < A := by
  simp only [richertPrimeWindow, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem richertPrimeWindow_disjoint (N : ℕ) (P : Finset ℕ) (A : ℝ) :
    Disjoint (richertPrimeWindow N P A) P := by
  apply Finset.disjoint_left.mpr
  intro q hq hp
  exact (mem_richertPrimeWindow.mp hq).2.2.2.1 hp

theorem primeFactor_ge_five_of_coprime_six {n q : ℕ} (hn : n.Coprime 6)
    (hq : q ∈ n.primeFactors) : 5 ≤ q := by
  have hp := Nat.prime_of_mem_primeFactors hq
  have hcop := hn.of_dvd_left (Nat.dvd_of_mem_primeFactors hq)
  have hnot := hp.coprime_iff_not_dvd.mp hcop
  by_contra h
  have hq4 : q ≤ 4 := by omega
  interval_cases q <;> norm_num at hp hnot

theorem richertPrimeWindow_covers_factors {n N : ℕ} (hnN : n ≤ N) (hn : n.Coprime 6)
    (P : Finset ℕ) (A : ℝ) :
    ∀ q ∈ n.primeFactors, Real.log q < A → q ∈ P ∪ richertPrimeWindow N P A := by
  intro q hq hlog
  by_cases hqP : q ∈ P
  · exact Finset.mem_union_left _ hqP
  · apply Finset.mem_union_right
    apply mem_richertPrimeWindow.mpr
    obtain ⟨hp,hd,hn0⟩ := Nat.mem_primeFactors.mp hq
    exact ⟨(Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd).trans hnN,hp,
      primeFactor_ge_five_of_coprime_six hn hq,hqP,hlog⟩

theorem six_wheel_richert_penalty_bound (N c r L : ℕ) (hc : c=1 ∨ c=2)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {A : ℝ} (hA : 0 < A)
    (W : ℕ → ℝ) (hW : ∀ q ∈ richertPrimeWindow N P A, 1 ≤ W q)
    (hwindow : ∀ t < L, c*(6*t+r) ≤ N)
    (ha : ∀ t < L, 0 < 6*t+r) (hb : ∀ t < L, 0 < N-c*(6*t+r))
    (hcop : ∀ t < L, ((6*t+r)*(N-c*(6*t+r))).Coprime 6) :
    (∑ t ∈ survivorSet (Finset.range L) P (productBad N c 6 r),
      (richert A (6*t+r)+richert A (N-c*(6*t+r)))) ≤
      2*richertDeletionBudget N P (richertPrimeWindow N P A) L A W := by
  have hcprime {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) : c.Coprime p := by
    rcases hc with rfl | rfl
    · exact Nat.coprime_one_left p
    · exact two_coprime_prime_of_ge_five hp h5
  have hQ : ∀ q ∈ richertPrimeWindow N P A, q.Prime ∧ 5 ≤ q :=
    fun q hq => ⟨(mem_richertPrimeWindow.mp hq).2.1,(mem_richertPrimeWindow.mp hq).2.2.1⟩
  apply goldbach_richert_penalty_bound N c 6 r L hP (fun q hq => (hQ q hq).1)
    (richertPrimeWindow_disjoint N P A) W hW
    (fun q hq => hcprime (hQ q hq).1 (hQ q hq).2)
    (fun q hq => six_coprime_prime (hQ q hq).1 (hQ q hq).2)
    (fun p hp => hcprime (hP p hp).1 (hP p hp).2)
    (fun p hp => six_coprime_prime (hP p hp).1 (hP p hp).2) hwindow hA
  · intro t ht
    exact (ha t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).ne'
  · intro t ht
    exact (hb t (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)).ne'
  · intro t ht
    have htL := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    have hc1 : 1 ≤ c := by rcases hc with rfl | rfl <;> omega
    have hal : 6*t+r ≤ N := (Nat.le_mul_of_pos_left _ hc1).trans (hwindow t htL)
    exact richertPrimeWindow_covers_factors hal (Nat.coprime_mul_iff_left.mp (hcop t htL)).1 P A
  · intro t ht
    have htL := Finset.mem_range.mp (Finset.mem_filter.mp ht).1
    exact richertPrimeWindow_covers_factors (Nat.sub_le _ _) (Nat.coprime_mul_iff_left.mp (hcop t htL)).2 P A

theorem even_wheel_richert_penalty_bound {N : ℕ} (hN : 28 ≤ N) (heven : N % 2 = 0)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {A : ℝ} (hA : 0 < A)
    (W : ℕ → ℝ) (hW : ∀ q ∈ richertPrimeWindow N P A, 1 ≤ W q) :
    (∑ t ∈ survivorSet (Finset.range (evenLength N)) P (productBad N 1 6 (6+evenRho N)),
      (richert A (6*t+(6+evenRho N))+richert A (N-(6*t+(6+evenRho N))))) ≤
      2*richertDeletionBudget N P (richertPrimeWindow N P A) (evenLength N) A W := by
  have hw (t : ℕ) (ht : t < evenLength N) := even_wheel hN heven
    (by omega : 1 ≤ t+1) (by omega : t+1 ≤ evenLength N)
  have hshift (t : ℕ) : 6*(t+1)+evenRho N=6*t+(6+evenRho N) := by omega
  simp only [hshift] at hw
  simpa only [one_mul] using six_wheel_richert_penalty_bound N 1 (6+evenRho N) (evenLength N)
    (Or.inl rfl) hP hA W hW
    (fun t ht => by have h := (hw t ht).1; omega)
    (fun t ht => by have h := (hw t ht).2.1; omega)
    (fun t ht => by have h := (hw t ht).2.2.1; omega)
    (fun t ht => by simpa only [one_mul] using (hw t ht).2.2.2.2.2)

theorem odd_wheel_richert_penalty_bound {N : ℕ} (hN : 27 ≤ N) (hodd : N % 2 = 1)
    {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {A : ℝ} (hA : 0 < A)
    (W : ℕ → ℝ) (hW : ∀ q ∈ richertPrimeWindow N P A, 1 ≤ W q) :
    (∑ t ∈ survivorSet (Finset.range (oddLength N)) P (productBad N 2 6 (6+oddRho N)),
      (richert A (6*t+(6+oddRho N))+richert A (N-2*(6*t+(6+oddRho N))))) ≤
      2*richertDeletionBudget N P (richertPrimeWindow N P A) (oddLength N) A W := by
  have hw (t : ℕ) (ht : t < oddLength N) := odd_wheel hN hodd
    (by omega : 1 ≤ t+1) (by omega : t+1 ≤ oddLength N)
  have hshift (t : ℕ) : 6*(t+1)+oddRho N=6*t+(6+oddRho N) := by omega
  simp only [hshift] at hw
  apply six_wheel_richert_penalty_bound N 2 (6+oddRho N) (oddLength N)
    (Or.inr rfl) hP hA W hW
  · intro t ht
    have h := (hw t ht).1
    omega
  · intro t ht
    have h := (hw t ht).2.1
    omega
  · intro t ht
    have h := (hw t ht).2.2.1
    omega
  · intro t ht
    exact (hw t ht).2.2.2.2.2

end SelbergCounting
end Goldbach

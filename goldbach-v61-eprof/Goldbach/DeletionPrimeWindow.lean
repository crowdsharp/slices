import Goldbach.ArithmeticDeletionBudgets

/-! Canonical finite deletion windows for positive six-wheel components.
Component squares need only primes q with q^2 <= N. -/
open scoped BigOperators
open Classical
noncomputable section
namespace Goldbach
namespace SelbergCounting

def deletionPrimeWindow (N : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (Finset.range (N+1)).filter (fun q => q.Prime ∧ 5 ≤ q ∧ q ∉ P)

def squarePrimeWindow (N : ℕ) (P : Finset ℕ) : Finset ℕ :=
  (deletionPrimeWindow N P).filter (fun q => q^2 ≤ N)

theorem mem_deletionPrimeWindow {N q : ℕ} {P : Finset ℕ} :
    q ∈ deletionPrimeWindow N P ↔ q ≤ N ∧ q.Prime ∧ 5 ≤ q ∧ q ∉ P := by
  simp only [deletionPrimeWindow, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]

theorem deletionPrimeWindow_disjoint (N : ℕ) (P : Finset ℕ) :
    Disjoint (deletionPrimeWindow N P) P := by
  exact Finset.disjoint_left.mpr (fun _ hq hp => (mem_deletionPrimeWindow.mp hq).2.2.2 hp)

theorem squarePrimeWindow_subset (N : ℕ) (P : Finset ℕ) :
    squarePrimeWindow N P ⊆ deletionPrimeWindow N P := Finset.filter_subset _ _

theorem richertPrimeWindow_subset_deletion (N : ℕ) (P : Finset ℕ) (A : ℝ) :
    richertPrimeWindow N P A ⊆ deletionPrimeWindow N P := by
  intro q hq
  obtain ⟨hN,hp,h5,hP,_⟩ := mem_richertPrimeWindow.mp hq
  exact mem_deletionPrimeWindow.mpr ⟨hN,hp,h5,hP⟩

theorem prime_divisor_mem_deletionWindow {N n q : ℕ} (P : Finset ℕ)
    (hn : 0 < n) (hnN : n ≤ N) (hcop : n.Coprime 6)
    (havoid : ∀ p ∈ P, ¬ p ∣ n) (hp : q.Prime) (hd : q ∣ n) :
    q ∈ deletionPrimeWindow N P := by
  have hfac : q ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩
  exact mem_deletionPrimeWindow.mpr ⟨(Nat.le_of_dvd hn hd).trans hnN,hp,
    primeFactor_ge_five_of_coprime_six hcop hfac,fun h => havoid q h hd⟩

theorem prime_square_mem_squareWindow {N n q : ℕ} (P : Finset ℕ)
    (hn : 0 < n) (hnN : n ≤ N) (hcop : n.Coprime 6)
    (havoid : ∀ p ∈ P, ¬ p ∣ n) (hp : q.Prime) (hd : q^2 ∣ n) :
    q ∈ squarePrimeWindow N P := by
  have hqd : q ∣ n := (dvd_pow_self q (by decide : (2 : ℕ) ≠ 0)).trans hd
  exact Finset.mem_filter.mpr ⟨prime_divisor_mem_deletionWindow P hn hnN hcop havoid hp hqd,
    (Nat.le_of_dvd hn hd).trans hnN⟩

theorem square_penalty_full_window_eq {N a b : ℕ} (P : Finset ℕ)
    (ha : 0 < a) (hb : 0 < b) (haN : a ≤ N) (hbN : b ≤ N) :
    squarePenalty (deletionPrimeWindow N P) a b = squarePenalty (squarePrimeWindow N P) a b := by
  symm
  apply Finset.sum_subset (squarePrimeWindow_subset N P)
  intro q hq hnot
  have hn : ¬ (q^2 ∣ a ∨ q^2 ∣ b) := by
    intro h
    have hle : q^2 ≤ N := by
      rcases h with h | h
      · exact (Nat.le_of_dvd ha h).trans haN
      · exact (Nat.le_of_dvd hb h).trans hbN
    exact hnot (Finset.mem_filter.mpr ⟨hq,hle⟩)
  exact if_neg hn

end SelbergCounting
end Goldbach

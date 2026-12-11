import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.IntervalCases

open Classical

namespace SharpBounds

/-- Finite Bombieri–Vinogradov L¹ Prime Discrepancy ∑_{q=1}^{10} max_{gcd(a,q)=1} |π(100;q,a) − π(100)/φ(q)| ≤ C (`sum_{q=1..10} max_{gcd(a, q)=1} |pi(100; q, a) - pi(100)/phi(q)| <= C  (15 -> sharp 139/12 = 11.58333...)`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ f : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 10, ∀ a ∈ (Finset.Icc 0 (q - 1)).filter (fun a => Nat.Coprime a q), |((((Finset.Icc 2 100).filter (fun p => Nat.Prime p ∧ p % q = a)).card : ℕ) : ℝ) - (25 : ℝ) / (Nat.totient q : ℝ)| ≤ f q) → (∃ g : ℕ → ℝ, (∀ q ∈ Finset.Icc 1 10, ∀ a ∈ (Finset.Icc 0 (q - 1)).filter (fun a => Nat.Coprime a q), |((((Finset.Icc 2 100).filter (fun p => Nat.Prime p ∧ p % q = a)).card : ℕ) : ℝ) - (25 : ℝ) / (Nat.totient q : ℝ)| ≤ g q) ∧ ((Finset.Icc 1 10).sum g) ≤ C)

end SharpBounds

namespace SharpBounds
private theorem primes100 : (Finset.Icc 2 100).filter Nat.Prime = {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97} := by decide +kernel
private def caps (q : ℕ) : ℚ := ([0,0,1,3/2,3/2,5/4,3/2,7/6,5/4,7/6,5/4] : List ℚ)[q]?.getD 0
private def primes : Finset ℕ := {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89,97}
private theorem row1 : ∀ a : Fin 1, Nat.Coprime a.val 1 →
    |(((primes.filter (fun p => p%1=a.val)).card:ℚ)-25/(Nat.totient 1:ℚ))| ≤ caps 1 := by decide +kernel
private theorem row2 : ∀ a : Fin 2, Nat.Coprime a.val 2 →
    |(((primes.filter (fun p => p%2=a.val)).card:ℚ)-25/(Nat.totient 2:ℚ))| ≤ caps 2 := by decide +kernel
private theorem row3 : ∀ a : Fin 3, Nat.Coprime a.val 3 →
    |(((primes.filter (fun p => p%3=a.val)).card:ℚ)-25/(Nat.totient 3:ℚ))| ≤ caps 3 := by decide +kernel
private theorem row4 : ∀ a : Fin 4, Nat.Coprime a.val 4 →
    |(((primes.filter (fun p => p%4=a.val)).card:ℚ)-25/(Nat.totient 4:ℚ))| ≤ caps 4 := by decide +kernel
private theorem row5 : ∀ a : Fin 5, Nat.Coprime a.val 5 →
    |(((primes.filter (fun p => p%5=a.val)).card:ℚ)-25/(Nat.totient 5:ℚ))| ≤ caps 5 := by decide +kernel
private theorem row6 : ∀ a : Fin 6, Nat.Coprime a.val 6 →
    |(((primes.filter (fun p => p%6=a.val)).card:ℚ)-25/(Nat.totient 6:ℚ))| ≤ caps 6 := by decide +kernel
private theorem row7 : ∀ a : Fin 7, Nat.Coprime a.val 7 →
    |(((primes.filter (fun p => p%7=a.val)).card:ℚ)-25/(Nat.totient 7:ℚ))| ≤ caps 7 := by decide +kernel
private theorem row8 : ∀ a : Fin 8, Nat.Coprime a.val 8 →
    |(((primes.filter (fun p => p%8=a.val)).card:ℚ)-25/(Nat.totient 8:ℚ))| ≤ caps 8 := by decide +kernel
private theorem row9 : ∀ a : Fin 9, Nat.Coprime a.val 9 →
    |(((primes.filter (fun p => p%9=a.val)).card:ℚ)-25/(Nat.totient 9:ℚ))| ≤ caps 9 := by decide +kernel
private theorem row10 : ∀ a : Fin 10, Nat.Coprime a.val 10 →
    |(((primes.filter (fun p => p%10=a.val)).card:ℚ)-25/(Nat.totient 10:ℚ))| ≤ caps 10 := by decide +kernel
private theorem rows (q a : ℕ) (hq : q ∈ Finset.Icc 1 10) (ha : a<q) (hcop : Nat.Coprime a q) :
    |(((primes.filter (fun p => p%q=a)).card:ℚ)-25/(q.totient:ℚ))| ≤ caps q := by
  obtain ⟨hq1,hq2⟩ := Finset.mem_Icc.mp hq
  interval_cases q <;> first
  | exact row1 ⟨a,ha⟩ hcop
  | exact row2 ⟨a,ha⟩ hcop
  | exact row3 ⟨a,ha⟩ hcop
  | exact row4 ⟨a,ha⟩ hcop
  | exact row5 ⟨a,ha⟩ hcop
  | exact row6 ⟨a,ha⟩ hcop
  | exact row7 ⟨a,ha⟩ hcop
  | exact row8 ⟨a,ha⟩ hcop
  | exact row9 ⟨a,ha⟩ hcop
  | exact row10 ⟨a,ha⟩ hcop
private theorem capTotal : (∑ q ∈ Finset.Icc 1 10, caps q) = (139/12:ℚ) := by decide +kernel

theorem target_bound : target_pred (139/12) := by
  intro f hf
  refine ⟨fun q => ((caps q):ℝ),?_,?_⟩
  · intro q hq a ha
    obtain ⟨hr,hcop⟩ := Finset.mem_filter.mp ha
    obtain ⟨hq1,_⟩ := Finset.mem_Icc.mp hq
    have ha' := (Finset.mem_Icc.mp hr).2
    have hh := rows q a hq (by omega) hcop
    rw [← Finset.filter_filter,primes100]
    have cast := (Rat.cast_le (K:=ℝ)).2 hh
    push_cast at cast
    exact cast
  · have hh := congrArg (fun r : ℚ => (r:ℝ)) capTotal
    push_cast at hh
    exact hh.le
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

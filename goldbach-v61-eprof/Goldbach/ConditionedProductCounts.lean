import Goldbach.PrimePowerCRT

/-! Prime-power conditioning for the actual Goldbach product, including a
base prime already in the support. Its root factor must then be removed. -/
open scoped BigOperators
namespace Goldbach
namespace ProductCRT

def conditionedProductCount (S : Finset ℕ) (N d r L q k a : ℕ) : ℕ :=
  ((Finset.range L).filter fun t => (d*t+r) % (q^k) = a % (q^k) ∧
    ∀ p ∈ S, p ∣ (d*t+r)*(N-(d*t+r))).card

def leftPrimePowerCount (S : Finset ℕ) (N d r L q k : ℕ) : ℕ :=
  ((Finset.range L).filter fun t => q^k ∣ d*t+r ∧
    ∀ p ∈ S, p ∣ (d*t+r)*(N-(d*t+r))).card

def rightPrimePowerCount (S : Finset ℕ) (N d r L q k : ℕ) : ℕ :=
  ((Finset.range L).filter fun t => q^k ∣ N-(d*t+r) ∧
    ∀ p ∈ S, p ∣ (d*t+r)*(N-(d*t+r))).card

theorem prime_power_implies_base_residue {x q k a : ℕ} (hk : 0 < k)
    (h : x % (q^k) = a % (q^k)) : x % q = a % q :=
  Nat.ModEq.of_dvd (dvd_pow_self q (by omega)) h

theorem conditionedProductCount_eq_residue_count
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (N a d r L : ℕ)
    (hroot : q ∈ S → a % q ∈ goldbachResidues N q)
    (hwindow : ∀ t < L, d*t+r ≤ N) :
    conditionedProductCount S N d r L q k a =
      ((Finset.range L).filter fun t =>
        (d*t+r) % (q^k) = a % (q^k) ∧
        ∀ p ∈ S.erase q, (d*t+r) % p ∈ goldbachResidues N p).card := by
  unfold conditionedProductCount
  congr 1
  apply Finset.filter_congr
  intro t ht
  apply and_congr_right
  intro hm
  constructor
  · intro h p hp
    exact (mod_mem_goldbachResidues_iff (hS p (Finset.mem_erase.mp hp).2)
      (hwindow t (Finset.mem_range.mp ht))).mpr (h p (Finset.mem_erase.mp hp).2)
  · intro h p hp
    by_cases hpq : p = q
    · subst p
      apply (mod_mem_goldbachResidues_iff hq (hwindow t (Finset.mem_range.mp ht))).mp
      rw [prime_power_implies_base_residue hk hm]
      exact hroot hp
    · exact (mod_mem_goldbachResidues_iff (hS p hp)
        (hwindow t (Finset.mem_range.mp ht))).mp (h p (Finset.mem_erase.mpr ⟨hpq, hp⟩))

/-- The condition at q removes its old one-root/two-root factor. All other
local factors remain unchanged, whether or not q belonged to the support. -/
theorem conditionedProductCount_discrepancy
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (N a d r L : ℕ)
    (hdq : d.Coprime q) (hdS : ∀ p ∈ S, d.Coprime p)
    (hroot : q ∈ S → a % q ∈ goldbachResidues N q)
    (hwindow : ∀ t < L, d*t+r ≤ N) :
    |(conditionedProductCount S N d r L q k a : ℚ) -
      ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)| <
      ∏ p ∈ S.erase q, (nu N p : ℚ) := by
  rw [conditionedProductCount_eq_residue_count S hS hq hk N a d r L hroot hwindow]
  exact prime_power_conditioned_residue_discrepancy S hS hq hk N a d r L hdq hdS

theorem conditionedProductCount_error_lt_two_pow
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (N a d r L : ℕ)
    (hdq : d.Coprime q) (hdS : ∀ p ∈ S, d.Coprime p)
    (hroot : q ∈ S → a % q ∈ goldbachResidues N q)
    (hwindow : ∀ t < L, d*t+r ≤ N) :
    |(conditionedProductCount S N d r L q k a : ℚ) -
      ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)| <
      (2 : ℚ)^(S.erase q).card :=
  (conditionedProductCount_discrepancy S hS hq hk N a d r L hdq hdS hroot hwindow).trans_le
    (goldbach_remainder_le_two_pow (S.erase q) N)

theorem leftPrimePowerCount_eq_conditioned (S : Finset ℕ) (N d r L q k : ℕ) :
    leftPrimePowerCount S N d r L q k = conditionedProductCount S N d r L q k 0 := by
  simp only [leftPrimePowerCount, conditionedProductCount, Nat.dvd_iff_mod_eq_zero, Nat.zero_mod]

theorem rightPrimePowerCount_eq_conditioned (S : Finset ℕ) (N d r L q k : ℕ)
    (hwindow : ∀ t < L, d*t+r ≤ N) :
    rightPrimePowerCount S N d r L q k = conditionedProductCount S N d r L q k N := by
  unfold rightPrimePowerCount conditionedProductCount
  congr 1
  apply Finset.filter_congr
  intro t ht
  exact and_congr (Nat.modEq_iff_dvd' (hwindow t (Finset.mem_range.mp ht))).symm Iff.rfl

theorem leftPrimePowerCount_discrepancy
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (N d r L : ℕ)
    (hdq : d.Coprime q) (hdS : ∀ p ∈ S, d.Coprime p)
    (hwindow : ∀ t < L, d*t+r ≤ N) :
    |(leftPrimePowerCount S N d r L q k : ℚ) -
      ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)| <
      ∏ p ∈ S.erase q, (nu N p : ℚ) := by
  rw [leftPrimePowerCount_eq_conditioned]
  exact conditionedProductCount_discrepancy S hS hq hk N 0 d r L hdq hdS
    (fun _ => by simp [goldbachResidues]) hwindow

theorem rightPrimePowerCount_discrepancy
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {q k : ℕ} (hq : q.Prime) (hk : 0 < k) (N d r L : ℕ)
    (hdq : d.Coprime q) (hdS : ∀ p ∈ S, d.Coprime p)
    (hwindow : ∀ t < L, d*t+r ≤ N) :
    |(rightPrimePowerCount S N d r L q k : ℚ) -
      ((L : ℚ)/(q^k : ℕ))*(∏ p ∈ S.erase q, (nu N p : ℚ)/p)| <
      ∏ p ∈ S.erase q, (nu N p : ℚ) := by
  rw [rightPrimePowerCount_eq_conditioned S N d r L q k hwindow]
  exact conditionedProductCount_discrepancy S hS hq hk N N d r L hdq hdS
    (fun _ => by simp [goldbachResidues]) hwindow

/-- An incompatible prescribed residue leaves no candidate when q is already
in the support; this branch needs no invertibility hypothesis. -/
theorem conditionedProductCount_eq_zero_of_incompatible
    {S : Finset ℕ} {q k : ℕ} (hqS : q ∈ S) (hq : q.Prime) (hk : 0 < k)
    (N a d r L : ℕ) (ha : a % q ∉ goldbachResidues N q)
    (hwindow : ∀ t < L, d*t+r ≤ N) :
    conditionedProductCount S N d r L q k a = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro t ht h
  have hr := (mod_mem_goldbachResidues_iff hq
    (hwindow t (Finset.mem_range.mp ht))).mpr (h.2 q hqS)
  rw [prime_power_implies_base_residue hk h.1] at hr
  exact ha hr

end ProductCRT
end Goldbach

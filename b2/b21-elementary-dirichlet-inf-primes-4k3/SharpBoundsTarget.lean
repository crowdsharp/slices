/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B21ElementaryDirichletInfPrimes4k3Bound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B21ElementaryDirichletInfPrimes4k3Bound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/el/b21-elementary-dirichlet-inf-primes-4k3/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec: for every `P ≥ 3`, there is a prime `p ≡ 3 (mod 4)` with
    `P < p ≤ C * (∏_{q ≤ P, q prime} q) - 1` (classical Euclid-Dirichlet bound: `C = 4`). -/
def B21ElementaryDirichletInfPrimes4k3Bound (C : ℝ) : Prop :=
  ∀ P : ℕ, 3 ≤ P →
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ P < p ∧
      (p : ℝ) ≤ C * ((∏ q ∈ (Finset.range (P + 1)).filter Nat.Prime, q : ℕ) : ℝ) - 1

private theorem prime_three_divisor {n : ℕ} (hn : n % 4 = 3) :
    ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ p ∣ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hnpos : 0 < n := by omega
    let p := n.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hmpos : 0 < m := by
      by_contra! hz
      have : m = 0 := by omega
      simp [this] at hm
      omega
    change n = p * m at hm
    have hmod : (p % 4 * (m % 4)) % 4 = 3 := by
      rw [← Nat.mul_mod, ← hm]
      exact hn
    by_cases hthree : p % 4 = 3
    · exact ⟨p, hp, hthree, ⟨m, hm⟩⟩
    have hmthree : m % 4 = 3 := by
      have h₁ : p % 4 < 4 := Nat.mod_lt _ (by decide)
      have h₂ : m % 4 < 4 := Nat.mod_lt _ (by decide)
      interval_cases hpmod : p % 4 <;> interval_cases hmmod : m % 4 <;>
        simp_all only [Nat.reduceMul, Nat.reduceMod, Nat.reduceEqDiff]
    have hmlt : m < n := by
      rw [hm]
      have := Nat.mul_le_mul_right m hp.two_le
      omega
    obtain ⟨q, hq, hqthree, hqdiv⟩ := ih m hmlt hmthree
    exact ⟨q, hq, hqthree, hqdiv.trans ⟨p, by simpa [Nat.mul_comm] using hm⟩⟩

theorem target_bound : B21ElementaryDirichletInfPrimes4k3Bound (4 / 3) := by
  intro P hP
  let all := (Finset.range (P + 1)).filter Nat.Prime
  let sel := all.filter (fun p => p % 4 = 3)
  let A : ℕ := ∏ p ∈ all, p
  let B : ℕ := ∏ p ∈ sel, p
  change ∃ p : ℕ, p.Prime ∧ p % 4 = 3 ∧ P < p ∧ (p : ℝ) ≤ 4 / 3 * (A : ℝ) - 1
  have memAll {p : ℕ} (hp : p.Prime) (hle : p ≤ P) : p ∈ all :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hp⟩
  have allpos : 0 < A := Finset.prod_pos fun p hp => (Finset.mem_filter.mp hp).2.pos
  have htwo : 2 ∈ all := memAll (by decide) (by omega)
  have hthree : 3 ∈ all := memAll (by decide) hP
  by_cases hsmall : P < 5
  · have hsub : ({2, 3} : Finset ℕ) ⊆ all := by
      intro p hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl
      · exact htwo
      · exact hthree
    have hdiv := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
    have hA : (6 : ℕ) ≤ A := by
      apply Nat.le_of_dvd allpos
      simpa [Finset.prod_pair] using hdiv
    have hAr : (6 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    refine ⟨7, by decide, by decide, by omega, ?_⟩
    calc
      ((7 : ℕ) : ℝ) = 4 / 3 * 6 - 1 := by norm_num
      _ ≤ 4 / 3 * (A : ℝ) - 1 :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hAr (by norm_num)) 1
  have hfive : 5 ∈ all := memAll (by decide) (by omega)
  have hsub : insert 2 (insert 5 sel) ⊆ all := by
    intro p hp
    simp only [Finset.mem_insert] at hp
    rcases hp with rfl | rfl | hp
    · exact htwo
    · exact hfive
    · exact (Finset.mem_filter.mp hp).1
  have hf : 5 ∉ sel := fun h => by
    have := (Finset.mem_filter.mp h).2
    contradiction
  have ht : 2 ∉ insert 5 sel := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · contradiction
    · have := (Finset.mem_filter.mp h).2
      contradiction
  have hAB : 10 * B ≤ A := by
    apply Nat.le_of_dvd allpos
    have hd := Finset.prod_dvd_prod_of_subset _ _ (fun p : ℕ => p) hsub
    rw [Finset.prod_insert ht, Finset.prod_insert hf, ← Nat.mul_assoc] at hd
    exact hd
  have hbpos : 0 < B :=
    Finset.prod_pos fun p hp => (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2.pos
  let n := 4 * B - 1
  have hnm : n % 4 = 3 := by dsimp [n]; omega
  have hnp : 0 < n := by dsimp [n]; omega
  obtain ⟨p, hprime, hp3, hpd⟩ := prime_three_divisor hnm
  have hgt : P < p := by
    by_contra! hle
    have hmem : p ∈ sel := Finset.mem_filter.mpr ⟨memAll hprime hle, hp3⟩
    have hpb : p ∣ B := Finset.dvd_prod_of_mem (fun p : ℕ => p) hmem
    have hp4 : p ∣ 4 * B := Nat.dvd_mul_left_of_dvd hpb 4
    have hn1 : n + 1 = 4 * B := by dsimp [n]; omega
    rw [← hn1] at hp4
    exact hprime.not_dvd_one ((Nat.dvd_add_iff_right hpd).mpr hp4)
  have hpB : p + 1 ≤ 4 * B := by
    have := Nat.le_of_dvd hnp hpd
    dsimp [n] at this
    omega
  have hpBr : (p : ℝ) + 1 ≤ 4 * (B : ℝ) := by exact_mod_cast hpB
  have hABr : 10 * (B : ℝ) ≤ (A : ℝ) := by exact_mod_cast hAB
  have hBr : (0 : ℝ) ≤ (B : ℝ) := Nat.cast_nonneg _
  exact ⟨p, hprime, hp3, hgt, by linarith⟩

#print axioms target_bound
end SharpBounds

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/lemma-brun-pure-sieve/ -/



namespace CrowdSharp.Lemmas

/-- Exact Brun pure sieve Möbius truncation inequalities for all n ≥ 1 and r ≥ 1. -/
def brun_pure_sieve_spec : Prop :=
  ∀ (n r : ℕ), 1 ≤ n → 1 ≤ r →
    (∑ d ∈ n.divisors.filter (fun d => d.primeFactors.card ≤ 2 * r - 1),
      (ArithmeticFunction.moebius d : ℤ)) ≤ (if n = 1 then 1 else 0) ∧
    (if n = 1 then 1 else 0) ≤
      ∑ d ∈ n.divisors.filter (fun d => d.primeFactors.card ≤ 2 * r),
        (ArithmeticFunction.moebius d : ℤ)

theorem target_lemma : brun_pure_sieve_spec := by
  classical
  intro n r hn hr
  by_cases h1 : n = 1
  · subst n
    simp [Finset.filter_singleton, Nat.primeFactors_one]
  rw [ite_eq_right h1]
  let S := n.primeFactors
  have hn0 : n ≠ 0 := by omega
  have hS : 0 < S.card := Finset.card_pos.mpr
    ⟨n.minFac, Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime h1, n.minFac_dvd, hn0⟩⟩
  have hbin (k : ℕ) :
      (∑ d ∈ n.divisors.filter (fun d => d.primeFactors.card ≤ k), ArithmeticFunction.moebius d) =
      ∑ j ∈ Finset.range (k + 1), ((-1 : ℤ) ^ j) * (S.card.choose j : ℤ) := by
    let D := n.divisors.filter (fun d => d.primeFactors.card ≤ k)
    let F := S.powerset.filter (fun t => t.card ≤ k)
    have hbij : (∑ d ∈ D.filter Squarefree, ArithmeticFunction.moebius d) =
        ∑ t ∈ F, (-1 : ℤ) ^ t.card := by
      apply Finset.sum_nbij' Nat.primeFactors (fun t => ∏ p ∈ t, p)
      · intro d hd
        obtain ⟨hnD, hcard⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hd).1
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
          (Nat.primeFactors_mono (Nat.dvd_of_mem_divisors hnD) hn0), hcard⟩
      · intro t ht
        obtain ⟨hs, hk⟩ := Finset.mem_filter.mp ht
        have hsub := Finset.mem_powerset.mp hs
        have hp (p : ℕ) (hp : p ∈ t) : Nat.Prime p := Nat.prime_of_mem_primeFactors (hsub hp)
        have hsq : Squarefree (∏ p ∈ t, p) :=
          Finset.squarefree_prod_of_pairwise_isCoprime
            (fun a ha b hb hab => Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hp a ha) (hp b hb)).mpr hab))
            (fun p hp' => (hp p hp').squarefree)
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨?_, hn0⟩, ?_⟩, hsq⟩
        · exact (Finset.prod_dvd_prod_of_subset _ _ _ hsub).trans n.prod_primeFactors_dvd
        · rw [Nat.primeFactors_prod hp]
          exact hk
      · intro d hd
        exact Nat.prod_primeFactors_of_squarefree (Finset.mem_filter.mp hd).2
      · intro t ht
        exact Nat.primeFactors_prod (fun p hp => Nat.prime_of_mem_primeFactors
          (Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1 hp))
      · intro d hd
        have hsq := (Finset.mem_filter.mp hd).2
        rw [ArithmeticFunction.moebius_apply_of_squarefree hsq, ArithmeticFunction.cardFactors_apply,
          ← Nat.toFinset_factors, List.toFinset_card_of_nodup hsq.nodup_primeFactorsList]
    have hfiber :
        (∑ j ∈ Finset.range (k + 1), ∑ t ∈ F.filter (fun t => t.card = j), (-1 : ℤ) ^ t.card) =
          ∑ t ∈ F, (-1 : ℤ) ^ t.card := by
      apply Finset.sum_fiberwise_of_maps_to
      intro t ht
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp ht).2)
    calc
      _ = ∑ d ∈ D.filter Squarefree, ArithmeticFunction.moebius d := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro d hd hf
        exact ArithmeticFunction.moebius_eq_zero_of_not_squarefree
          (fun hsq => hf (Finset.mem_filter.mpr ⟨hd, hsq⟩))
      _ = ∑ t ∈ F, (-1 : ℤ) ^ t.card := hbij
      _ = _ := by
        rw [← hfiber]
        apply Finset.sum_congr rfl
        intro j hj
        have hkj : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
        have hfil : F.filter (fun t => t.card = j) = S.powersetCard j := by
          ext t
          simp only [F, Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
          exact ⟨fun ⟨⟨hs, _⟩, he⟩ => ⟨hs, he⟩, fun ⟨hs, he⟩ => ⟨⟨hs, he ▸ hkj⟩, he⟩⟩
        rw [hfil]
        calc
          _ = ∑ _t ∈ S.powersetCard j, (-1 : ℤ) ^ j := by
            apply Finset.sum_congr rfl
            intro t ht
            rw [(Finset.mem_powersetCard.mp ht).2]
          _ = _ := by simp only [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul, mul_comm]
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hS.ne'
  rw [hbin, hbin, hm, Int.alternating_sum_range_choose_eq_choose, Int.alternating_sum_range_choose_eq_choose]
  have ho : Odd (2 * r - 1) := ⟨r - 1, by omega⟩
  rw [ho.neg_one_pow, (even_two_mul r).neg_one_pow, neg_one_mul, one_mul]
  exact ⟨neg_nonpos.mpr (Int.natCast_nonneg _), Int.natCast_nonneg _⟩

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Explicit cube-root divisor bound on `[1, 1000]`: `d(n) ≤ C * n^(1/3)` (`C = 3.5`). -/
def target_pred (C : ℝ) : Prop :=
  0 < C ∧ ∀ n : ℕ, 1 ≤ n → n ≤ 1000 →
    ((Nat.divisors n).card : ℝ) ≤ C * ((n : ℝ) ^ ((1 : ℝ) / 3))

end SharpBounds

namespace SharpBounds

private def smallPrimes : Finset ℕ := {2,3,5,7}

private noncomputable def cubeWeight (w2 w3 : ℝ) (p : ℕ) : ℝ :=
  if p = 2 then w2 else if p = 3 then w3 else if p = 5 then 8/5 else if p = 7 then 8/7 else 1

private theorem weight_ge_one {w2 w3 : ℝ} (h2 : 1 ≤ w2) (h3 : 1 ≤ w3) (p : ℕ) :
    1 ≤ cubeWeight w2 w3 p := by
  unfold cubeWeight
  split
  · exact h2
  split
  · exact h3
  split <;> (try split) <;> norm_num

private theorem primePowerCube (p a : ℕ) (hp : p.Prime) :
    ((a:ℝ)+1)^3 ≤ cubeWeight 8 3 p*(p:ℝ)^a := by
  have base (b : ℕ) (hb : b ≤ 3) :
      ((b:ℝ)+1)^3 ≤ cubeWeight 8 3 p*(p:ℝ)^b := by
    rcases eq_or_ne p 2 with rfl | h₂
    · interval_cases b <;> norm_num [cubeWeight]
    rcases eq_or_ne p 3 with rfl | h₃
    · interval_cases b <;> norm_num [cubeWeight]
    rcases eq_or_ne p 5 with rfl | h₅
    · interval_cases b <;> norm_num [cubeWeight]
    rcases eq_or_ne p 7 with rfl | h₇
    · interval_cases b <;> norm_num [cubeWeight]
    have hp₈ : 8 ≤ p := by
      by_contra! h
      have h₂' := hp.two_le
      interval_cases p <;> contradiction
    have hp₈' : (8:ℝ) ≤ p := by exact_mod_cast hp₈
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 8) hp₈' b
    interval_cases b <;> norm_num [cubeWeight,h₂,h₃,h₅,h₇] at hpow ⊢ <;>
      linarith only [hpow]
  by_cases ha : a ≤ 3
  · exact base a ha
  have ha₃ : 3 ≤ a := by omega
  clear ha
  induction a,ha₃ using Nat.le_induction with
  | base => exact base 3 le_rfl
  | succ a ha ih =>
    have ha' : (3:ℝ) ≤ a := by exact_mod_cast ha
    have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
    have hm : (a:ℝ)+2 ≤ (5/4)*((a:ℝ)+1) := by linarith only [ha']
    have hc := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ (a:ℝ)+2) hm 3
    rw [mul_pow] at hc
    rw [Nat.cast_succ,pow_succ]
    calc
      _ ≤ ((a:ℝ)+2)^3 := by ring_nf; exact le_rfl
      _ ≤ (5/4:ℝ)^3*((a:ℝ)+1)^3 := hc
      _ ≤ (p:ℝ)*((a:ℝ)+1)^3 :=
        mul_le_mul_of_nonneg_right ((by norm_num : (5/4:ℝ)^3 ≤ 2).trans hp') (by positivity)
      _ ≤ (p:ℝ)*(cubeWeight 8 3 p*(p:ℝ)^a) :=
        mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg _)
      _ = _ := by ring

private theorem divisorCubeEstimate (n : ℕ) (hn : n ≠ 0) (w2 w3 : ℝ)
    (hw : ∀ p ∈ n.primeFactors, ((n.factorization p:ℝ)+1)^3 ≤
      cubeWeight w2 w3 p*(p:ℝ)^n.factorization p) :
    (n.divisors.card:ℝ)^3 ≤ (∏ p ∈ n.primeFactors,cubeWeight w2 w3 p)*(n:ℝ) := by
  have hfactor : (∏ p ∈ n.primeFactors, (p:ℝ)^n.factorization p) = (n:ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  rw [Nat.card_divisors hn,Nat.cast_prod,← Finset.prod_pow]
  push_cast
  exact (Finset.prod_le_prod₀ (fun p _ => by positivity) hw).trans_eq (by
    rw [Finset.prod_mul_distrib,hfactor])

private theorem restrictWeights {w2 w3 : ℝ} (h2 : 1 ≤ w2) (h3 : 1 ≤ w3)
    {s t : Finset ℕ} (hst : s ∩ smallPrimes ⊆ t) :
    (∏ p ∈ s, cubeWeight w2 w3 p) ≤ ∏ p ∈ t, cubeWeight w2 w3 p := by
  have he : (∏ p ∈ s ∩ smallPrimes, cubeWeight w2 w3 p) = ∏ p ∈ s,cubeWeight w2 w3 p := by
    apply Finset.prod_subset Finset.inter_subset_left
    intro p hp hnot
    have hn : p ∉ smallPrimes := fun h => hnot (Finset.mem_inter.mpr ⟨hp,h⟩)
    simp only [smallPrimes,Finset.mem_insert,Finset.mem_singleton,not_or] at hn
    simp [cubeWeight,hn.1,hn.2.1,hn.2.2.1,hn.2.2.2]
  rw [← he]
  exact Finset.prod_le_prod_of_subset_of_one_le₀ hst
    (fun p _ => zero_le_one.trans (weight_ge_one h2 h3 p)) (fun p _ _ => weight_ge_one h2 h3 p)

private theorem sharpCube (n : ℕ) (hn : 1 ≤ n) (hmax : n ≤ 1000) :
    (n.divisors.card:ℝ)^3 ≤ (4096/105:ℝ)*n := by
  have hn' : n ≠ 0 := by omega
  suffices h : ∃ w2 w3 : ℝ,
      (∀ p ∈ n.primeFactors, ((n.factorization p:ℝ)+1)^3 ≤
        cubeWeight w2 w3 p*(p:ℝ)^n.factorization p) ∧
      (∏ p ∈ n.primeFactors, cubeWeight w2 w3 p) ≤ 4096/105 by
    obtain ⟨w2,w3,hw,hprod⟩ := h
    exact (divisorCubeEstimate n hn' w2 w3 hw).trans
      (mul_le_mul_of_nonneg_right hprod (Nat.cast_nonneg _))
  by_cases hsub : smallPrimes ⊆ n.primeFactors
  · have hp5 : 5 ∣ n := Nat.dvd_of_mem_primeFactors (hsub (by decide))
    have hp7 : 7 ∣ n := Nat.dvd_of_mem_primeFactors (hsub (by decide))
    by_cases h2 : n.factorization 2 ≤ 1
    · refine ⟨4,3,?_,?_⟩
      · intro p hp
        rcases eq_or_ne p 2 with rfl | h
        · rcases (show n.factorization 2 = 0 ∨ n.factorization 2 = 1 by omega)
            with ha | ha <;> norm_num [ha,cubeWeight]
        · simpa only [cubeWeight,if_neg h] using primePowerCube p _
            (Nat.prime_of_mem_primeFactors hp)
      · refine (restrictWeights (by norm_num : (1:ℝ)≤4) (by norm_num : (1:ℝ)≤3)
          (Finset.inter_subset_right : n.primeFactors ∩ smallPrimes ⊆ smallPrimes)).trans ?_
        norm_num [smallPrimes,cubeWeight,Finset.prod_insert]
    · have h3 : n.factorization 3 ≤ 1 := by
        by_contra! h3
        have hd4 : 4 ∣ n := ((by decide : Nat.Prime 2).pow_dvd_iff_le_factorization hn').mpr
          (by omega : 2 ≤ n.factorization 2)
        have hd9 : 9 ∣ n := ((by decide : Nat.Prime 3).pow_dvd_iff_le_factorization hn').mpr
          (by omega : 2 ≤ n.factorization 3)
        have h36 : 36 ∣ n :=
          (by decide : Nat.Coprime 4 9).mul_dvd_of_dvd_of_dvd hd4 hd9
        have h180 : 180 ∣ n :=
          (by decide : Nat.Coprime 36 5).mul_dvd_of_dvd_of_dvd h36 hp5
        have hd : 1260 ∣ n :=
          (by decide : Nat.Coprime 180 7).mul_dvd_of_dvd_of_dvd h180 hp7
        exact (by omega : ¬ 1260 ≤ n) (Nat.le_of_dvd hn hd)
      refine ⟨8,8/3,?_,?_⟩
      · intro p hp
        rcases eq_or_ne p 3 with rfl | h
        · rcases (show n.factorization 3 = 0 ∨ n.factorization 3 = 1 by omega)
            with ha | ha <;> norm_num [ha,cubeWeight]
        · simpa only [cubeWeight,if_neg h] using primePowerCube p _
            (Nat.prime_of_mem_primeFactors hp)
      · refine (restrictWeights (by norm_num : (1:ℝ)≤8) (by norm_num : (1:ℝ)≤8/3)
          (Finset.inter_subset_right : n.primeFactors ∩ smallPrimes ⊆ smallPrimes)).trans ?_
        norm_num [smallPrimes,cubeWeight,Finset.prod_insert]
  · obtain ⟨p,hp,hout⟩ := Finset.not_subset.mp hsub
    refine ⟨8,3,fun q hq => primePowerCube q _ (Nat.prime_of_mem_primeFactors hq),?_⟩
    have hs : n.primeFactors ∩ smallPrimes ⊆ smallPrimes.erase p := by
      intro q hq
      obtain ⟨hqn,hqs⟩ := Finset.mem_inter.mp hq
      exact Finset.mem_erase.mpr ⟨fun he => hout (he ▸ hqn),hqs⟩
    refine (restrictWeights (by norm_num : (1:ℝ)≤8) (by norm_num : (1:ℝ)≤3) hs).trans ?_
    simp only [smallPrimes,Finset.mem_insert,Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · rw [show smallPrimes.erase 2 = {3,5,7} by decide]
      norm_num [cubeWeight, Finset.prod_insert]
    · rw [show smallPrimes.erase 3 = {2,5,7} by decide]
      norm_num [cubeWeight, Finset.prod_insert]
    · rw [show smallPrimes.erase 5 = {2,3,7} by decide]
      norm_num [cubeWeight, Finset.prod_insert]
    · rw [show smallPrimes.erase 7 = {2,3,5} by decide]
      norm_num [cubeWeight, Finset.prod_insert]

theorem target_bound : target_pred (678297493087/200000000000) := by
  refine ⟨by norm_num,?_⟩
  intro n hn hmax
  apply le_of_pow_le_pow_left₀ (by decide : (3:ℕ) ≠ 0) (by positivity)
  rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _)
    (1/3) 3,show (1/3:ℝ)*(3:ℕ)=1 by norm_num,Real.rpow_one]
  exact (sharpCube n hn hmax).trans (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))

end SharpBounds

#print axioms SharpBounds.target_bound

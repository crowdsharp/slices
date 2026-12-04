import Goldbach.InclusionExclusion
import Goldbach.WeightDecay
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.NumberTheory.Divisors

/-! Arithmetic meaning of the finite-support model. Prime supports correspond
bijectively to the positive divisors of their squarefree prime product. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

def primeProduct (P : Finset ℕ) : ℕ := ∏ p ∈ P, p

theorem primeProduct_pos {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) : 0 < primeProduct P :=
  Finset.prod_pos (fun p hp => (hP p hp).pos)

theorem primeFactors_primeProduct {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    (primeProduct P).primeFactors = P := Nat.primeFactors_prod hP

theorem primeProduct_squarefree {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (primeProduct P) := by
  induction P using Finset.induction_on with
  | empty => simp [primeProduct]
  | @insert p P hp ih =>
    have hpp := hP p (by simp)
    have hP' : ∀ q ∈ P, q.Prime := fun q hq => hP q (by simp [hq])
    have hnot : ¬ p ∣ primeProduct P := by
      intro hdiv
      have hm : p ∈ (primeProduct P).primeFactors :=
        Nat.mem_primeFactors.mpr ⟨hpp,hdiv,ne_of_gt (primeProduct_pos hP')⟩
      rw [primeFactors_primeProduct hP'] at hm
      exact hp hm
    have hcop := hpp.coprime_iff_not_dvd.mpr hnot
    simpa only [primeProduct, Finset.prod_insert hp] using
      (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, ih hP'⟩

theorem primeProduct_dvd {P d : Finset ℕ} (hd : d ⊆ P) :
    primeProduct d ∣ primeProduct P := by
  unfold primeProduct
  exact Finset.prod_dvd_prod_of_subset d P (fun p => p) hd

/-- Natural divisors, with a real cutoff so the cofactor W/d remains exact. -/
def divisorSum (P : Finset ℕ) (h : ℕ → ℝ) (W : ℝ) : ℝ :=
  ∑ n ∈ (primeProduct P).divisors,
    if (n : ℝ) ≤ W then ∏ p ∈ n.primeFactors, h p else 0

theorem supportSum_eq_divisorSum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h : ℕ → ℝ) (W : ℝ) : LogDP.supportSum P h W = divisorSum P h W := by
  unfold LogDP.supportSum divisorSum
  apply Finset.sum_bij (fun d _ => primeProduct d)
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨primeProduct_dvd (Finset.mem_powerset.mp hd),
      ne_of_gt (primeProduct_pos hP)⟩
  · intro d hd e he hde
    have hdP := Finset.mem_powerset.mp hd
    have heP := Finset.mem_powerset.mp he
    have hfac := congrArg Nat.primeFactors hde
    simpa only [primeFactors_primeProduct (fun p hp => hP p (hdP hp)),
      primeFactors_primeProduct (fun p hp => hP p (heP hp))] using hfac
  · intro n hn
    have hdiv := (Nat.mem_divisors.mp hn).1
    have hsq : Squarefree n := (primeProduct_squarefree hP).squarefree_of_dvd hdiv
    refine ⟨n.primeFactors, Finset.mem_powerset.mpr ?_, Nat.prod_primeFactors_of_squarefree hsq⟩
    intro p hp
    have hm : p ∈ (primeProduct P).primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hp,
        (Nat.dvd_of_mem_primeFactors hp).trans hdiv, ne_of_gt (primeProduct_pos hP)⟩
    rwa [primeFactors_primeProduct hP] at hm
  · intro d hd
    have hdP := Finset.mem_powerset.mp hd
    rw [primeFactors_primeProduct (fun p hp => hP p (hdP hp))]
    simp only [primeProduct, Nat.cast_prod]

/-- Excluding a support is exactly the arithmetic coprimality condition. -/
theorem coprime_primeProduct_iff {d B : Finset ℕ}
    (hd : ∀ p ∈ d, p.Prime) (hB : ∀ p ∈ B, p.Prime) :
    (primeProduct d).Coprime (primeProduct B) ↔ Disjoint d B := by
  rw [← Nat.disjoint_primeFactors (ne_of_gt (primeProduct_pos hd))
    (ne_of_gt (primeProduct_pos hB)), primeFactors_primeProduct hd, primeFactors_primeProduct hB]

/-- The paper's exact repaired inclusion-exclusion, now over natural divisors. -/
theorem divisor_inclusion_exclusion {P B : Finset ℕ} (hB : B ⊆ P)
    (hP : ∀ p ∈ P, p.Prime) (h : ℕ → ℝ) (W : ℝ) :
    divisorSum (P \ B) h W =
      ∑ d ∈ B.powerset, (-1 : ℝ)^d.card * (∏ p ∈ d, h p) *
        divisorSum (P \ d) h (W/(primeProduct d : ℝ)) := by
  rw [← supportSum_eq_divisorSum (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)]
  rw [LogDP.support_inclusion_exclusion hB (fun p hp => (hP p hp).pos)]
  apply Finset.sum_congr rfl
  intro d hd
  rw [supportSum_eq_divisorSum (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)]
  simp only [primeProduct, Nat.cast_prod]


/-- Squarefreeness plus containment of prime factors is exactly divisibility
by the squarefree prime product; in particular, zero cannot enter the sum. -/
theorem dvd_primeProduct_iff {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    n ∣ primeProduct P ↔ Squarefree n ∧ n.primeFactors ⊆ P := by
  constructor
  · intro hd
    refine ⟨(primeProduct_squarefree hP).squarefree_of_dvd hd, ?_⟩
    have hm := Nat.primeFactors_mono hd (ne_of_gt (primeProduct_pos hP))
    rwa [primeFactors_primeProduct hP] at hm
  · rintro ⟨hsq, hsub⟩
    have hd := primeProduct_dvd hsub
    simpa only [primeProduct, Nat.prod_primeFactors_of_squarefree hsq] using hd

/-- Removing primes is the coprimality restriction missing in the old formula. -/
theorem dvd_removed_iff {P B : Finset ℕ} (hP : ∀ p ∈ P, p.Prime) (hB : B ⊆ P)
    (n : ℕ) : n ∣ primeProduct (P \ B) ↔
      n ∣ primeProduct P ∧ n.Coprime (primeProduct B) := by
  have hBprime : ∀ p ∈ B, p.Prime := fun p hp => hP p (hB hp)
  rw [dvd_primeProduct_iff (fun p hp => hP p (Finset.mem_sdiff.mp hp).1),
    dvd_primeProduct_iff hP]
  constructor
  · rintro ⟨hsq,hsub⟩
    obtain ⟨hsubP,hdisj⟩ := Finset.subset_sdiff.mp hsub
    refine ⟨⟨hsq,hsubP⟩, ?_⟩
    rw [← Nat.disjoint_primeFactors hsq.ne_zero (ne_of_gt (primeProduct_pos hBprime)),
      primeFactors_primeProduct hBprime]
    exact hdisj
  · rintro ⟨⟨hsq,hsubP⟩,hcop⟩
    refine ⟨hsq, Finset.subset_sdiff.mpr ⟨hsubP, ?_⟩⟩
    have hd := hcop.disjoint_primeFactors
    rwa [primeFactors_primeProduct hBprime] at hd

theorem divisors_removed_eq_filter {P B : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hB : B ⊆ P) :
    (primeProduct (P \ B)).divisors =
      (primeProduct P).divisors.filter (fun n => n.Coprime (primeProduct B)) := by
  ext n
  constructor
  · intro hn
    have hd := (dvd_removed_iff hP hB n).mp (Nat.mem_divisors.mp hn).1
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨hd.1, ne_of_gt (primeProduct_pos hP)⟩, hd.2⟩
  · intro hn
    obtain ⟨hn,hcop⟩ := Finset.mem_filter.mp hn
    exact Nat.mem_divisors.mpr ⟨(dvd_removed_iff hP hB n).mpr
      ⟨(Nat.mem_divisors.mp hn).1,hcop⟩,
      ne_of_gt (primeProduct_pos (fun p hp => hP p (Finset.mem_sdiff.mp hp).1))⟩

theorem divisorSum_removed_eq_coprime {P B : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (hB : B ⊆ P) (h : ℕ → ℝ) (W : ℝ) :
    divisorSum (P \ B) h W = ∑ n ∈ (primeProduct P).divisors,
      if n.Coprime (primeProduct B) ∧ (n : ℝ) ≤ W then ∏ p ∈ n.primeFactors, h p else 0 := by
  unfold divisorSum
  rw [divisors_removed_eq_filter hP hB, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro n hn
  by_cases hc : n.Coprime (primeProduct B) <;> by_cases hw : (n : ℝ) ≤ W <;>
    simp only [hc, hw, and_self, and_true, and_false, true_and, false_and, if_true, if_false, ite_self]

/-- Finite-depth arithmetic form with an explicit sufficient termination bound. -/
theorem divisor_inclusion_exclusion_depth {P B : Finset ℕ} {R : ℕ} {z W : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hB : B ⊆ P) (hz : 1 ≤ z)
    (hBz : ∀ p ∈ B, z ≤ (p : ℝ)) (hcut : W < z^(R+1)) (h : ℕ → ℝ) :
    divisorSum (P \ B) h W = ∑ d ∈ B.powerset.filter (fun d => d.card ≤ R),
      (-1 : ℝ)^d.card * (∏ p ∈ d, h p) * divisorSum (P \ d) h (W/(primeProduct d : ℝ)) := by
  rw [← supportSum_eq_divisorSum (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)]
  rw [LogDP.support_inclusion_exclusion_depth hB (fun p hp => (hP p hp).one_lt.le) hz hBz hcut]
  apply Finset.sum_congr rfl
  intro d hd
  rw [supportSum_eq_divisorSum (fun p hp => hP p (Finset.mem_sdiff.mp hp).1)]
  simp only [primeProduct, Nat.cast_prod]

/-- The former abstract Selberg J is exactly the same arithmetic divisor sum. -/
theorem selbergJ_eq_divisorSum {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime)
    (h : ℕ → ℝ) (W : ℕ) : selbergJ (sieveSupport P W) h = divisorSum P h W := by
  rw [← supportSum_eq_divisorSum hP]
  unfold selbergJ sieveSupport LogDP.supportSum
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d hd
  have hc : (∏ p ∈ d, p) ≤ W ↔ (∏ p ∈ d, (p : ℝ)) ≤ (W : ℝ) := by
    rw [← Nat.cast_prod]
    exact_mod_cast (Iff.rfl : (∏ p ∈ d, p) ≤ W ↔ (∏ p ∈ d, p) ≤ W)
  simp only [hc]

end ArithmeticSupports
end Goldbach

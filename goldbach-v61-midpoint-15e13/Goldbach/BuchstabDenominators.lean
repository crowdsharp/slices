import Goldbach.BuchstabDensity
import Goldbach.J0NumericalEnvelope

/-! Exact largest-removed-prime decomposition of finite denominator sums,
and its endpoint-safe specialization to the unrestricted inclusive J0. -/
set_option Elab.async false
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace LogDP
open SelbergCounting

theorem supportSum_buchstab (P Q : Finset ℕ) (hPQ : Disjoint P Q)
    (hQ : ∀ q ∈ Q, 0 < q) (h : ℕ → ℝ) (W : ℝ) :
    supportSum (P ∪ Q) h W = supportSum P h W +
      ∑ q ∈ Q, h q*supportSum (buchstabPrefix P Q q) h (W/q) := by
  induction Q using Finset.induction_on_max with
  | h0 => simp
  | @step q Q hq ih =>
    have hqQ : q ∉ Q := fun h => lt_irrefl q (hq q h)
    have hdis : Disjoint P Q := Finset.disjoint_left.mpr
      (fun p hp hP => Finset.disjoint_left.mp hPQ hp (Finset.mem_insert_of_mem hP))
    have hqP : q ∉ P := fun hp => Finset.disjoint_left.mp hPQ hp (Finset.mem_insert_self _ _)
    have hq0 : 0 < q := hQ q (Finset.mem_insert_self _ _)
    have hQ0 : ∀ p ∈ Q, 0 < p := fun p hp => hQ p (Finset.mem_insert_of_mem hp)
    rw [Finset.union_insert, supportSum_insert (by simp [hqP, hqQ]) hq0,
      Finset.sum_insert hqQ, buchstabPrefix_insert_max P Q hq, ih hdis hQ0]
    have hs : (∑ p ∈ Q, h p*supportSum (buchstabPrefix P (insert q Q) p) h (W/p)) =
        ∑ p ∈ Q, h p*supportSum (buchstabPrefix P Q p) h (W/p) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [buchstabPrefix_insert_of_le P Q (hq p hp).le]
    rw [hs]
    ring

end LogDP
namespace ArithmeticSupports
open SelbergCounting

theorem J_buchstab {P Q : Finset ℕ}
    (hP : ∀ p ∈ P ∪ Q, p.Prime) (hPQ : Disjoint P Q) (W : ℝ) :
    J (P ∪ Q) W = J P W +
      ∑ q ∈ Q, LogDP.jWeight q * J (buchstabPrefix P Q q) (W/q) := by
  have h := LogDP.supportSum_buchstab P Q hPQ
    (fun q hq => (hP q (Finset.mem_union_right _ hq)).pos) LogDP.jWeight W
  simpa only [supportSum_eq_divisorSum hP,
    supportSum_eq_divisorSum (fun p hp => hP p (Finset.mem_union_left _ hp)),
    supportSum_eq_divisorSum (fun p hp => hP p (buchstabPrefix_subset P Q _ hp)),
    J, LogDP.jWeight] using h

/-- Missing primes include the endpoint q=W when W is prime. -/
def missingPrimes (P : Finset ℕ) (W : ℝ) : Finset ℕ := roughPrimes (⌊W⌋₊+1) \ P

theorem mem_missingPrimes {P : Finset ℕ} {W : ℝ} (hW : 0 ≤ W) {q : ℕ} :
    q ∈ missingPrimes P W ↔ q.Prime ∧ 5 ≤ q ∧ (q : ℝ) ≤ W ∧ q ∉ P := by
  simp only [missingPrimes, Finset.mem_sdiff, mem_roughPrimes]
  constructor
  · rintro ⟨⟨hq, h5, hp⟩, hn⟩
    exact ⟨hp, h5, (Nat.le_floor_iff hW).mp (by omega), hn⟩
  · rintro ⟨hp, h5, hq, hn⟩
    exact ⟨⟨by have := (Nat.le_floor_iff hW).mpr hq; omega, h5, hp⟩, hn⟩

theorem missingPrimes_disjoint (P : Finset ℕ) (W : ℝ) : Disjoint P (missingPrimes P W) :=
  Finset.disjoint_sdiff

theorem missingPrimes_union_valid {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) (W : ℝ) :
    ∀ p ∈ P ∪ missingPrimes P W, p.Prime ∧ 5 ≤ p := by
  intro p hp
  rcases Finset.mem_union.mp hp with hp | hp
  · exact hP p hp
  · have h := mem_roughPrimes.mp (Finset.mem_sdiff.mp hp).1
    exact ⟨h.2.2, h.2.1⟩

theorem J_union_missing_eq_J0 {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 ≤ W) :
    J (P ∪ missingPrimes P W) W = J0Inclusive W := by
  apply J_eq_J0Inclusive_of_cover (missingPrimes_union_valid hP W) hW
  intro p hp h5 hpW
  by_cases hm : p ∈ P
  · exact Finset.mem_union_left _ hm
  · exact Finset.mem_union_right _ ((mem_missingPrimes hW).mpr ⟨hp,h5,hpW,hm⟩)

/-- No coverage hypothesis on P is needed: the finite missing-prime window
supplies the rest of the unrestricted sum exactly. -/
theorem J0Inclusive_buchstab {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 ≤ W) :
    J0Inclusive W = J P W +
      ∑ q ∈ missingPrimes P W, LogDP.jWeight q *
        J (buchstabPrefix P (missingPrimes P W) q) (W/q) := by
  rw [← J_union_missing_eq_J0 hP hW]
  exact J_buchstab (fun p hp => (missingPrimes_union_valid hP W p hp).1)
    (missingPrimes_disjoint P W) W

theorem J0Inclusive_relaxed_lower {P : Finset ℕ}
    (hP : ∀ p ∈ P, p.Prime ∧ 5 ≤ p) {W : ℝ} (hW : 0 ≤ W) :
    J0Inclusive W - ∑ q ∈ missingPrimes P W, LogDP.jWeight q*J0Inclusive (W/q) ≤ J P W := by
  have hsum : (∑ q ∈ missingPrimes P W, LogDP.jWeight q *
      J (buchstabPrefix P (missingPrimes P W) q) (W/q)) ≤
      ∑ q ∈ missingPrimes P W, LogDP.jWeight q*J0Inclusive (W/q) := by
    apply Finset.sum_le_sum
    intro q hq
    have h5 := ((mem_missingPrimes hW).mp hq).2.1
    exact mul_le_mul_of_nonneg_left
      (J_le_J0Inclusive (fun p hp => missingPrimes_union_valid hP W p
        (buchstabPrefix_subset P (missingPrimes P W) q hp))
        (div_nonneg hW (Nat.cast_nonneg _)))
      (LogDP.jWeight_nonneg (by omega))
  have he := J0Inclusive_buchstab hP hW
  linarith

theorem roughPrimes_valid (z : ℕ) : ∀ p ∈ roughPrimes z, p.Prime ∧ 5 ≤ p :=
  fun _ hp => ⟨(mem_roughPrimes.mp hp).2.2, (mem_roughPrimes.mp hp).2.1⟩

theorem mem_missing_roughPrimes {z q : ℕ} {W : ℝ} (hW : 0 ≤ W) :
    q ∈ missingPrimes (roughPrimes z) W ↔ q.Prime ∧ 5 ≤ q ∧ z ≤ q ∧ (q : ℝ) ≤ W := by
  rw [mem_missingPrimes hW]
  constructor
  · rintro ⟨hp,h5,hq,hn⟩
    refine ⟨hp,h5,?_,hq⟩
    by_contra hzq
    exact hn (mem_roughPrimes.mpr ⟨by omega,h5,hp⟩)
  · rintro ⟨hp,h5,hzq,hq⟩
    refine ⟨hp,h5,hq,?_⟩
    intro hm
    have := (mem_roughPrimes.mp hm).1
    omega

theorem buchstabPrefix_missing_roughPrimes {z q : ℕ} {W : ℝ} (hW : 0 ≤ W)
    (hq : q ∈ missingPrimes (roughPrimes z) W) :
    buchstabPrefix (roughPrimes z) (missingPrimes (roughPrimes z) W) q = roughPrimes q := by
  have hqm := (mem_missing_roughPrimes hW).mp hq
  ext p
  simp only [buchstabPrefix, Finset.mem_union, Finset.mem_filter, mem_roughPrimes]
  constructor
  · rintro (hp | ⟨hp,hpq⟩)
    · exact ⟨hp.1.trans_le hqm.2.2.1, hp.2⟩
    · have hpm := (mem_missing_roughPrimes hW).mp hp
      exact ⟨hpq, hpm.2.1, hpm.1⟩
  · rintro ⟨hpq,h5,hprime⟩
    by_cases hpz : p < z
    · exact Or.inl ⟨hpz,h5,hprime⟩
    · exact Or.inr ⟨(mem_missing_roughPrimes hW).mpr ⟨hprime,h5,by omega,
        (by exact_mod_cast hpq.le : (p : ℝ) ≤ q).trans hqm.2.2.2⟩, hpq⟩

/-- The manuscript's exact denominator identity, with strict seed p<z
and inclusive removed window z≤q≤W. -/
theorem J_roughPrimes_buchstab (z : ℕ) {W : ℝ} (hW : 0 ≤ W) :
    J (roughPrimes z) W = J0Inclusive W -
      ∑ q ∈ missingPrimes (roughPrimes z) W, LogDP.jWeight q*J (roughPrimes q) (W/q) := by
  have he := J0Inclusive_buchstab (roughPrimes_valid z) hW
  have hs : (∑ q ∈ missingPrimes (roughPrimes z) W, LogDP.jWeight q*
      J (buchstabPrefix (roughPrimes z) (missingPrimes (roughPrimes z) W) q) (W/q)) =
      ∑ q ∈ missingPrimes (roughPrimes z) W, LogDP.jWeight q*J (roughPrimes q) (W/q) := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [buchstabPrefix_missing_roughPrimes hW hq]
  rw [hs] at he
  linarith

/-- Strictly below the first removed-prime square, relaxing all cofactors
is exact. The strict inequality is essential. -/
theorem J_roughPrimes_relaxed_exact_below_square (z : ℕ) {W : ℝ}
    (hW : 0 ≤ W) (hcut : W < (z : ℝ)^2) :
    J (roughPrimes z) W = J0Inclusive W -
      ∑ q ∈ missingPrimes (roughPrimes z) W, LogDP.jWeight q*J0Inclusive (W/q) := by
  rw [J_roughPrimes_buchstab z hW]
  congr 1
  apply Finset.sum_congr rfl
  intro q hq
  congr 1
  have hqm := (mem_missing_roughPrimes hW).mp hq
  have hq5 : (5 : ℝ) ≤ q := by exact_mod_cast hqm.2.1
  have hzq : (z : ℝ) ≤ q := by exact_mod_cast hqm.2.2.1
  have hc : W/(q : ℝ) < q := (div_lt_iff₀ (by linarith)).mpr (by nlinarith [(Nat.cast_nonneg z : (0 : ℝ) ≤ z)])
  apply J_eq_J0Inclusive_of_cover (roughPrimes_valid q) (div_nonneg hW (Nat.cast_nonneg _))
  intro p hp h5 hpW
  exact mem_roughPrimes.mpr ⟨by exact_mod_cast hpW.trans_lt hc, h5, hp⟩

end ArithmeticSupports
end Goldbach

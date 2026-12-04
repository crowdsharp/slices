import Goldbach.ArithmeticSupports

/-! Integer log-DP certificates for actual arithmetic divisor sums. Analytic
log-bin enclosures and numerical arrays remain explicit inputs. -/
open scoped BigOperators
noncomputable section
namespace Goldbach
namespace ArithmeticSupports

/-- Complete lower DP bound, reindexed to positive arithmetic divisors. -/
theorem lower_divisor_certificate (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (k : ℕ → ℕ) (n d : ℕ → ℤ) {δ W : ℝ} {B : ℕ}
    (hnd : ∀ p ∈ ps, 0 ≤ n p ∧ 0 < d p)
    (hp : ∀ p ∈ ps, p.Prime) (hδ : 0 ≤ δ) (hW : 0 < W)
    (hk : ∀ p ∈ ps, Real.log (p : ℝ) ≤ δ*(k p : ℝ))
    (hB : δ*(B : ℝ) ≤ Real.log W) :
    ((∑ b ∈ Finset.range (B+1), LogDP.lowerBins s (LogDP.factors ps k n d) b : ℤ) : ℝ) /
      (s : ℝ) ≤ divisorSum ps.toFinset (fun p => (n p : ℝ)/(d p : ℝ)) W := by
  rw [← supportSum_eq_divisorSum (fun p hp' => hp p (List.mem_toFinset.mp hp'))]
  exact LogDP.lower_certificate s hs ps hps k n d hnd
    (fun p hp' => (hp p hp').pos) hδ hW hk hB

theorem upper_divisor_certificate (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (k : ℕ → ℕ) (n d : ℕ → ℤ) {δ W : ℝ} {B : ℕ}
    (hnd : ∀ p ∈ ps, 0 ≤ n p ∧ 0 < d p)
    (hp : ∀ p ∈ ps, p.Prime) (hδ : 0 < δ)
    (hk : ∀ p ∈ ps, δ*(k p : ℝ) ≤ Real.log (p : ℝ))
    (hB : Real.log W ≤ δ*(B : ℝ)) :
    divisorSum ps.toFinset (fun p => (n p : ℝ)/(d p : ℝ)) W ≤
      ((∑ b ∈ Finset.range (B+1), LogDP.upperBins s (LogDP.factors ps k n d) b : ℤ) : ℝ) /
        (s : ℝ) := by
  rw [← supportSum_eq_divisorSum (fun p hp' => hp p (List.mem_toFinset.mp hp'))]
  exact LogDP.upper_certificate s hs ps hps k n d hnd
    (fun p hp' => (hp p hp').pos) hδ hk hB

def J (P : Finset ℕ) (W : ℝ) : ℝ := divisorSum P (fun p => 2/((p : ℝ)-2)) W
def Q (P : Finset ℕ) (W : ℝ) : ℝ := divisorSum P (fun p => 2*((p : ℝ)+1)/((p : ℝ)-2)) W

/-- The lower recurrence with coefficients 2/(p-2) certifies arithmetic J. -/
theorem lower_J_certificate (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (k : ℕ → ℕ) {δ W : ℝ} {B : ℕ}
    (hp : ∀ p ∈ ps, p.Prime ∧ 2 < p) (hδ : 0 ≤ δ) (hW : 0 < W)
    (hk : ∀ p ∈ ps, Real.log (p : ℝ) ≤ δ*(k p : ℝ))
    (hB : δ*(B : ℝ) ≤ Real.log W) :
    ((∑ b ∈ Finset.range (B+1), LogDP.lowerBins s
      (LogDP.factors ps k (fun _ => 2) (fun p => (p : ℤ)-2)) b : ℤ) : ℝ) / (s : ℝ) ≤
      J ps.toFinset W := by
  have hnd : ∀ p ∈ ps, (0 : ℤ) ≤ 2 ∧ 0 < (p : ℤ)-2 := by
    intro p hp'
    have := (hp p hp').2
    constructor <;> omega
  simpa only [J, Int.cast_ofNat, Int.cast_sub, Int.cast_natCast] using
    lower_divisor_certificate s hs ps hps k (fun _ => 2) (fun p => (p : ℤ)-2)
      hnd (fun p hp' => (hp p hp').1) hδ hW hk hB

/-- The upper recurrence with coefficients 2(p+1)/(p-2) certifies arithmetic Q. -/
theorem upper_Q_certificate (s : ℤ) (hs : 0 < s) (ps : List ℕ) (hps : ps.Nodup)
    (k : ℕ → ℕ) {δ W : ℝ} {B : ℕ}
    (hp : ∀ p ∈ ps, p.Prime ∧ 2 < p) (hδ : 0 < δ)
    (hk : ∀ p ∈ ps, δ*(k p : ℝ) ≤ Real.log (p : ℝ))
    (hB : Real.log W ≤ δ*(B : ℝ)) :
    Q ps.toFinset W ≤ ((∑ b ∈ Finset.range (B+1), LogDP.upperBins s
      (LogDP.factors ps k (fun p => 2*((p : ℤ)+1)) (fun p => (p : ℤ)-2)) b : ℤ) : ℝ) / (s : ℝ) := by
  have hnd : ∀ p ∈ ps, (0 : ℤ) ≤ 2*((p : ℤ)+1) ∧ 0 < (p : ℤ)-2 := by
    intro p hp'
    have := (hp p hp').2
    constructor <;> omega
  simpa only [Q, Int.cast_mul, Int.cast_add, Int.cast_one, Int.cast_ofNat,
    Int.cast_sub, Int.cast_natCast] using
    upper_divisor_certificate s hs ps hps k (fun p => 2*((p : ℤ)+1)) (fun p => (p : ℤ)-2)
      hnd (fun p hp' => (hp p hp').1) hδ hk hB

/-- The literal finite prime set P(6,z), with strict p<z. -/
def roughPrimes (z : ℕ) : Finset ℕ := (Finset.range z).filter (fun p => 5 ≤ p ∧ p.Prime)

theorem mem_roughPrimes {p z : ℕ} : p ∈ roughPrimes z ↔ p < z ∧ 5 ≤ p ∧ p.Prime := by
  simp [roughPrimes, and_assoc]

theorem roughPrimes_prime (z : ℕ) : ∀ p ∈ roughPrimes z, p.Prime :=
  fun _ hp => (mem_roughPrimes.mp hp).2.2

theorem roughPrimes_coprime_six (z : ℕ) : (primeProduct (roughPrimes z)).Coprime 6 := by
  unfold primeProduct
  rw [Nat.coprime_prod_left_iff]
  intro p hp
  obtain ⟨_,hp5,hpp⟩ := mem_roughPrimes.mp hp
  have h2 : p.Coprime 2 := hpp.coprime_iff_not_dvd.mpr (fun hd => by
    have := Nat.le_of_dvd (by omega : 0 < 2) hd
    omega)
  have h3 : p.Coprime 3 := hpp.coprime_iff_not_dvd.mpr (fun hd => by
    have := Nat.le_of_dvd (by omega : 0 < 3) hd
    omega)
  exact h2.mul_right h3

end ArithmeticSupports
end Goldbach

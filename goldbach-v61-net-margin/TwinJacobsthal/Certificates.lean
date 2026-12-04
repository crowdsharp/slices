import TwinJacobsthal.Basic

/-! Direct kernel-reduced certificates. These prove lower bounds, not global maximality. -/
set_option maxRecDepth 20000
set_option maxHeartbeats 0
namespace TwinJacobsthal

/-- A list enumerating distinct prime factors. -/
def PrimeSupport (ps : List ℕ) : Prop := ps.Nodup ∧ ∀ p ∈ ps, Nat.Prime p
instance (ps : List ℕ) : Decidable (PrimeSupport ps) :=
  inferInstanceAs (Decidable (ps.Nodup ∧ ∀ p ∈ ps, Nat.Prime p))

def pairedSupport1 : List ℕ := [3]
theorem pairedSupport1_valid : PrimeSupport pairedSupport1 := by decide +kernel
theorem pairedSupport1_length : pairedSupport1.length = 1 := by decide +kernel
theorem pairedSupport1_product : pairedSupport1.prod = 3 := by decide +kernel
theorem pairedGap1 : GapCertificate 3 2 4 3 := by decide +kernel
theorem pairedLower1 (L : ℕ) (h : PairedBound 3 L) : 3 ≤ L :=
  pairedGap1.lower_bound h

def pairedSupport2 : List ℕ := [3, 5]
theorem pairedSupport2_valid : PrimeSupport pairedSupport2 := by decide +kernel
theorem pairedSupport2_length : pairedSupport2.length = 2 := by decide +kernel
theorem pairedSupport2_product : pairedSupport2.prod = 15 := by decide +kernel
theorem pairedGap2 : GapCertificate 15 2 4 9 := by decide +kernel
theorem pairedLower2 (L : ℕ) (h : PairedBound 15 L) : 9 ≤ L :=
  pairedGap2.lower_bound h

def pairedSupport4 : List ℕ := [3, 5, 7, 11]
theorem pairedSupport4_valid : PrimeSupport pairedSupport4 := by decide +kernel
theorem pairedSupport4_length : pairedSupport4.length = 4 := by decide +kernel
theorem pairedSupport4_product : pairedSupport4.prod = 1155 := by decide +kernel
theorem pairedGap4 : GapCertificate 1155 2174 1258 33 := by decide +kernel
theorem pairedLower4 (L : ℕ) (h : PairedBound 1155 L) : 33 ≤ L :=
  pairedGap4.lower_bound h

def pairedSupport5 : List ℕ := [3, 5, 7, 11, 13]
theorem pairedSupport5_valid : PrimeSupport pairedSupport5 := by decide +kernel
theorem pairedSupport5_length : pairedSupport5.length = 5 := by decide +kernel
theorem pairedSupport5_product : pairedSupport5.prod = 15015 := by decide +kernel
theorem pairedGap5 : GapCertificate 15015 1922 13018 75 := by decide +kernel
theorem pairedLower5 (L : ℕ) (h : PairedBound 15015 L) : 75 ≤ L :=
  pairedGap5.lower_bound h

def pairedSupport8 : List ℕ := [2, 3, 5, 7, 13, 17, 23, 29]
theorem pairedSupport8_valid : PrimeSupport pairedSupport8 := by decide +kernel
theorem pairedSupport8_length : pairedSupport8.length = 8 := by decide +kernel
theorem pairedSupport8_product : pairedSupport8.prod = 30955470 := by decide +kernel
theorem pairedGap8 : GapCertificate 30955470 19259549 11695651 270 := by decide +kernel
theorem pairedLower8 (L : ℕ) (h : PairedBound 30955470 L) : 270 ≤ L :=
  pairedGap8.lower_bound h

def pairedSupport9 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 23, 29]
theorem pairedSupport9_valid : PrimeSupport pairedSupport9 := by decide +kernel
theorem pairedSupport9_length : pairedSupport9.length = 9 := by decide +kernel
theorem pairedSupport9_product : pairedSupport9.prod = 340510170 := by decide +kernel
theorem pairedGap9 : GapCertificate 340510170 277081379 321746521 378 := by decide +kernel
theorem pairedLower9 (L : ℕ) (h : PairedBound 340510170 L) : 378 ≤ L :=
  pairedGap9.lower_bound h

def pairedSupport10 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 41]
theorem pairedSupport10_valid : PrimeSupport pairedSupport10 := by decide +kernel
theorem pairedSupport10_length : pairedSupport10.length = 10 := by decide +kernel
theorem pairedSupport10_product : pairedSupport10.prod = 9146807670 := by decide +kernel
theorem pairedGap10 : GapCertificate 9146807670 3761324459 7562554387 462 := by decide +kernel
theorem pairedLower10 (L : ℕ) (h : PairedBound 9146807670 L) : 462 ≤ L :=
  pairedGap10.lower_bound h

def pairedSupport11 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 41]
theorem pairedSupport11_valid : PrimeSupport pairedSupport11 := by decide +kernel
theorem pairedSupport11_length : pairedSupport11.length = 11 := by decide +kernel
theorem pairedSupport11_product : pairedSupport11.prod = 265257422430 := by decide +kernel
theorem pairedGap11 : GapCertificate 265257422430 221671737869 127351185733 630 := by decide +kernel
theorem pairedLower11 (L : ℕ) (h : PairedBound 265257422430 L) : 630 ≤ L :=
  pairedGap11.lower_bound h

def pairedSupport12 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 71]
theorem pairedSupport12_valid : PrimeSupport pairedSupport12 := by decide +kernel
theorem pairedSupport12_length : pairedSupport12.length = 12 := by decide +kernel
theorem pairedSupport12_product : pairedSupport12.prod = 16995884115210 := by decide +kernel
theorem pairedGap12 : GapCertificate 16995884115210 13984086190439 6096943182601 780 := by decide +kernel
theorem pairedLower12 (L : ℕ) (h : PairedBound 16995884115210 L) : 780 ≤ L :=
  pairedGap12.lower_bound h

def pairedSupport13 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 29, 31, 53, 67, 79]
theorem pairedSupport13_valid : PrimeSupport pairedSupport13 := by decide +kernel
theorem pairedSupport13_length : pairedSupport13.length = 13 := by decide +kernel
theorem pairedSupport13_product : pairedSupport13.prod = 2446218858072990 := by decide +kernel
theorem pairedGap13 : GapCertificate 2446218858072990 1615650308443019 956521217979757 960 := by decide +kernel
theorem pairedLower13 (L : ℕ) (h : PairedBound 2446218858072990 L) : 960 ≤ L :=
  pairedGap13.lower_bound h

/-- Definition 1.1(4), counting exactly 1 ≤ h ≤ N/2. -/
def goldbachCount (P N : ℕ) : ℕ :=
  ((List.range (N / 2)).filter fun i =>
    Nat.gcd ((i + 1) * (N - (i + 1))) (6 * P) == 1).length

/-- Noncolliding prime count, for a prime-support list. -/
def noncollidingCount (N : ℕ) (ps : List ℕ) : ℕ :=
  (ps.filter fun p => (N / 2) % p != 0).length

/-- Explicit witness conditions; no upper cutoff is assumed. -/
def GoldbachWitness (k N : ℕ) (ps : List ℕ) : Prop :=
  N % 2 = 0 ∧ 26 ≤ N ∧ PrimeSupport ps ∧ (∀ p ∈ ps, 5 ≤ p) ∧
  noncollidingCount N ps = k ∧ goldbachCount ps.prod N = 0

instance (k N : ℕ) (ps : List ℕ) : Decidable (GoldbachWitness k N ps) :=
  inferInstanceAs (Decidable (N % 2 = 0 ∧ 26 ≤ N ∧ PrimeSupport ps ∧
    (∀ p ∈ ps, 5 ≤ p) ∧ noncollidingCount N ps = k ∧ goldbachCount ps.prod N = 0))

theorem goldbachWitness2 : GoldbachWitness 2 46 [5, 17, 23] := by decide +kernel
theorem goldbachWitness3 : GoldbachWitness 3 58 [5, 11, 17, 29] := by decide +kernel
theorem goldbachWitness4 : GoldbachWitness 4 94 [5, 11, 23, 41, 47] := by decide +kernel
theorem goldbachWitness5 : GoldbachWitness 5 118 [5, 11, 17, 29, 47, 59] := by decide +kernel
theorem goldbachWitness6 : GoldbachWitness 6 166 [5, 11, 17, 29, 53, 59, 83] := by decide +kernel
theorem goldbachWitness7 : GoldbachWitness 7 184 [5, 11, 17, 23, 47, 53, 71, 83] := by decide +kernel
theorem goldbachWitness8 : GoldbachWitness 8 232 [5, 7, 11, 29, 41, 53, 59, 83, 101] := by decide +kernel
theorem goldbachWitness9 : GoldbachWitness 9 262 [5, 11, 13, 23, 29, 71, 83, 89, 113, 131] := by decide +kernel
theorem goldbachWitness10 : GoldbachWitness 10 326 [5, 7, 13, 17, 19, 23, 43, 97, 103, 127, 163] := by decide +kernel
theorem goldbachWitness11 : GoldbachWitness 11 362 [5, 7, 11, 13, 17, 19, 31, 79, 139, 151, 163, 181] := by decide +kernel

-- The sharp endpoint examples in Corollary 2.2(2).
theorem goldbach_1_4 : goldbachCount 1 4 = 0 := by decide +kernel
theorem goldbach_1_6 : goldbachCount 1 6 = 1 := by decide +kernel
theorem goldbach_5_16 : goldbachCount 5 16 = 0 := by decide +kernel
theorem goldbach_5_18 : goldbachCount 5 18 = 2 := by decide +kernel

end TwinJacobsthal

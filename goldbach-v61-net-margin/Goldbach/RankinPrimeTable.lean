import Goldbach.PrimeTableAssembly
import Goldbach.IntervalListSum

/-! Refine the ordered prime-array coefficient loop to the certified finite
Rankin model. The serialized source table is checked; Python VM execution
and mutation remain outside this pure functional refinement. -/
open scoped BigOperators
open Set
namespace Goldbach
namespace RankinSeries
namespace Evaluation
open FixedPoint PrimeTable

/-- A list of keyed powers preserves the source array's indices and order. -/
def cachedPowers (s : ℤ) (L : List ℕ) (Y : ℕ → Interval) : ℕ → List (ℕ × Interval)
  | 0 => L.map (fun p => (p,exact s 1))
  | k+1 => (cachedPowers s L Y k).map (fun t => (t.1,mulCode s t.2 (Y t.1)))

theorem cachedPowers_eq (s : ℤ) (L : List ℕ) (Y : ℕ → Interval) (k : ℕ) :
    cachedPowers s L Y k = L.map (fun p => (p,power s (Y p) k)) := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [cachedPowers,ih,List.map_map,Function.comp_def,power]

theorem cachedPowers_keys (s : ℤ) (L : List ℕ) (Y : ℕ → Interval) (k : ℕ) :
    (cachedPowers s L Y k).map Prod.fst = L := by
  simp [cachedPowers_eq,List.map_map,Function.comp_def]

/-- Exact source order: update the powers, sum their direct quotients, then
subtract 2/k. The theorem is restricted to positive k. -/
def cachedCoefficient (s : ℤ) (L : List ℕ) (Y : ℕ → Interval) (k : ℕ) : Interval :=
  sub (sumList (cachedPowers s L Y k)
    (fun t => divCode s (mulCode s (exact s 2) t.2) (exact s t.1)))
    (divCode s (exact s 2) (exact s k))

theorem cachedCoefficient_eq {s : ℤ} (hs : 0 < s) {L : List ℕ}
    (hL : L.Nodup) (hpos : ∀ p ∈ L, 0 < p) (Y : ℕ → Interval)
    {k : ℕ} (hk : 0 < k) :
    cachedCoefficient s L Y k = coefficient s L.toFinset Y k := by
  have hsum : sumList L
      (fun p => divCode s (mulCode s (exact s 2) (power s (Y p) k)) (exact s p)) =
      sumInterval L.toFinset
      (fun p => divInt (mulCode s (exact s 2) (power s (Y p) k)) p) := by
    calc
      _ = sumList L (fun p => divInt (mulCode s (exact s 2) (power s (Y p) k)) p) := by
        apply sumList_congr
        intro p hp
        exact divCode_exact_den hs (by exact_mod_cast hpos p hp) _
      _ = _ := sumList_eq_sumInterval hL _
  unfold cachedCoefficient
  rw [cachedPowers_eq,sumList_map]
  change sub (sumList L _) (divCode s (exact s 2) (exact s k)) = _
  rw [hsum,divCode_exact_den hs (by exact_mod_cast hk)]
  rfl

def tableCoefficient (k : ℕ) : Interval := cachedCoefficient (10^15) sourcePrimes primeRatio k

theorem tableCoefficient_eq {k : ℕ} (hk : 0 < k) :
    tableCoefficient k = coefficient (10^15) (Cutoff.primes 20000) primeRatio k := by
  rw [tableCoefficient,cachedCoefficient_eq (by norm_num) sourcePrimes_nodup
    (fun p hp => (mem_sourcePrimes.mp hp).2.2.pos) primeRatio hk,sourcePrimes_toFinset]

theorem tableCoefficient_sound {k : ℕ} (hk : 0 < k) :
    Contains (10^15) (tableCoefficient k)
      (correctionCoefficient (Cutoff.primes 20000) smallWeight (Cutoff.ratio 20000) k) := by
  rw [tableCoefficient_eq hk]
  exact coefficient_logInputs_sound hk

def tableClipped (k : ℕ) : ℤ := max 0 (tableCoefficient k).hi

theorem tableClipped_eq {k : ℕ} (hk : 0 < k) :
    tableClipped k = clippedUnits (10^15) (Cutoff.primes 20000) primeRatio k := by
  simp only [tableClipped,tableCoefficient_eq hk,clippedUnits]

def tableCorrection (X : Interval) : ℤ :=
  ∑ j ∈ Finset.range 23,
    if 0 < tableClipped (j+1) then
      (mulCode (10^15) (point (tableClipped (j+1))) (term (10^15) X (j+1))).hi
    else 0

theorem tableCorrection_eq (X : Interval) :
    tableCorrection X = correctionUnits (10^15) (Cutoff.primes 20000) primeRatio X := by
  unfold tableCorrection correctionUnits
  apply Finset.sum_congr rfl
  intro j hj
  rw [tableClipped_eq (by omega)]
  rfl

def tableUpperUnits (A Q : Interval) : ℤ :=
  (mulCode (10^15) (exact (10^15) 2) (einEval (10^15) A)).hi+
    tableCorrection (scaledArgument A Q)+(tail24 (10^15) (scaledArgument A Q)).hi+
    (errorInterval A Q).hi

theorem tableUpperUnits_eq (A Q : Interval) :
    tableUpperUnits A Q = computedUpperUnits A Q := by
  simp only [tableUpperUnits,tableCorrection_eq,computedUpperUnits,upperConstantUnits]

theorem tableUpper_bound {A Q : Interval} {α q : ℝ}
    (hA : Contains (10^15) A α) (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15)
    (hQlo : 0 < Q.lo) (hq : Contains (10^15) Q q) :
    Revision4.upperConstant α (max q 20000) (PrimeReciprocalTail.uniformError α (max q 20000)) ≤
      (tableUpperUnits A Q : ℝ)/(10^15 : ℝ) := by
  rw [tableUpperUnits_eq]
  exact computedUpper_bound hA hAlo hAhi hQlo hq

theorem tableUpper_grid_bound {i : ℕ} (hi : i < 16) {Q : Interval} {q : ℝ}
    (hQlo : 0 < Q.lo) (hq : Contains (10^15) Q q) :
    Revision4.upperConstant (Revision4.alpha i) (max q 20000)
        (PrimeReciprocalTail.uniformError (Revision4.alpha i) (max q 20000)) ≤
      (tableUpperUnits (alphaInput i) Q : ℝ)/(10^15 : ℝ) := by
  rw [tableUpperUnits_eq]
  exact computedUpper_grid_bound hi hQlo hq

theorem table_log_bound {P : Finset ℕ}
    (hprime : ∀ p ∈ P, p.Prime) (hP5 : ∀ p ∈ P, 5 ≤ p)
    (hS : Cutoff.primes 20000 ⊆ P) {A Q : Interval} {α q z B : ℝ}
    (hA : Contains (10^15) A α) (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15)
    (hQlo : 0 < Q.lo) (hq : Contains (10^15) Q q) (hz : max q 20000 ≤ z)
    (hPz : ∀ p ∈ P, (p : ℝ) < z)
    (hRS : ∀ t ∈ Icc 20000 z,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min z 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t) :
    LogDP.rankinLog P (α/Real.log z) ≤ (tableUpperUnits A Q : ℝ)/(10^15 : ℝ) := by
  rw [tableUpperUnits_eq]
  exact computed_log_bound hprime hP5 hS hA hAlo hAhi hQlo hq hz hPz hRS hfinite

end Evaluation
end RankinSeries
end Goldbach

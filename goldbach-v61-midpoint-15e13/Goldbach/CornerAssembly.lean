import Goldbach.CornerBands
import Goldbach.CornerEvaluator

/-! Assemble all thirty finite corners with the above-cutoff constant.
The corner evaluator checks and the two prime-distribution inputs remain
explicit; no complete output table is imported as an axiom. -/
open Set
namespace Goldbach
namespace RankinSeries
namespace Corner
open FixedPoint Evaluation PrimeTable

def cornerUnits (A Q : Interval) (j : ℕ) : ℤ :=
  sumUnits (cutoffUnits (node Q (j+1))) (exponentUnits A (node Q j))

def Checks (A Q : Interval) (j : ℕ) : Prop :=
  0 < (node Q j).lo ∧ ExpBounds (point (node Q (j+1)).hi) ∧
    TermChecks (cutoffUnits (node Q (j+1))) (exponentUnits A (node Q j))
instance (A Q : Interval) (j : ℕ) : Decidable (Checks A Q j) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def raiseCorners (f : ℕ → ℤ) (base : ℤ) : ℕ → ℤ
  | 0 => base
  | n+1 => max (raiseCorners f base n) (f n)

theorem raiseCorners_eq_fold (f : ℕ → ℤ) (base : ℤ) (n : ℕ) :
    raiseCorners f base n = (List.range n).foldl (fun acc j => max acc (f j)) base := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [raiseCorners,ih,List.range_succ,List.foldl_append]
    rfl

theorem base_le_raiseCorners (f : ℕ → ℤ) (base : ℤ) (n : ℕ) :
    base ≤ raiseCorners f base n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact ih.trans (le_max_left _ _)

theorem term_le_raiseCorners (f : ℕ → ℤ) (base : ℤ) {n j : ℕ} (hj : j < n) :
    f j ≤ raiseCorners f base n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases hjn : j < n
    · exact (ih hjn).trans (le_max_left _ _)
    · have he : j = n := by omega
      subst j
      exact le_max_right _ _

def precomputeUnits (A Q : Interval) : ℤ :=
  if startInt Q < 20000 then raiseCorners (cornerUnits A Q) (tableUpperUnits A Q) 30
  else tableUpperUnits A Q

theorem base_le_precompute (A Q : Interval) : tableUpperUnits A Q ≤ precomputeUnits A Q := by
  unfold precomputeUnits
  split_ifs
  · exact base_le_raiseCorners _ _ _
  · exact le_rfl

theorem corner_le_precompute {A Q : Interval} (hbranch : startInt Q < 20000)
    {j : ℕ} (hj : j < 30) : cornerUnits A Q j ≤ precomputeUnits A Q := by
  rw [precomputeUnits,if_pos hbranch]
  exact term_le_raiseCorners _ _ hj

theorem below_precompute_bound {P : Finset ℕ} {A Q : Interval} {α qmin q : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hA : Contains (10^15) A α) (hα : 0 ≤ α)
    (hQ : Contains (10^15) Q qmin) (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q)
    (hq20 : q < 20000)
    (hchecks : startInt Q < 20000 → ∀ j < 30, Checks A Q j) :
    LogDP.rankinLog P (α/Real.log q) ≤ (precomputeUnits A Q : ℝ)/(10^15 : ℝ) := by
  have hbranch := below_cutoff_branch hQ hmin hqmin hq20
  obtain ⟨j,hj,hl,hu⟩ := nodes_cover hQ hmin hqmin hq20.le
  have hc := hchecks hbranch j hj
  have hb := corner_bound hprime h5 hPq (by linarith : 0 < q) hq20.le hA hα
    hc.1 hl hu hc.2.1 hc.2.2
  change LogDP.rankinLog P (α/Real.log q) ≤ (cornerUnits A Q j : ℝ)/(10^15 : ℝ) at hb
  have hm : (cornerUnits A Q j : ℝ) ≤ (precomputeUnits A Q : ℝ) := by
    exact_mod_cast corner_le_precompute hbranch hj
  exact hb.trans (div_le_div_of_nonneg_right hm (by norm_num))

/-- Uniform result for the complete pure precompute_rr_above model. The
finite corner guards and both analytic prime-tail assumptions are explicit. -/
theorem precompute_log_bound {P : Finset ℕ} {A Q : Interval} {α qmin q B : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hS : 20000 ≤ q → Cutoff.primes 20000 ⊆ P)
    (hA : Contains (10^15) A α) (hAlo : 0 ≤ A.lo) (hAhi : A.hi ≤ 4*10^15)
    (hQlo : 0 < Q.lo) (hQ : Contains (10^15) Q qmin)
    (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q)
    (hchecks : startInt Q < 20000 → ∀ j < 30, Checks A Q j)
    (hRS : ∀ t ∈ Icc 20000 q,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min q 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t) :
    LogDP.rankinLog P (α/Real.log q) ≤ (precomputeUnits A Q : ℝ)/(10^15 : ℝ) := by
  by_cases hbelow : q < 20000
  · exact below_precompute_bound hprime h5 hPq hA (input_range_of_assertions hA hAlo hAhi).1
      hQ hmin hqmin hbelow hchecks
  · have hq20 : 20000 ≤ q := le_of_not_gt hbelow
    have hb := table_log_bound hprime h5 (hS hq20) hA hAlo hAhi hQlo hQ
      (max_le hqmin hq20) hPq hRS hfinite
    have hm : (tableUpperUnits A Q : ℝ) ≤ (precomputeUnits A Q : ℝ) := by
      exact_mod_cast base_le_precompute A Q
    exact hb.trans (div_le_div_of_nonneg_right hm (by norm_num))

theorem precompute_grid_bound {P : Finset ℕ} {i : ℕ} (hi : i < 16)
    {Q : Interval} {qmin q B : ℝ}
    (hprime : ∀ p ∈ P, p.Prime) (h5 : ∀ p ∈ P, 5 ≤ p) (hPq : ∀ p ∈ P, (p : ℝ) < q)
    (hS : 20000 ≤ q → Cutoff.primes 20000 ⊆ P)
    (hQlo : 0 < Q.lo) (hQ : Contains (10^15) Q qmin)
    (hmin : 293 ≤ qmin) (hqmin : qmin ≤ q)
    (hchecks : startInt Q < 20000 → ∀ j < 30, Checks (alphaInput i) Q j)
    (hRS : ∀ t ∈ Icc 20000 q,
      |PrimeReciprocalTail.harmonic t-(Real.log (Real.log t)+B)| ≤ PrimeReciprocalTail.delta t)
    (hfinite : ∀ t ∈ Icc 20000 (min q 100000000),
      Real.log (Real.log t)+B ≤ PrimeReciprocalTail.harmonic t) :
    LogDP.rankinLog P ((Revision4.alpha i)/Real.log q) ≤
      (precomputeUnits (alphaInput i) Q : ℝ)/(10^15 : ℝ) :=
  precompute_log_bound hprime h5 hPq hS (alphaInput_sound i) (alphaInput_assertions hi).1
    (alphaInput_assertions hi).2 hQlo hQ hmin hqmin hchecks hRS hfinite

end Corner
end RankinSeries
end Goldbach

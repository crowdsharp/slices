import Pass72Head
import Pass73Floor
import Pass70ProductCheck
import BrunTitchmarsh.CoprimePrimeList

namespace TwinBrunSieve.Certificate73
open Certificate70 BrunTitchmarsh
open scoped BigOperators

private theorem scale_step {p : ℕ} (hp : p.Prime) (u : ℕ) :
    (lowerStep u p : ℝ)/10^18 ≤ (u : ℝ)/10^18 * prefixFactor p := by
  by_cases h : p ≤ 2
  · have he : p = 2 := by have := hp.two_le; omega
    simp [he, lowerStep, prefixFactor_two]
  · simp only [lowerStep, if_neg h]
    have ha := Certificate72.product_step (p:=p) (by omega) u
    unfold Certificate71.lowerProduct at ha
    rw [Nat.mul_assoc] at ha
    linarith only [ha]

private theorem fold_bounds (ps : List ℕ) (hd : ps.Nodup) (hp : ∀ p ∈ ps, Nat.Prime p)
    (u : ℕ) : ((ps.foldl lowerStep u : ℕ) : ℝ)/10^18 ≤
      (u : ℝ)/10^18 * (∏ p ∈ ps.toFinset, prefixFactor p) := by
  induction ps generalizing u with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp hd
    have ha := hp p (by simp)
    have hb := ih ht (fun q h => hp q (List.mem_cons_of_mem _ h)) (lowerStep u p)
    rw [List.toFinset_cons, Finset.prod_insert (by simpa using hn), ← mul_assoc]
    apply le_trans hb
    exact mul_le_mul_of_nonneg_right (scale_step ha u) (Finset.prod_nonneg fun q h =>
      (factor_unit_interval (hp q (List.mem_cons_of_mem _ (List.mem_toFinset.mp h)))).1.le)

theorem donor_prefix_lower {N : ℕ} (hN : N ≤ 3002000) :
    (((coprimeBasePrimes N).foldl lowerStep 1000000000000000000 : ℕ) : ℝ)/10^18 ≤ twinPrefix N := by
  have hc := coprimeBasePrimes_covers hN
  have he : (coprimeBasePrimes N).toFinset = (Finset.range (N+1)).filter Nat.Prime := by
    ext p
    simp only [List.mem_toFinset, hc p, Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff,
      and_true, and_comm]
    exact ⟨fun h => ⟨h.2.1,h.1⟩,fun h => ⟨h.2,h.1,Nat.coprime_one_right _⟩⟩
  have hd : (coprimeBasePrimes N).Nodup :=
    (coprimeBasePrimes_sorted N).imp (fun hab => Nat.ne_of_lt hab)
  have hr := fold_bounds _ hd (fun p hp => ((hc p).mp hp).1) 1000000000000000000
  rw [he, Finset.prod_filter] at hr
  norm_num only [Nat.cast_ofNat, Nat.reducePow, one_mul, div_self (by norm_num : (1000000000000000000:ℝ) ≠ 0)] at hr
  simpa only [twinPrefix,show (10:ℝ)^18=1000000000000000000 by norm_num] using hr
end TwinBrunSieve.Certificate73

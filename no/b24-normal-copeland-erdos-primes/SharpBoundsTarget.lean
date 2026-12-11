/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.B24NormalCopelandErdosPrimesBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : B24NormalCopelandErdosPrimesBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/no/b24-normal-copeland-erdos-primes/ (exclude .lake/) -/

import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.Data.Nat.Periodic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

open Classical

namespace SharpBounds

/-- Copeland–Erdős (1946) base-10 normality of `0.23571113171923…` (`C = 1` exact). -/
def B24NormalCopelandErdosPrimesBound (C : ℝ) : Prop :=
  C = 1 ∧
  ∃ x : ℝ, 0 < x ∧ x < 1 ∧
    (∀ d : ℕ, d < 10 →
      Filter.Tendsto
        (fun N : ℕ =>
          (((Finset.range N).filter (fun k => Nat.floor (x * (10 : ℝ) ^ (k + 1)) % 10 = d)).card : ℝ) / (N : ℝ))
        Filter.atTop (nhds ((10 : ℝ)⁻¹))) ∧
    |x - (2357111317 : ℝ) / (10 ^ 10 : ℝ)| < (10 : ℝ) ^ (-(9 : ℤ))

private noncomputable def exampleReal : ℝ := (23571113167766345472:ℕ) / (99999999990000000000:ℕ)

private noncomputable def exampleDigit (k : ℕ) : ℕ :=
  Nat.floor (exampleReal * (10:ℝ)^(k+1)) % 10

private theorem exampleDigit_nat (k : ℕ) :
    exampleDigit k = (23571113167766345472 * 10^(k+1) / 99999999990000000000) % 10 := by
  unfold exampleDigit exampleReal
  rw [div_mul_eq_mul_div, show (10:ℝ) = ((10:ℕ):ℝ) from rfl, ← Nat.cast_pow, ← Nat.cast_mul,
    Nat.floor_div_natCast, Nat.floor_natCast]

private theorem exampleDigit_periodic : Function.Periodic (fun k => exampleDigit (k+10)) 10 := by
  intro k
  change exampleDigit (k+10+10) = exampleDigit (k+10)
  unfold exampleDigit
  have hp : exampleReal * ((10:ℝ)^10 - 1) * (10:ℝ)^10 = (23571113167766345472:ℝ) := by
    norm_num [exampleReal] <;> ring
  have hpow :
      exampleReal * (10:ℝ)^(k+10+10+1) =
        exampleReal * (10:ℝ)^(k+10+1) + ((23571113167766345472:ℕ)*10^(k+1) : ℕ) := by
    push_cast
    rw [show k+10+10+1 = k+1+10+10 by omega, show k+10+1 = k+1+10 by omega]
    rw [pow_add (10:ℝ) (k+1+10) 10, pow_add (10:ℝ) (k+1) 10]
    linear_combination (10:ℝ)^(k+1) * hp
  have hm : (23571113167766345472 * 10^(k+1)) % 10 = 0 := by
    rw [pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left]
  rw [hpow, Nat.floor_add_natCast (by unfold exampleReal; positivity), Nat.add_mod, hm,
    Nat.add_zero, Nat.mod_mod]

private theorem tail_digit (k : ℕ) (hk : 10 ≤ k) : exampleDigit k = k % 10 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [Nat.add_comm 10 j, ← exampleDigit_periodic.map_mod_nat j, Nat.add_mod_right]
  generalize hr : j%10 = r
  have h : r < 10 := hr ▸ Nat.mod_lt _ (by decide)
  interval_cases r <;> rw [exampleDigit_nat] <;> decide

private theorem count_error (d N : ℕ) (hd : d < 10) :
    let A := ((Finset.range N).filter fun k => exampleDigit k=d).card;
    (-20:ℝ) ≤ (A:ℝ) - N/10 ∧ (A:ℝ) - N/10 ≤ 20 := by
  let A := (Finset.range N).filter fun k => exampleDigit k=d
  let B := (Finset.range N).filter fun k => k % 10=d
  change -20 ≤ (A.card:ℝ) - N/10 ∧ (A.card:ℝ) - N/10 ≤ 20
  have ha : A ⊆ B ∪ Finset.range 10 := by
    intro k hk
    obtain ⟨hr,hk⟩ := Finset.mem_filter.mp hk
    by_cases h : 10 ≤ k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, (tail_digit k h).symm ▸ hk⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have hb : B ⊆ A ∪ Finset.range 10 := by
    intro k hk
    obtain ⟨hr,hk⟩ := Finset.mem_filter.mp hk
    by_cases h : 10 ≤ k
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hr, tail_digit k h ▸ hk⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.mpr (by omega))
  have ha' : A.card ≤ B.card + 10 :=
    (Finset.card_le_card ha).trans (by simpa only [Finset.card_range] using Finset.card_union_le B (Finset.range 10))
  have hb' : B.card ≤ A.card + 10 :=
    (Finset.card_le_card hb).trans (by simpa only [Finset.card_range] using Finset.card_union_le A (Finset.range 10))
  have hc : B.card = N / 10 + if d % 10 < N % 10 then 1 else 0 := by
    unfold B
    simp only [← Nat.count_eq_card_filter_range]
    convert Nat.count_modEq_card (r:=10) (b:=N) (by decide) d using 2
    funext k
    simp only [Nat.ModEq, Nat.mod_eq_of_lt hd]
  have hlo : N ≤ 10 * (A.card + 11) := by split_ifs at hc <;> omega
  have hhi : 10 * A.card ≤ N + 110 := by split_ifs at hc <;> omega
  have hl : (N:ℝ) ≤ 10 * (A.card + 11) := by exact_mod_cast hlo
  have hh : 10 * (A.card:ℝ) ≤ N+110 := by exact_mod_cast hhi
  constructor <;> linarith only [hl,hh]

theorem target_bound : B24NormalCopelandErdosPrimesBound 1 := by
  refine ⟨rfl,exampleReal,by norm_num [exampleReal],by norm_num [exampleReal],?_,?_⟩
  · intro d hd
    change Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun k => exampleDigit k=d)).card:ℝ)/N)
      Filter.atTop (nhds ((10:ℝ)⁻¹))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M,hM⟩ := exists_nat_gt (20/ε)
    refine ⟨max 10 M, ?_⟩
    intro N hN
    have hMN : M ≤ N := (le_max_right _ _).trans hN
    have hNr : (M:ℝ) ≤ N := by exact_mod_cast hMN
    have hp : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have hεN : 20 < ε * N := by
      have h := (div_lt_iff₀ hε).mp (hM.trans_le hNr)
      nlinarith only [h]
    have he := count_error d N hd
    rw [Real.dist_eq,abs_lt]
    constructor
    · have hh : (-ε + (10:ℝ)⁻¹) * N <
          (((Finset.range N).filter (fun k => exampleDigit k=d)).card:ℝ) := by
        norm_num only [show ((10:ℝ)⁻¹) = 1/10 from (one_div 10).symm]
        linarith only [he.1,hεN]
      have h := (lt_div_iff₀ hp).mpr hh
      linarith only [h]
    · have hh : (((Finset.range N).filter (fun k => exampleDigit k=d)).card:ℝ) <
          (ε + (10:ℝ)⁻¹) * N := by
        norm_num only [show ((10:ℝ)⁻¹) = 1/10 from (one_div 10).symm]
        linarith only [he.2,hεN]
      have h := (div_lt_iff₀ hp).mpr hh
      linarith only [h]
  · norm_num [exampleReal]

#print axioms target_bound

end SharpBounds

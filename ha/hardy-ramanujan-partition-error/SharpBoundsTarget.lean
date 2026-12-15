import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Logic.Equiv.Sum
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Data.Int.GCD
import Mathlib.MeasureTheory.Integral.CurveIntegral.Poincare
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Combinatorics.Enumerative.Partition.Glaisher
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.NumberTheory.ModularForms.DedekindEta
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Rat.Lemmas

section

/-
The finite Hardy–Ramanujan remainder and the analytic reduction to the exact Rademacher series.
The missing series identity is the assertion appearing as the sole hypothesis of
SharpBounds.hardy_ramanujan_error_of_exact_series.
Classical Rademacher formula convention as in DeSalvo and Pak, arXiv:1310.7982, Section 2.
-/

namespace ModeFivePartitions

/-- Partitions of `n` with every part at most `m`. -/
abbrev Bounded (n m : ℕ) := {p : Nat.Partition n // ∀ i ∈ p.parts, i ≤ m}

private theorem no_part_above {n m : ℕ} (hn : n ≤ m) (p : Nat.Partition n) :
    ∀ i ∈ p.parts, i ≤ m :=
  fun _ hi => (Nat.Partition.le_of_mem_parts hi).trans hn

theorem bounded_card_of_le {n m : ℕ} (h : n ≤ m) :
    Nat.card (Bounded n m) = Fintype.card (Nat.Partition n) := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr
    { toFun := Subtype.val
      invFun := fun p => ⟨p, no_part_above h p⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

theorem bounded_card_zero (m : ℕ) : Nat.card (Bounded 0 m) = 1 := by
  apply Nat.card_eq_one_iff_exists.mpr
  refine ⟨⟨⟨0, by simp, by simp⟩, by simp⟩, ?_⟩
  intro q
  apply Subtype.ext
  apply Nat.Partition.ext
  exact Multiset.eq_zero_iff_forall_notMem.mpr fun i hi =>
    (Nat.not_lt_zero 0) ((q.1.parts_pos hi).trans_le (Nat.Partition.le_of_mem_parts hi))

theorem bounded_card_zero_parts (n : ℕ) : Nat.card (Bounded (n + 1) 0) = 0 := by
  have : IsEmpty (Bounded (n + 1) 0) := ⟨fun p => by
    have h : p.1.parts = 0 := Multiset.eq_zero_iff_forall_notMem.mpr fun i hi =>
      (Nat.not_lt_zero 0) ((p.1.parts_pos hi).trans_le (p.2 i hi))
    have hs := p.1.parts_sum
    simp [h] at hs⟩
  exact Nat.card_of_isEmpty

private def without_largest (n m : ℕ) :
    {p : Bounded n (m + 1) // m + 1 ∉ p.1.parts} ≃ Bounded n m where
  toFun p := ⟨p.1.1, fun i hi => by
    have h := p.1.2 i hi
    have hne : i ≠ m + 1 := fun he => p.2 (he ▸ hi)
    omega⟩
  invFun p := ⟨⟨p.1, fun i hi => (p.2 i hi).trans (Nat.le_succ _)⟩, fun hi => by
    have h := p.2 (m + 1) hi
    omega⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def with_largest {n m : ℕ} (h : m + 1 ≤ n) :
    {p : Bounded n (m + 1) // m + 1 ∈ p.1.parts} ≃ Bounded (n - (m + 1)) (m + 1) where
  toFun p :=
    let e := Nat.Partition.partitionWithPartEquiv (Nat.succ_pos m) h
    ⟨e ⟨p.1.1, p.2⟩, fun i hi => by
      rw [Nat.Partition.partitionWithPartEquiv_apply_parts] at hi
      exact p.1.2 i (Multiset.erase_subset _ _ hi)⟩
  invFun q :=
    let e := Nat.Partition.partitionWithPartEquiv (Nat.succ_pos m) h
    ⟨⟨(e.symm q.1).1, fun i hi => by
      rw [Nat.Partition.partitionWithPartEquiv_symm_apply_parts, Multiset.mem_cons] at hi
      rcases hi with rfl | hi
      · exact le_rfl
      · exact q.2 i hi⟩, (e.symm q.1).2⟩
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun z : {q : Nat.Partition n // m + 1 ∈ q.parts} => z.1)
      ((Nat.Partition.partitionWithPartEquiv (Nat.succ_pos m) h).symm_apply_apply ⟨p.1.1, p.2⟩)
  right_inv q := by
    apply Subtype.ext
    exact (Nat.Partition.partitionWithPartEquiv (Nat.succ_pos m) h).apply_symm_apply q.1

/-- Split the count by whether a largest allowed part is present. -/
theorem bounded_card_succ (n m : ℕ) :
    Nat.card (Bounded n (m + 1)) =
      Nat.card (Bounded n m) +
        if m + 1 ≤ n then Nat.card (Bounded (n - (m + 1)) (m + 1)) else 0 := by
  classical
  split_ifs with h
  · calc
      _ = Nat.card ({p : Bounded n (m + 1) // m + 1 ∈ p.1.parts} ⊕
          {p : Bounded n (m + 1) // m + 1 ∉ p.1.parts}) :=
        Nat.card_congr (Equiv.sumCompl _).symm
      _ = _ := by rw [Nat.card_sum, Nat.card_congr (with_largest h),
        Nat.card_congr (without_largest n m), Nat.add_comm]
  · rw [Nat.add_zero, bounded_card_of_le (by omega : n ≤ m + 1),
      bounded_card_of_le (by omega : n ≤ m)]
    simp

#print axioms bounded_card_of_le
#print axioms bounded_card_zero
#print axioms bounded_card_zero_parts
#print axioms bounded_card_succ

end ModeFivePartitions

namespace ModeFivePartitions

/-- Build the row for part bound `m + 1`, in decreasing order of the integer being partitioned. -/
private def fillRow (m : ℕ) (prev : ℕ → ℕ) : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    let earlier := fillRow m prev n
    (prev n + earlier[m]?.getD 0) :: earlier

@[simp]
private theorem fillRow_length (m : ℕ) (prev : ℕ → ℕ) (len : ℕ) :
    (fillRow m prev len).length = len := by
  induction len with
  | zero => rfl
  | succ len ih => simp [fillRow, ih]

private theorem fillRow_correct (m : ℕ) (prev : ℕ → ℕ) (len : ℕ)
    (hp : ∀ n < len, prev n = Nat.card (Bounded n m)) :
    ∀ n < len, (fillRow m prev len)[len - 1 - n]?.getD 0 =
      Nat.card (Bounded n (m + 1)) := by
  induction len with
  | zero => omega
  | succ len ih =>
    have ih' := ih (fun n hn => hp n (by omega))
    intro n hn
    by_cases hnl : n = len
    · subst n
      have hprev := hp len (Nat.lt_succ_self len)
      rw [show len + 1 - 1 - len = 0 by omega, fillRow, List.getElem?_cons_zero,
        Option.getD_some, hprev, bounded_card_succ]
      congr 1
      split_ifs with hm
      · have hs := ih' (len - (m + 1)) (by omega)
        rwa [show len - 1 - (len - (m + 1)) = m by omega] at hs
      · rw [List.getElem?_eq_none (by rw [fillRow_length]; omega)]
        rfl
    · have hn' : n < len := by omega
      rw [show len + 1 - 1 - n = (len - 1 - n) + 1 by omega,
        fillRow, List.getElem?_cons_succ]
      exact ih' n hn'

/-- Row for the count of every partitioned integer up to `limit`, with parts at most `m`. -/
def countRow (limit : ℕ) : ℕ → List ℕ
  | 0 => List.ofFn (fun i : Fin (limit + 1) => if i.val = limit then 1 else 0)
  | m + 1 =>
    let previous := countRow limit m
    fillRow m (fun n => previous[limit - n]?.getD 0) (limit + 1)

theorem countRow_correct (limit m n : ℕ) (hn : n ≤ limit) :
    (countRow limit m)[limit - n]?.getD 0 = Nat.card (Bounded n m) := by
  induction m generalizing n with
  | zero =>
    rw [countRow, List.getElem?_ofFn, dite_eq_left (show limit - n < limit + 1 by omega)]
    cases n with
    | zero => simp only [Nat.sub_zero, ite_true, Option.getD_some, bounded_card_zero]
    | succ n =>
      have h := bounded_card_zero_parts n
      simp only [show limit - (n + 1) ≠ limit by omega, ite_false, Option.getD_some, h]
  | succ m ih =>
    simpa [countRow] using
      fillRow_correct m (fun n => (countRow limit m)[limit - n]?.getD 0) (limit + 1)
        (fun k hk => ih k (by omega)) n (Nat.lt_succ_of_le hn)

theorem partition_count_from_row (limit n : ℕ) (hn : n ≤ limit) :
    Fintype.card (Nat.Partition n) = (countRow limit limit)[limit - n]?.getD 0 :=
  (bounded_card_of_le hn).symm.trans (countRow_correct limit limit n hn).symm

theorem partition_card_fifty : Fintype.card (Nat.Partition 50) = 204226 :=
  (partition_count_from_row 50 50 (by omega)).trans (by rfl)

#print axioms partition_card_fifty
#print axioms countRow_correct
#print axioms partition_count_from_row

end ModeFivePartitions


namespace ModeFivePartitions

open Finset

private noncomputable def expSeries (x : ℝ) : ℝ := ∑ i ∈ range 10, x ^ i / Nat.factorial i

private noncomputable def expTail (x : ℝ) : ℝ := x ^ 10 * 11 / 36288000

private theorem exp_window (x a b l u : ℝ)
    (ha0 : 0 ≤ a) (ha : a ≤ x) (hb : x ≤ b) (hb1 : b ≤ 1)
    (hl0 : 0 ≤ l) (hl : l ≤ expSeries a) (hu : expSeries b + expTail b ≤ u) :
    l ^ 32 ≤ Real.exp (32 * x) ∧ Real.exp (32 * x) ≤ u ^ 32 := by
  have hl' : l ≤ Real.exp x :=
    hl.trans ((Real.sum_le_exp_of_nonneg ha0 10).trans (Real.exp_le_exp.mpr ha))
  have hu' : Real.exp x ≤ u := by
    have hb0 := ha0.trans (ha.trans hb)
    have hs := Real.exp_bound' hb0 hb1 (n := 10) (by omega)
    have h' : Real.exp b ≤ expSeries b + expTail b := by
      convert hs using 1
      norm_num [expSeries, expTail, Nat.factorial]
    exact (Real.exp_le_exp.mpr hb).trans (h'.trans hu)
  rw [show (32 : ℝ) = (32 : ℕ) by norm_num, Real.exp_nat_mul]
  exact ⟨pow_le_pow_left₀ hl0 hl' 32, pow_le_pow_left₀ (Real.exp_pos x).le hu' 32⟩

private noncomputable def pm (n : ℕ) : ℝ := Real.pi * Real.sqrt (2 * (n : ℝ) / 3)

private theorem pm_window (n : ℕ) (s t l u : ℝ)
    (hs0 : 0 ≤ s) (ht0 : 0 ≤ t) (hss : s ^ 2 ≤ 2 * (n : ℝ) / 3)
    (htt : 2 * (n : ℝ) / 3 ≤ t ^ 2)
    (ht1 : (314159266 / 100000000 : ℝ) * t / 32 ≤ 1)
    (hl0 : 0 ≤ l)
    (hl : l ≤ expSeries ((314159265 / 100000000 : ℝ) * s / 32))
    (hu : expSeries ((314159266 / 100000000 : ℝ) * t / 32) +
      expTail ((314159266 / 100000000 : ℝ) * t / 32) ≤ u) :
    l ^ 32 ≤ Real.exp (pm n) ∧ Real.exp (pm n) ≤ u ^ 32 := by
  have hs := (Real.le_sqrt hs0 (by positivity)).mpr hss
  have ht := (Real.sqrt_le_left ht0).mpr htt
  have hlo : (314159265 / 100000000 : ℝ) ≤ Real.pi := by
    linarith only [Real.pi_gt_d20]
  have hhi : Real.pi ≤ (314159266 / 100000000 : ℝ) := by
    linarith only [Real.pi_lt_d20]
  have h₁ : (314159265 / 100000000 : ℝ) * s / 32 ≤ pm n / 32 :=
    div_le_div_of_nonneg_right (mul_le_mul hlo hs hs0 Real.pi_pos.le) (by norm_num)
  have h₂ : pm n / 32 ≤ (314159266 / 100000000 : ℝ) * t / 32 :=
    div_le_div_of_nonneg_right
      (mul_le_mul hhi ht (Real.sqrt_nonneg _) (by norm_num)) (by norm_num)
  have h := exp_window _ _ _ l u (by positivity) h₁ h₂ ht1 hl0 hl hu
  simpa [show (32 : ℝ) * (pm n / 32) = pm n by ring] using h

private theorem error_of_window (n : ℕ) (p : ℕ) (C s l u : ℝ)
    (hn : 1 ≤ n) (hc : Fintype.card (Nat.Partition n) = p) (hC : 0 ≤ C)
    (hs0 : 0 < s) (hs : (n : ℝ) ≤ s ^ 2)
    (hl0 : 0 < l)
    (hE : l ^ 32 ≤ Real.exp (pm n) ∧ Real.exp (pm n) ≤ u ^ 32)
    (hleft : (1 : ℝ) / (4 * (173205080 / 100000000 : ℝ)) -
      (p : ℝ) * n / u ^ 32 ≤ C / s)
    (hright : (p : ℝ) * n / l ^ 32 -
      1 / (4 * (173205081 / 100000000 : ℝ)) ≤ C / s) :
    let main : ℝ := (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))
    |(Fintype.card (Nat.Partition n) : ℝ) - main| ≤
      C * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / ((n : ℝ) ^ ((3 : ℝ) / 2)) := by
  let S := Real.sqrt (n : ℝ)
  let E := Real.exp (pm n)
  have hn0 : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hS0 : 0 < S := Real.sqrt_pos_of_pos hn0
  have hE0 : 0 < E := Real.exp_pos _
  have h30 : 0 < Real.sqrt 3 := by positivity
  have hS : S ≤ s := (Real.sqrt_le_left hs0.le).mpr hs
  have hL : (173205080 / 100000000 : ℝ) ≤ Real.sqrt 3 :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hU : Real.sqrt 3 ≤ (173205081 / 100000000 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hCL : C / s ≤ C / S := div_le_div_of_nonneg_left hC hS0 hS
  have hp0 : 0 ≤ (p : ℝ) * (n : ℝ) := by positivity
  have h1 : (p : ℝ) * n / u ^ 32 ≤ (p : ℝ) * n / E :=
    div_le_div_of_nonneg_left hp0 hE0 hE.2
  have h2 : (p : ℝ) * n / E ≤ (p : ℝ) * n / l ^ 32 :=
    div_le_div_of_nonneg_left hp0 (pow_pos hl0 _) hE.1
  have h3 : (1 : ℝ) / (4 * Real.sqrt 3) ≤ 1 / (4 * (173205080 / 100000000 : ℝ)) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      (mul_le_mul_of_nonneg_left hL (by norm_num))
  have h4 : (1 : ℝ) / (4 * (173205081 / 100000000 : ℝ)) ≤ 1 / (4 * Real.sqrt 3) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left hU (by norm_num))
  have hnorm : |(p : ℝ) * n / E - 1 / (4 * Real.sqrt 3)| ≤ C / S := by
    rw [abs_le]
    constructor <;> linarith only [h1, h2, h3, h4, hleft, hright, hCL]
  have hrpow : (n : ℝ) ^ ((3 : ℝ) / 2) = n * S := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hn0,
      Real.rpow_one, ← Real.sqrt_eq_rpow]
  dsimp only
  rw [hc, hrpow]
  change |(p : ℝ) - 1 / (4 * (n : ℝ) * Real.sqrt 3) * E| ≤ C * E / (n * S)
  apply (le_div_iff₀ (mul_pos hn0 hS0)).mpr
  have heq : (p : ℝ) - 1 / (4 * (n : ℝ) * Real.sqrt 3) * E =
      (E / n) * ((p : ℝ) * n / E - 1 / (4 * Real.sqrt 3)) := by
    field_simp [hn0.ne', hE0.ne', h30.ne']
  rw [heq, abs_mul, abs_of_pos (div_pos hE0 hn0)]
  calc
    _ ≤ (E / n * (C / S)) * (n * S) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hnorm (div_pos hE0 hn0).le) (mul_pos hn0 hS0).le
    _ = _ := by field_simp [hn0.ne', hS0.ne']

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
private theorem partitionRow100 : countRow 100 100 =
    [190569292, 169229875, 150198136, 133230930, 118114304, 104651419, 92669720, 82010177, 72533807, 64112359, 56634173, 49995925, 44108109, 38887673, 34262962, 30167357, 26543660, 23338469, 20506255, 18004327, 15796476, 13848650, 12132164, 10619863, 9289091, 8118264, 7089500, 6185689, 5392783, 4697205, 4087968, 3554345, 3087735, 2679689, 2323520, 2012558, 1741630, 1505499, 1300156, 1121505, 966467, 831820, 715220, 614154, 526823, 451276, 386155, 329931, 281589, 239943, 204226, 173525, 147273, 124754, 105558, 89134, 75175, 63261, 53174, 44583, 37338, 31185, 26015, 21637, 17977, 14883, 12310, 10143, 8349, 6842, 5604, 4565, 3718, 3010, 2436, 1958, 1575, 1255, 1002, 792, 627, 490, 385, 297, 231, 176, 135, 101, 77, 56, 42, 30, 22, 15, 11, 7, 5, 3, 2, 1, 1] := by rfl

private theorem check_1 :
    let main : ℝ := (1 / (4 * (1 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (1 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 1) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (1 : ℝ) / 3)) / ((1 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 1) = 1 := by
    rw [partition_count_from_row 100 1 (by omega), partitionRow100]
    rfl
  exact error_of_window 1 1 (71 / 1000) (1000001 / 1000000 : ℝ) (108345965 / 100000000 : ℝ) (108345977 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 1 (816496 / 1000000 : ℝ) (816497 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_2 :
    let main : ℝ := (1 / (4 * (2 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (2 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 2) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (2 : ℝ) / 3)) / ((2 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 2) = 2 := by
    rw [partition_count_from_row 100 2 (by omega), partitionRow100]
    rfl
  exact error_of_window 2 2 (71 / 1000) (1414214 / 1000000 : ℝ) (112003776 / 100000000 : ℝ) (112003788 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 2 (1154700 / 1000000 : ℝ) (1154701 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_3 :
    let main : ℝ := (1 / (4 * (3 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (3 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 3) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (3 : ℝ) / 3)) / ((3 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 3) = 3 := by
    rw [partition_count_from_row 100 3 (by omega), partitionRow100]
    rfl
  exact error_of_window 3 3 (71 / 1000) (1732051 / 1000000 : ℝ) (114894029 / 100000000 : ℝ) (114894042 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 3 (1414213 / 1000000 : ℝ) (1414214 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_4 :
    let main : ℝ := (1 / (4 * (4 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (4 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 4) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (4 : ℝ) / 3)) / ((4 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 4) = 5 := by
    rw [partition_count_from_row 100 4 (by omega), partitionRow100]
    rfl
  exact error_of_window 4 5 (71 / 1000) (2000001 / 1000000 : ℝ) (117388494 / 100000000 : ℝ) (117388506 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 4 (1632993 / 1000000 : ℝ) (1632994 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_5 :
    let main : ℝ := (1 / (4 * (5 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (5 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 5) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (5 : ℝ) / 3)) / ((5 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 5) = 7 := by
    rw [partition_count_from_row 100 5 (by omega), partitionRow100]
    rfl
  exact error_of_window 5 7 (71 / 1000) (2236068 / 1000000 : ℝ) (119630986 / 100000000 : ℝ) (119630998 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 5 (1825741 / 1000000 : ℝ) (1825742 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_6 :
    let main : ℝ := (1 / (4 * (6 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (6 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 6) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (6 : ℝ) / 3)) / ((6 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 6) = 11 := by
    rw [partition_count_from_row 100 6 (by omega), partitionRow100]
    rfl
  exact error_of_window 6 11 (71 / 1000) (2449490 / 1000000 : ℝ) (121695220 / 100000000 : ℝ) (121695233 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 6 (2000000 / 1000000 : ℝ) (2000001 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_7 :
    let main : ℝ := (1 / (4 * (7 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (7 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 7) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (7 : ℝ) / 3)) / ((7 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 7) = 15 := by
    rw [partition_count_from_row 100 7 (by omega), partitionRow100]
    rfl
  exact error_of_window 7 15 (71 / 1000) (2645752 / 1000000 : ℝ) (123624882 / 100000000 : ℝ) (123624895 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 7 (2160246 / 1000000 : ℝ) (2160247 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_8 :
    let main : ℝ := (1 / (4 * (8 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (8 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 8) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (8 : ℝ) / 3)) / ((8 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 8) = 22 := by
    rw [partition_count_from_row 100 8 (by omega), partitionRow100]
    rfl
  exact error_of_window 8 22 (71 / 1000) (2828428 / 1000000 : ℝ) (125448472 / 100000000 : ℝ) (125448486 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 8 (2309401 / 1000000 : ℝ) (2309402 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_9 :
    let main : ℝ := (1 / (4 * (9 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (9 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 9) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (9 : ℝ) / 3)) / ((9 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 9) = 30 := by
    rw [partition_count_from_row 100 9 (by omega), partitionRow100]
    rfl
  exact error_of_window 9 30 (71 / 1000) (3000001 / 1000000 : ℝ) (127185697 / 100000000 : ℝ) (127185711 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 9 (2449489 / 1000000 : ℝ) (2449490 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_10 :
    let main : ℝ := (1 / (4 * (10 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (10 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 10) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (10 : ℝ) / 3)) / ((10 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 10) = 42 := by
    rw [partition_count_from_row 100 10 (by omega), partitionRow100]
    rfl
  exact error_of_window 10 42 (71 / 1000) (3162278 / 1000000 : ℝ) (128850944 / 100000000 : ℝ) (128850957 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 10 (2581988 / 1000000 : ℝ) (2581989 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_11 :
    let main : ℝ := (1 / (4 * (11 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (11 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 11) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (11 : ℝ) / 3)) / ((11 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 11) = 56 := by
    rw [partition_count_from_row 100 11 (by omega), partitionRow100]
    rfl
  exact error_of_window 11 56 (71 / 1000) (3316625 / 1000000 : ℝ) (130455039 / 100000000 : ℝ) (130455053 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 11 (2708012 / 1000000 : ℝ) (2708013 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_12 :
    let main : ℝ := (1 / (4 * (12 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (12 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 12) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (12 : ℝ) / 3)) / ((12 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 12) = 77 := by
    rw [partition_count_from_row 100 12 (by omega), partitionRow100]
    rfl
  exact error_of_window 12 77 (71 / 1000) (3464102 / 1000000 : ℝ) (132006393 / 100000000 : ℝ) (132006407 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 12 (2828427 / 1000000 : ℝ) (2828428 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_13 :
    let main : ℝ := (1 / (4 * (13 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (13 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 13) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (13 : ℝ) / 3)) / ((13 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 13) = 101 := by
    rw [partition_count_from_row 100 13 (by omega), partitionRow100]
    rfl
  exact error_of_window 13 101 (71 / 1000) (3605552 / 1000000 : ℝ) (133511665 / 100000000 : ℝ) (133511679 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 13 (2943920 / 1000000 : ℝ) (2943921 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_14 :
    let main : ℝ := (1 / (4 * (14 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (14 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 14) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (14 : ℝ) / 3)) / ((14 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 14) = 135 := by
    rw [partition_count_from_row 100 14 (by omega), partitionRow100]
    rfl
  exact error_of_window 14 135 (71 / 1000) (3741658 / 1000000 : ℝ) (134976274 / 100000000 : ℝ) (134976288 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 14 (3055050 / 1000000 : ℝ) (3055051 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_15 :
    let main : ℝ := (1 / (4 * (15 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (15 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 15) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (15 : ℝ) / 3)) / ((15 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 15) = 176 := by
    rw [partition_count_from_row 100 15 (by omega), partitionRow100]
    rfl
  exact error_of_window 15 176 (71 / 1000) (3872984 / 1000000 : ℝ) (136404672 / 100000000 : ℝ) (136404687 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 15 (3162277 / 1000000 : ℝ) (3162278 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_16 :
    let main : ℝ := (1 / (4 * (16 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (16 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 16) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (16 : ℝ) / 3)) / ((16 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 16) = 231 := by
    rw [partition_count_from_row 100 16 (by omega), partitionRow100]
    rfl
  exact error_of_window 16 231 (71 / 1000) (4000001 / 1000000 : ℝ) (137800586 / 100000000 : ℝ) (137800600 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 16 (3265986 / 1000000 : ℝ) (3265987 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_17 :
    let main : ℝ := (1 / (4 * (17 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (17 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 17) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (17 : ℝ) / 3)) / ((17 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 17) = 297 := by
    rw [partition_count_from_row 100 17 (by omega), partitionRow100]
    rfl
  exact error_of_window 17 297 (71 / 1000) (4123106 / 1000000 : ℝ) (139167138 / 100000000 : ℝ) (139167153 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 17 (3366501 / 1000000 : ℝ) (3366502 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_18 :
    let main : ℝ := (1 / (4 * (18 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (18 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 18) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (18 : ℝ) / 3)) / ((18 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 18) = 385 := by
    rw [partition_count_from_row 100 18 (by omega), partitionRow100]
    rfl
  exact error_of_window 18 385 (71 / 1000) (4242641 / 1000000 : ℝ) (140507027 / 100000000 : ℝ) (140507042 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 18 (3464101 / 1000000 : ℝ) (3464102 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_19 :
    let main : ℝ := (1 / (4 * (19 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (19 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 19) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (19 : ℝ) / 3)) / ((19 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 19) = 490 := by
    rw [partition_count_from_row 100 19 (by omega), partitionRow100]
    rfl
  exact error_of_window 19 490 (71 / 1000) (4358899 / 1000000 : ℝ) (141822566 / 100000000 : ℝ) (141822581 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 19 (3559026 / 1000000 : ℝ) (3559027 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_20 :
    let main : ℝ := (1 / (4 * (20 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (20 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 20) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (20 : ℝ) / 3)) / ((20 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 20) = 627 := by
    rw [partition_count_from_row 100 20 (by omega), partitionRow100]
    rfl
  exact error_of_window 20 627 (71 / 1000) (4472136 / 1000000 : ℝ) (143115742 / 100000000 : ℝ) (143115757 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 20 (3651483 / 1000000 : ℝ) (3651484 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_21 :
    let main : ℝ := (1 / (4 * (21 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (21 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 21) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (21 : ℝ) / 3)) / ((21 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 21) = 792 := by
    rw [partition_count_from_row 100 21 (by omega), partitionRow100]
    rfl
  exact error_of_window 21 792 (71 / 1000) (4582576 / 1000000 : ℝ) (144388343 / 100000000 : ℝ) (144388359 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 21 (3741657 / 1000000 : ℝ) (3741658 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_22 :
    let main : ℝ := (1 / (4 * (22 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (22 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 22) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (22 : ℝ) / 3)) / ((22 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 22) = 1002 := by
    rw [partition_count_from_row 100 22 (by omega), partitionRow100]
    rfl
  exact error_of_window 22 1002 (71 / 1000) (4690416 / 1000000 : ℝ) (145641902 / 100000000 : ℝ) (145641918 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 22 (3829708 / 1000000 : ℝ) (3829709 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_23 :
    let main : ℝ := (1 / (4 * (23 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (23 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 23) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (23 : ℝ) / 3)) / ((23 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 23) = 1255 := by
    rw [partition_count_from_row 100 23 (by omega), partitionRow100]
    rfl
  exact error_of_window 23 1255 (71 / 1000) (4795832 / 1000000 : ℝ) (146877805 / 100000000 : ℝ) (146877821 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 23 (3915780 / 1000000 : ℝ) (3915781 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_24 :
    let main : ℝ := (1 / (4 * (24 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (24 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 24) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (24 : ℝ) / 3)) / ((24 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 24) = 1575 := by
    rw [partition_count_from_row 100 24 (by omega), partitionRow100]
    rfl
  exact error_of_window 24 1575 (71 / 1000) (4898980 / 1000000 : ℝ) (148097266 / 100000000 : ℝ) (148097282 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 24 (4000000 / 1000000 : ℝ) (4000001 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_25 :
    let main : ℝ := (1 / (4 * (25 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (25 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 25) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (25 : ℝ) / 3)) / ((25 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 25) = 1958 := by
    rw [partition_count_from_row 100 25 (by omega), partitionRow100]
    rfl
  exact error_of_window 25 1958 (71 / 1000) (5000001 / 1000000 : ℝ) (149301375 / 100000000 : ℝ) (149301391 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 25 (4082482 / 1000000 : ℝ) (4082483 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_26 :
    let main : ℝ := (1 / (4 * (26 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (26 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 26) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (26 : ℝ) / 3)) / ((26 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 26) = 2436 := by
    rw [partition_count_from_row 100 26 (by omega), partitionRow100]
    rfl
  exact error_of_window 26 2436 (71 / 1000) (5099020 / 1000000 : ℝ) (150491145 / 100000000 : ℝ) (150491161 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 26 (4163331 / 1000000 : ℝ) (4163332 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_27 :
    let main : ℝ := (1 / (4 * (27 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (27 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 27) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (27 : ℝ) / 3)) / ((27 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 27) = 3010 := by
    rw [partition_count_from_row 100 27 (by omega), partitionRow100]
    rfl
  exact error_of_window 27 3010 (71 / 1000) (5196153 / 1000000 : ℝ) (151667464 / 100000000 : ℝ) (151667481 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 27 (4242640 / 1000000 : ℝ) (4242641 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_28 :
    let main : ℝ := (1 / (4 * (28 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (28 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 28) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (28 : ℝ) / 3)) / ((28 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 28) = 3718 := by
    rw [partition_count_from_row 100 28 (by omega), partitionRow100]
    rfl
  exact error_of_window 28 3718 (71 / 1000) (5291503 / 1000000 : ℝ) (152831131 / 100000000 : ℝ) (152831147 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 28 (4320493 / 1000000 : ℝ) (4320494 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_29 :
    let main : ℝ := (1 / (4 * (29 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (29 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 29) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (29 : ℝ) / 3)) / ((29 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 29) = 4565 := by
    rw [partition_count_from_row 100 29 (by omega), partitionRow100]
    rfl
  exact error_of_window 29 4565 (71 / 1000) (5385165 / 1000000 : ℝ) (153982892 / 100000000 : ℝ) (153982908 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 29 (4396968 / 1000000 : ℝ) (4396969 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_30 :
    let main : ℝ := (1 / (4 * (30 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (30 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 30) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (30 : ℝ) / 3)) / ((30 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 30) = 5604 := by
    rw [partition_count_from_row 100 30 (by omega), partitionRow100]
    rfl
  exact error_of_window 30 5604 (71 / 1000) (5477226 / 1000000 : ℝ) (155123412 / 100000000 : ℝ) (155123429 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 30 (4472135 / 1000000 : ℝ) (4472136 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_31 :
    let main : ℝ := (1 / (4 * (31 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (31 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 31) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (31 : ℝ) / 3)) / ((31 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 31) = 6842 := by
    rw [partition_count_from_row 100 31 (by omega), partitionRow100]
    rfl
  exact error_of_window 31 6842 (71 / 1000) (5567765 / 1000000 : ℝ) (156253327 / 100000000 : ℝ) (156253343 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 31 (4546060 / 1000000 : ℝ) (4546061 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_32 :
    let main : ℝ := (1 / (4 * (32 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (32 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 32) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (32 : ℝ) / 3)) / ((32 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 32) = 8349 := by
    rw [partition_count_from_row 100 32 (by omega), partitionRow100]
    rfl
  exact error_of_window 32 8349 (71 / 1000) (5656855 / 1000000 : ℝ) (157373193 / 100000000 : ℝ) (157373209 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 32 (4618802 / 1000000 : ℝ) (4618803 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_33 :
    let main : ℝ := (1 / (4 * (33 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (33 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 33) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (33 : ℝ) / 3)) / ((33 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 33) = 10143 := by
    rw [partition_count_from_row 100 33 (by omega), partitionRow100]
    rfl
  exact error_of_window 33 10143 (71 / 1000) (5744563 / 1000000 : ℝ) (158483518 / 100000000 : ℝ) (158483534 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 33 (4690415 / 1000000 : ℝ) (4690416 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_34 :
    let main : ℝ := (1 / (4 * (34 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (34 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 34) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (34 : ℝ) / 3)) / ((34 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 34) = 12310 := by
    rw [partition_count_from_row 100 34 (by omega), partitionRow100]
    rfl
  exact error_of_window 34 12310 (71 / 1000) (5830952 / 1000000 : ℝ) (159584817 / 100000000 : ℝ) (159584834 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 34 (4760952 / 1000000 : ℝ) (4760953 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_35 :
    let main : ℝ := (1 / (4 * (35 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (35 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 35) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (35 : ℝ) / 3)) / ((35 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 35) = 14883 := by
    rw [partition_count_from_row 100 35 (by omega), partitionRow100]
    rfl
  exact error_of_window 35 14883 (71 / 1000) (5916080 / 1000000 : ℝ) (160677506 / 100000000 : ℝ) (160677523 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 35 (4830458 / 1000000 : ℝ) (4830459 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_36 :
    let main : ℝ := (1 / (4 * (36 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (36 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 36) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (36 : ℝ) / 3)) / ((36 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 36) = 17977 := by
    rw [partition_count_from_row 100 36 (by omega), partitionRow100]
    rfl
  exact error_of_window 36 17977 (71 / 1000) (6000001 / 1000000 : ℝ) (161762033 / 100000000 : ℝ) (161762050 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 36 (4898979 / 1000000 : ℝ) (4898980 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_37 :
    let main : ℝ := (1 / (4 * (37 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (37 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 37) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (37 : ℝ) / 3)) / ((37 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 37) = 21637 := by
    rw [partition_count_from_row 100 37 (by omega), partitionRow100]
    rfl
  exact error_of_window 37 21637 (71 / 1000) (6082763 / 1000000 : ℝ) (162838755 / 100000000 : ℝ) (162838773 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 37 (4966554 / 1000000 : ℝ) (4966555 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_38 :
    let main : ℝ := (1 / (4 * (38 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (38 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 38) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (38 : ℝ) / 3)) / ((38 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 38) = 26015 := by
    rw [partition_count_from_row 100 38 (by omega), partitionRow100]
    rfl
  exact error_of_window 38 26015 (71 / 1000) (6164415 / 1000000 : ℝ) (163908049 / 100000000 : ℝ) (163908067 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 38 (5033222 / 1000000 : ℝ) (5033223 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_39 :
    let main : ℝ := (1 / (4 * (39 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (39 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 39) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (39 : ℝ) / 3)) / ((39 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 39) = 31185 := by
    rw [partition_count_from_row 100 39 (by omega), partitionRow100]
    rfl
  exact error_of_window 39 31185 (71 / 1000) (6244998 / 1000000 : ℝ) (164970258 / 100000000 : ℝ) (164970275 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 39 (5099019 / 1000000 : ℝ) (5099020 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_40 :
    let main : ℝ := (1 / (4 * (40 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (40 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 40) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (40 : ℝ) / 3)) / ((40 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 40) = 37338 := by
    rw [partition_count_from_row 100 40 (by omega), partitionRow100]
    rfl
  exact error_of_window 40 37338 (71 / 1000) (6324556 / 1000000 : ℝ) (166025674 / 100000000 : ℝ) (166025692 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 40 (5163977 / 1000000 : ℝ) (5163978 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_41 :
    let main : ℝ := (1 / (4 * (41 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (41 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 41) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (41 : ℝ) / 3)) / ((41 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 41) = 44583 := by
    rw [partition_count_from_row 100 41 (by omega), partitionRow100]
    rfl
  exact error_of_window 41 44583 (71 / 1000) (6403125 / 1000000 : ℝ) (167074621 / 100000000 : ℝ) (167074639 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 41 (5228129 / 1000000 : ℝ) (5228130 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_42 :
    let main : ℝ := (1 / (4 * (42 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (42 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 42) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (42 : ℝ) / 3)) / ((42 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 42) = 53174 := by
    rw [partition_count_from_row 100 42 (by omega), partitionRow100]
    rfl
  exact error_of_window 42 53174 (71 / 1000) (6480741 / 1000000 : ℝ) (168117338 / 100000000 : ℝ) (168117356 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 42 (5291502 / 1000000 : ℝ) (5291503 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_43 :
    let main : ℝ := (1 / (4 * (43 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (43 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 43) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (43 : ℝ) / 3)) / ((43 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 43) = 63261 := by
    rw [partition_count_from_row 100 43 (by omega), partitionRow100]
    rfl
  exact error_of_window 43 63261 (71 / 1000) (6557439 / 1000000 : ℝ) (169154124 / 100000000 : ℝ) (169154141 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 43 (5354126 / 1000000 : ℝ) (5354127 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_44 :
    let main : ℝ := (1 / (4 * (44 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (44 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 44) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (44 : ℝ) / 3)) / ((44 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 44) = 75175 := by
    rw [partition_count_from_row 100 44 (by omega), partitionRow100]
    rfl
  exact error_of_window 44 75175 (71 / 1000) (6633250 / 1000000 : ℝ) (170185189 / 100000000 : ℝ) (170185207 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 44 (5416025 / 1000000 : ℝ) (5416026 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_45 :
    let main : ℝ := (1 / (4 * (45 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (45 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 45) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (45 : ℝ) / 3)) / ((45 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 45) = 89134 := by
    rw [partition_count_from_row 100 45 (by omega), partitionRow100]
    rfl
  exact error_of_window 45 89134 (71 / 1000) (6708204 / 1000000 : ℝ) (171210790 / 100000000 : ℝ) (171210808 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 45 (5477225 / 1000000 : ℝ) (5477226 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_46 :
    let main : ℝ := (1 / (4 * (46 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (46 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 46) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (46 : ℝ) / 3)) / ((46 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 46) = 105558 := by
    rw [partition_count_from_row 100 46 (by omega), partitionRow100]
    rfl
  exact error_of_window 46 105558 (71 / 1000) (6782330 / 1000000 : ℝ) (172231141 / 100000000 : ℝ) (172231159 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 46 (5537749 / 1000000 : ℝ) (5537750 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_47 :
    let main : ℝ := (1 / (4 * (47 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (47 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 47) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (47 : ℝ) / 3)) / ((47 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 47) = 124754 := by
    rw [partition_count_from_row 100 47 (by omega), partitionRow100]
    rfl
  exact error_of_window 47 124754 (71 / 1000) (6855655 / 1000000 : ℝ) (173246432 / 100000000 : ℝ) (173246451 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 47 (5597618 / 1000000 : ℝ) (5597619 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_48 :
    let main : ℝ := (1 / (4 * (48 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (48 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 48) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (48 : ℝ) / 3)) / ((48 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 48) = 147273 := by
    rw [partition_count_from_row 100 48 (by omega), partitionRow100]
    rfl
  exact error_of_window 48 147273 (71 / 1000) (6928204 / 1000000 : ℝ) (174256879 / 100000000 : ℝ) (174256897 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 48 (5656854 / 1000000 : ℝ) (5656855 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_49 :
    let main : ℝ := (1 / (4 * (49 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (49 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 49) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (49 : ℝ) / 3)) / ((49 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 49) = 173525 := by
    rw [partition_count_from_row 100 49 (by omega), partitionRow100]
    rfl
  exact error_of_window 49 173525 (71 / 1000) (7000001 / 1000000 : ℝ) (175262654 / 100000000 : ℝ) (175262672 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 49 (5715476 / 1000000 : ℝ) (5715477 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_50 :
    let main : ℝ := (1 / (4 * (50 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (50 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 50) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (50 : ℝ) / 3)) / ((50 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 50) = 204226 := by
    rw [partition_count_from_row 100 50 (by omega), partitionRow100]
    rfl
  exact error_of_window 50 204226 (71 / 1000) (7071068 / 1000000 : ℝ) (176263920 / 100000000 : ℝ) (176263938 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 50 (5773502 / 1000000 : ℝ) (5773503 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_51 :
    let main : ℝ := (1 / (4 * (51 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (51 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 51) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (51 : ℝ) / 3)) / ((51 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 51) = 239943 := by
    rw [partition_count_from_row 100 51 (by omega), partitionRow100]
    rfl
  exact error_of_window 51 239943 (71 / 1000) (7141429 / 1000000 : ℝ) (177260864 / 100000000 : ℝ) (177260883 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 51 (5830951 / 1000000 : ℝ) (5830952 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_52 :
    let main : ℝ := (1 / (4 * (52 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (52 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 52) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (52 : ℝ) / 3)) / ((52 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 52) = 281589 := by
    rw [partition_count_from_row 100 52 (by omega), partitionRow100]
    rfl
  exact error_of_window 52 281589 (71 / 1000) (7211103 / 1000000 : ℝ) (178253648 / 100000000 : ℝ) (178253666 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 52 (5887840 / 1000000 : ℝ) (5887841 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_53 :
    let main : ℝ := (1 / (4 * (53 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (53 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 53) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (53 : ℝ) / 3)) / ((53 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 53) = 329931 := by
    rw [partition_count_from_row 100 53 (by omega), partitionRow100]
    rfl
  exact error_of_window 53 329931 (71 / 1000) (7280110 / 1000000 : ℝ) (179242400 / 100000000 : ℝ) (179242419 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 53 (5944184 / 1000000 : ℝ) (5944185 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_54 :
    let main : ℝ := (1 / (4 * (54 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (54 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 54) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (54 : ℝ) / 3)) / ((54 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 54) = 386155 := by
    rw [partition_count_from_row 100 54 (by omega), partitionRow100]
    rfl
  exact error_of_window 54 386155 (71 / 1000) (7348470 / 1000000 : ℝ) (180227295 / 100000000 : ℝ) (180227314 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 54 (6000000 / 1000000 : ℝ) (6000001 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_55 :
    let main : ℝ := (1 / (4 * (55 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (55 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 55) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (55 : ℝ) / 3)) / ((55 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 55) = 451276 := by
    rw [partition_count_from_row 100 55 (by omega), partitionRow100]
    rfl
  exact error_of_window 55 451276 (71 / 1000) (7416199 / 1000000 : ℝ) (181208422 / 100000000 : ℝ) (181208441 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 55 (6055300 / 1000000 : ℝ) (6055301 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_56 :
    let main : ℝ := (1 / (4 * (56 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (56 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 56) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (56 : ℝ) / 3)) / ((56 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 56) = 526823 := by
    rw [partition_count_from_row 100 56 (by omega), partitionRow100]
    rfl
  exact error_of_window 56 526823 (71 / 1000) (7483315 / 1000000 : ℝ) (182185946 / 100000000 : ℝ) (182185965 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 56 (6110100 / 1000000 : ℝ) (6110101 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_57 :
    let main : ℝ := (1 / (4 * (57 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (57 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 57) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (57 : ℝ) / 3)) / ((57 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 57) = 614154 := by
    rw [partition_count_from_row 100 57 (by omega), partitionRow100]
    rfl
  exact error_of_window 57 614154 (71 / 1000) (7549835 / 1000000 : ℝ) (183160004 / 100000000 : ℝ) (183160024 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 57 (6164414 / 1000000 : ℝ) (6164415 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_58 :
    let main : ℝ := (1 / (4 * (58 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (58 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 58) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (58 : ℝ) / 3)) / ((58 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 58) = 715220 := by
    rw [partition_count_from_row 100 58 (by omega), partitionRow100]
    rfl
  exact error_of_window 58 715220 (71 / 1000) (7615774 / 1000000 : ℝ) (184130665 / 100000000 : ℝ) (184130685 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 58 (6218252 / 1000000 : ℝ) (6218253 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_59 :
    let main : ℝ := (1 / (4 * (59 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (59 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 59) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (59 : ℝ) / 3)) / ((59 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 59) = 831820 := by
    rw [partition_count_from_row 100 59 (by omega), partitionRow100]
    rfl
  exact error_of_window 59 831820 (71 / 1000) (7681146 / 1000000 : ℝ) (185098093 / 100000000 : ℝ) (185098113 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 59 (6271629 / 1000000 : ℝ) (6271630 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_60 :
    let main : ℝ := (1 / (4 * (60 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (60 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 60) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (60 : ℝ) / 3)) / ((60 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 60) = 966467 := by
    rw [partition_count_from_row 100 60 (by omega), partitionRow100]
    rfl
  exact error_of_window 60 966467 (71 / 1000) (7745967 / 1000000 : ℝ) (186062366 / 100000000 : ℝ) (186062385 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 60 (6324555 / 1000000 : ℝ) (6324556 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_61 :
    let main : ℝ := (1 / (4 * (61 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (61 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 61) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (61 : ℝ) / 3)) / ((61 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 61) = 1121505 := by
    rw [partition_count_from_row 100 61 (by omega), partitionRow100]
    rfl
  exact error_of_window 61 1121505 (71 / 1000) (7810250 / 1000000 : ℝ) (187023601 / 100000000 : ℝ) (187023621 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 61 (6377042 / 1000000 : ℝ) (6377043 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_62 :
    let main : ℝ := (1 / (4 * (62 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (62 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 62) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (62 : ℝ) / 3)) / ((62 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 62) = 1300156 := by
    rw [partition_count_from_row 100 62 (by omega), partitionRow100]
    rfl
  exact error_of_window 62 1300156 (71 / 1000) (7874008 / 1000000 : ℝ) (187981884 / 100000000 : ℝ) (187981904 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 62 (6429100 / 1000000 : ℝ) (6429101 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_63 :
    let main : ℝ := (1 / (4 * (63 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (63 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 63) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (63 : ℝ) / 3)) / ((63 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 63) = 1505499 := by
    rw [partition_count_from_row 100 63 (by omega), partitionRow100]
    rfl
  exact error_of_window 63 1505499 (71 / 1000) (7937254 / 1000000 : ℝ) (188937324 / 100000000 : ℝ) (188937345 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 63 (6480740 / 1000000 : ℝ) (6480741 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_64 :
    let main : ℝ := (1 / (4 * (64 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (64 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 64) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (64 : ℝ) / 3)) / ((64 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 64) = 1741630 := by
    rw [partition_count_from_row 100 64 (by omega), partitionRow100]
    rfl
  exact error_of_window 64 1741630 (71 / 1000) (8000001 / 1000000 : ℝ) (189890014 / 100000000 : ℝ) (189890035 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 64 (6531972 / 1000000 : ℝ) (6531973 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_65 :
    let main : ℝ := (1 / (4 * (65 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (65 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 65) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (65 : ℝ) / 3)) / ((65 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 65) = 2012558 := by
    rw [partition_count_from_row 100 65 (by omega), partitionRow100]
    rfl
  exact error_of_window 65 2012558 (71 / 1000) (8062258 / 1000000 : ℝ) (190840032 / 100000000 : ℝ) (190840053 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 65 (6582805 / 1000000 : ℝ) (6582806 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_66 :
    let main : ℝ := (1 / (4 * (66 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (66 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 66) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (66 : ℝ) / 3)) / ((66 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 66) = 2323520 := by
    rw [partition_count_from_row 100 66 (by omega), partitionRow100]
    rfl
  exact error_of_window 66 2323520 (71 / 1000) (8124039 / 1000000 : ℝ) (191787479 / 100000000 : ℝ) (191787500 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 66 (6633249 / 1000000 : ℝ) (6633250 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_67 :
    let main : ℝ := (1 / (4 * (67 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (67 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 67) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (67 : ℝ) / 3)) / ((67 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 67) = 2679689 := by
    rw [partition_count_from_row 100 67 (by omega), partitionRow100]
    rfl
  exact error_of_window 67 2679689 (71 / 1000) (8185353 / 1000000 : ℝ) (192732420 / 100000000 : ℝ) (192732441 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 67 (6683312 / 1000000 : ℝ) (6683313 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_68 :
    let main : ℝ := (1 / (4 * (68 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (68 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 68) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (68 : ℝ) / 3)) / ((68 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 68) = 3087735 := by
    rw [partition_count_from_row 100 68 (by omega), partitionRow100]
    rfl
  exact error_of_window 68 3087735 (71 / 1000) (8246212 / 1000000 : ℝ) (193674943 / 100000000 : ℝ) (193674964 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 68 (6733003 / 1000000 : ℝ) (6733004 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_69 :
    let main : ℝ := (1 / (4 * (69 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (69 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 69) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (69 : ℝ) / 3)) / ((69 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 69) = 3554345 := by
    rw [partition_count_from_row 100 69 (by omega), partitionRow100]
    rfl
  exact error_of_window 69 3554345 (71 / 1000) (8306624 / 1000000 : ℝ) (194615102 / 100000000 : ℝ) (194615123 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 69 (6782329 / 1000000 : ℝ) (6782330 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_70 :
    let main : ℝ := (1 / (4 * (70 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (70 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 70) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (70 : ℝ) / 3)) / ((70 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 70) = 4087968 := by
    rw [partition_count_from_row 100 70 (by omega), partitionRow100]
    rfl
  exact error_of_window 70 4087968 (71 / 1000) (8366601 / 1000000 : ℝ) (195553009 / 100000000 : ℝ) (195553030 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 70 (6831300 / 1000000 : ℝ) (6831301 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_71 :
    let main : ℝ := (1 / (4 * (71 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (71 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 71) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (71 : ℝ) / 3)) / ((71 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 71) = 4697205 := by
    rw [partition_count_from_row 100 71 (by omega), partitionRow100]
    rfl
  exact error_of_window 71 4697205 (71 / 1000) (8426150 / 1000000 : ℝ) (196488704 / 100000000 : ℝ) (196488725 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 71 (6879922 / 1000000 : ℝ) (6879923 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_72 :
    let main : ℝ := (1 / (4 * (72 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (72 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 72) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (72 : ℝ) / 3)) / ((72 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 72) = 5392783 := by
    rw [partition_count_from_row 100 72 (by omega), partitionRow100]
    rfl
  exact error_of_window 72 5392783 (71 / 1000) (8485282 / 1000000 : ℝ) (197422266 / 100000000 : ℝ) (197422288 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 72 (6928203 / 1000000 : ℝ) (6928204 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_73 :
    let main : ℝ := (1 / (4 * (73 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (73 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 73) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (73 : ℝ) / 3)) / ((73 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 73) = 6185689 := by
    rw [partition_count_from_row 100 73 (by omega), partitionRow100]
    rfl
  exact error_of_window 73 6185689 (71 / 1000) (8544004 / 1000000 : ℝ) (198353741 / 100000000 : ℝ) (198353762 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 73 (6976149 / 1000000 : ℝ) (6976150 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_74 :
    let main : ℝ := (1 / (4 * (74 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (74 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 74) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (74 : ℝ) / 3)) / ((74 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 74) = 7089500 := by
    rw [partition_count_from_row 100 74 (by omega), partitionRow100]
    rfl
  exact error_of_window 74 7089500 (71 / 1000) (8602326 / 1000000 : ℝ) (199283232 / 100000000 : ℝ) (199283254 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 74 (7023769 / 1000000 : ℝ) (7023770 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_75 :
    let main : ℝ := (1 / (4 * (75 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (75 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 75) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (75 : ℝ) / 3)) / ((75 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 75) = 8118264 := by
    rw [partition_count_from_row 100 75 (by omega), partitionRow100]
    rfl
  exact error_of_window 75 8118264 (71 / 1000) (8660255 / 1000000 : ℝ) (200210749 / 100000000 : ℝ) (200210771 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 75 (7071067 / 1000000 : ℝ) (7071068 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_76 :
    let main : ℝ := (1 / (4 * (76 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (76 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 76) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (76 : ℝ) / 3)) / ((76 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 76) = 9289091 := by
    rw [partition_count_from_row 100 76 (by omega), partitionRow100]
    rfl
  exact error_of_window 76 9289091 (71 / 1000) (8717798 / 1000000 : ℝ) (201136403 / 100000000 : ℝ) (201136425 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 76 (7118052 / 1000000 : ℝ) (7118053 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_77 :
    let main : ℝ := (1 / (4 * (77 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (77 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 77) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (77 : ℝ) / 3)) / ((77 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 77) = 10619863 := by
    rw [partition_count_from_row 100 77 (by omega), partitionRow100]
    rfl
  exact error_of_window 77 10619863 (71 / 1000) (8774965 / 1000000 : ℝ) (202060206 / 100000000 : ℝ) (202060229 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 77 (7164728 / 1000000 : ℝ) (7164729 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_78 :
    let main : ℝ := (1 / (4 * (78 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (78 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 78) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (78 : ℝ) / 3)) / ((78 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 78) = 12132164 := by
    rw [partition_count_from_row 100 78 (by omega), partitionRow100]
    rfl
  exact error_of_window 78 12132164 (71 / 1000) (8831761 / 1000000 : ℝ) (202982235 / 100000000 : ℝ) (202982257 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 78 (7211102 / 1000000 : ℝ) (7211103 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_79 :
    let main : ℝ := (1 / (4 * (79 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (79 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 79) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (79 : ℝ) / 3)) / ((79 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 79) = 13848650 := by
    rw [partition_count_from_row 100 79 (by omega), partitionRow100]
    rfl
  exact error_of_window 79 13848650 (71 / 1000) (8888195 / 1000000 : ℝ) (203902545 / 100000000 : ℝ) (203902567 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 79 (7257180 / 1000000 : ℝ) (7257181 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_80 :
    let main : ℝ := (1 / (4 * (80 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (80 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 80) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (80 : ℝ) / 3)) / ((80 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 80) = 15796476 := by
    rw [partition_count_from_row 100 80 (by omega), partitionRow100]
    rfl
  exact error_of_window 80 15796476 (71 / 1000) (8944272 / 1000000 : ℝ) (204821176 / 100000000 : ℝ) (204821199 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 80 (7302967 / 1000000 : ℝ) (7302968 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_81 :
    let main : ℝ := (1 / (4 * (81 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (81 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 81) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (81 : ℝ) / 3)) / ((81 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 81) = 18004327 := by
    rw [partition_count_from_row 100 81 (by omega), partitionRow100]
    rfl
  exact error_of_window 81 18004327 (71 / 1000) (9000001 / 1000000 : ℝ) (205738189 / 100000000 : ℝ) (205738212 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 81 (7348469 / 1000000 : ℝ) (7348470 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_82 :
    let main : ℝ := (1 / (4 * (82 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (82 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 82) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (82 : ℝ) / 3)) / ((82 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 82) = 20506255 := by
    rw [partition_count_from_row 100 82 (by omega), partitionRow100]
    rfl
  exact error_of_window 82 20506255 (71 / 1000) (9055386 / 1000000 : ℝ) (206653627 / 100000000 : ℝ) (206653650 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 82 (7393691 / 1000000 : ℝ) (7393692 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_83 :
    let main : ℝ := (1 / (4 * (83 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (83 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 83) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (83 : ℝ) / 3)) / ((83 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 83) = 23338469 := by
    rw [partition_count_from_row 100 83 (by omega), partitionRow100]
    rfl
  exact error_of_window 83 23338469 (71 / 1000) (9110434 / 1000000 : ℝ) (207567514 / 100000000 : ℝ) (207567537 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 83 (7438637 / 1000000 : ℝ) (7438638 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_84 :
    let main : ℝ := (1 / (4 * (84 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (84 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 84) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (84 : ℝ) / 3)) / ((84 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 84) = 26543660 := by
    rw [partition_count_from_row 100 84 (by omega), partitionRow100]
    rfl
  exact error_of_window 84 26543660 (71 / 1000) (9165152 / 1000000 : ℝ) (208479937 / 100000000 : ℝ) (208479960 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 84 (7483314 / 1000000 : ℝ) (7483315 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_85 :
    let main : ℝ := (1 / (4 * (85 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (85 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 85) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (85 : ℝ) / 3)) / ((85 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 85) = 30167357 := by
    rw [partition_count_from_row 100 85 (by omega), partitionRow100]
    rfl
  exact error_of_window 85 30167357 (71 / 1000) (9219545 / 1000000 : ℝ) (209390923 / 100000000 : ℝ) (209390946 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 85 (7527726 / 1000000 : ℝ) (7527727 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_86 :
    let main : ℝ := (1 / (4 * (86 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (86 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 86) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (86 : ℝ) / 3)) / ((86 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 86) = 34262962 := by
    rw [partition_count_from_row 100 86 (by omega), partitionRow100]
    rfl
  exact error_of_window 86 34262962 (71 / 1000) (9273619 / 1000000 : ℝ) (210300500 / 100000000 : ℝ) (210300524 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 86 (7571877 / 1000000 : ℝ) (7571878 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_87 :
    let main : ℝ := (1 / (4 * (87 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (87 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 87) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (87 : ℝ) / 3)) / ((87 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 87) = 38887673 := by
    rw [partition_count_from_row 100 87 (by omega), partitionRow100]
    rfl
  exact error_of_window 87 38887673 (71 / 1000) (9327380 / 1000000 : ℝ) (211208742 / 100000000 : ℝ) (211208765 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 87 (7615773 / 1000000 : ℝ) (7615774 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_88 :
    let main : ℝ := (1 / (4 * (88 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (88 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 88) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (88 : ℝ) / 3)) / ((88 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 88) = 44108109 := by
    rw [partition_count_from_row 100 88 (by omega), partitionRow100]
    rfl
  exact error_of_window 88 44108109 (71 / 1000) (9380832 / 1000000 : ℝ) (212115637 / 100000000 : ℝ) (212115661 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 88 (7659416 / 1000000 : ℝ) (7659417 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_89 :
    let main : ℝ := (1 / (4 * (89 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (89 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 89) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (89 : ℝ) / 3)) / ((89 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 89) = 49995925 := by
    rw [partition_count_from_row 100 89 (by omega), partitionRow100]
    rfl
  exact error_of_window 89 49995925 (71 / 1000) (9433982 / 1000000 : ℝ) (213021281 / 100000000 : ℝ) (213021305 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 89 (7702813 / 1000000 : ℝ) (7702814 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_90 :
    let main : ℝ := (1 / (4 * (90 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (90 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 90) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (90 : ℝ) / 3)) / ((90 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 90) = 56634173 := by
    rw [partition_count_from_row 100 90 (by omega), partitionRow100]
    rfl
  exact error_of_window 90 56634173 (71 / 1000) (9486833 / 1000000 : ℝ) (213925668 / 100000000 : ℝ) (213925692 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 90 (7745966 / 1000000 : ℝ) (7745967 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_91 :
    let main : ℝ := (1 / (4 * (91 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (91 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 91) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (91 : ℝ) / 3)) / ((91 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 91) = 64112359 := by
    rw [partition_count_from_row 100 91 (by omega), partitionRow100]
    rfl
  exact error_of_window 91 64112359 (71 / 1000) (9539393 / 1000000 : ℝ) (214828853 / 100000000 : ℝ) (214828878 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 91 (7788880 / 1000000 : ℝ) (7788881 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_92 :
    let main : ℝ := (1 / (4 * (92 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (92 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 92) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (92 : ℝ) / 3)) / ((92 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 92) = 72533807 := by
    rw [partition_count_from_row 100 92 (by omega), partitionRow100]
    rfl
  exact error_of_window 92 72533807 (71 / 1000) (9591664 / 1000000 : ℝ) (215730896 / 100000000 : ℝ) (215730921 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 92 (7831560 / 1000000 : ℝ) (7831561 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_93 :
    let main : ℝ := (1 / (4 * (93 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (93 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 93) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (93 : ℝ) / 3)) / ((93 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 93) = 82010177 := by
    rw [partition_count_from_row 100 93 (by omega), partitionRow100]
    rfl
  exact error_of_window 93 82010177 (71 / 1000) (9643651 / 1000000 : ℝ) (216631770 / 100000000 : ℝ) (216631796 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 93 (7874007 / 1000000 : ℝ) (7874008 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_94 :
    let main : ℝ := (1 / (4 * (94 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (94 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 94) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (94 : ℝ) / 3)) / ((94 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 94) = 92669720 := by
    rw [partition_count_from_row 100 94 (by omega), partitionRow100]
    rfl
  exact error_of_window 94 92669720 (71 / 1000) (9695360 / 1000000 : ℝ) (217531581 / 100000000 : ℝ) (217531606 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 94 (7916228 / 1000000 : ℝ) (7916229 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_95 :
    let main : ℝ := (1 / (4 * (95 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (95 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 95) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (95 : ℝ) / 3)) / ((95 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 95) = 104651419 := by
    rw [partition_count_from_row 100 95 (by omega), partitionRow100]
    rfl
  exact error_of_window 95 104651419 (71 / 1000) (9746795 / 1000000 : ℝ) (218430303 / 100000000 : ℝ) (218430329 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 95 (7958224 / 1000000 : ℝ) (7958225 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_96 :
    let main : ℝ := (1 / (4 * (96 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (96 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 96) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (96 : ℝ) / 3)) / ((96 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 96) = 118114304 := by
    rw [partition_count_from_row 100 96 (by omega), partitionRow100]
    rfl
  exact error_of_window 96 118114304 (71 / 1000) (9797959 / 1000000 : ℝ) (219328002 / 100000000 : ℝ) (219328028 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 96 (8000000 / 1000000 : ℝ) (8000001 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_97 :
    let main : ℝ := (1 / (4 * (97 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (97 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 97) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (97 : ℝ) / 3)) / ((97 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 97) = 133230930 := by
    rw [partition_count_from_row 100 97 (by omega), partitionRow100]
    rfl
  exact error_of_window 97 133230930 (71 / 1000) (9848858 / 1000000 : ℝ) (220224676 / 100000000 : ℝ) (220224702 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 97 (8041558 / 1000000 : ℝ) (8041559 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_98 :
    let main : ℝ := (1 / (4 * (98 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (98 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 98) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (98 : ℝ) / 3)) / ((98 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 98) = 150198136 := by
    rw [partition_count_from_row 100 98 (by omega), partitionRow100]
    rfl
  exact error_of_window 98 150198136 (71 / 1000) (9899495 / 1000000 : ℝ) (221120393 / 100000000 : ℝ) (221120419 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 98 (8082903 / 1000000 : ℝ) (8082904 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_99 :
    let main : ℝ := (1 / (4 * (99 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (99 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 99) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (99 : ℝ) / 3)) / ((99 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 99) = 169229875 := by
    rw [partition_count_from_row 100 99 (by omega), partitionRow100]
    rfl
  exact error_of_window 99 169229875 (71 / 1000) (9949875 / 1000000 : ℝ) (222015175 / 100000000 : ℝ) (222015201 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 99 (8124038 / 1000000 : ℝ) (8124039 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

private theorem check_100 :
    let main : ℝ := (1 / (4 * (100 : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (100 : ℝ) / 3))
    |(Fintype.card (Nat.Partition 100) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (100 : ℝ) / 3)) / ((100 : ℝ) ^ ((3 : ℝ) / 2)) := by
  have hc : Fintype.card (Nat.Partition 100) = 190569292 := by
    rw [partition_count_from_row 100 100 (by omega), partitionRow100]
    rfl
  exact error_of_window 100 190569292 (71 / 1000) (10000001 / 1000000 : ℝ) (222909026 / 100000000 : ℝ) (222909053 / 100000000 : ℝ)
    (by omega) hc (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (pm_window 100 (8164965 / 1000000 : ℝ) (8164966 / 1000000 : ℝ) _ _
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [expSeries, Finset.sum_range_succ, Nat.factorial])
      (by norm_num [expSeries, expTail, Finset.sum_range_succ, Nat.factorial]))
    (by norm_num) (by norm_num)

/-- The locked partition remainder inequality with coefficient 71/1000 through n = 100. -/
theorem hardy_ramanujan_error_through_100 (n : ℕ) (hn : 1 ≤ n) (hN : n ≤ 100) :
    let main : ℝ := (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))
    |(Fintype.card (Nat.Partition n) : ℝ) - main| ≤
      (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / ((n : ℝ) ^ ((3 : ℝ) / 2)) := by
  interval_cases n
  · exact check_1
  · exact check_2
  · exact check_3
  · exact check_4
  · exact check_5
  · exact check_6
  · exact check_7
  · exact check_8
  · exact check_9
  · exact check_10
  · exact check_11
  · exact check_12
  · exact check_13
  · exact check_14
  · exact check_15
  · exact check_16
  · exact check_17
  · exact check_18
  · exact check_19
  · exact check_20
  · exact check_21
  · exact check_22
  · exact check_23
  · exact check_24
  · exact check_25
  · exact check_26
  · exact check_27
  · exact check_28
  · exact check_29
  · exact check_30
  · exact check_31
  · exact check_32
  · exact check_33
  · exact check_34
  · exact check_35
  · exact check_36
  · exact check_37
  · exact check_38
  · exact check_39
  · exact check_40
  · exact check_41
  · exact check_42
  · exact check_43
  · exact check_44
  · exact check_45
  · exact check_46
  · exact check_47
  · exact check_48
  · exact check_49
  · exact check_50
  · exact check_51
  · exact check_52
  · exact check_53
  · exact check_54
  · exact check_55
  · exact check_56
  · exact check_57
  · exact check_58
  · exact check_59
  · exact check_60
  · exact check_61
  · exact check_62
  · exact check_63
  · exact check_64
  · exact check_65
  · exact check_66
  · exact check_67
  · exact check_68
  · exact check_69
  · exact check_70
  · exact check_71
  · exact check_72
  · exact check_73
  · exact check_74
  · exact check_75
  · exact check_76
  · exact check_77
  · exact check_78
  · exact check_79
  · exact check_80
  · exact check_81
  · exact check_82
  · exact check_83
  · exact check_84
  · exact check_85
  · exact check_86
  · exact check_87
  · exact check_88
  · exact check_89
  · exact check_90
  · exact check_91
  · exact check_92
  · exact check_93
  · exact check_94
  · exact check_95
  · exact check_96
  · exact check_97
  · exact check_98
  · exact check_99
  · exact check_100

#print axioms hardy_ramanujan_error_through_100

end ModeFivePartitions

namespace SharpBounds

def HardyRamanujanPartitionErrorBound (C : ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n →
    let main : ℝ := (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))
    |(Fintype.card (Nat.Partition n) : ℝ) - main| ≤
      C * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) / ((n : ℝ) ^ ((3 : ℝ) / 2))

theorem hardy_ramanujan_error_of_tail
    (tail : ∀ n : ℕ, 101 ≤ n →
      let main : ℝ := (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))
      |(Fintype.card (Nat.Partition n) : ℝ) - main| ≤
        (71 / 1000 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3)) /
          ((n : ℝ) ^ ((3 : ℝ) / 2))) :
    HardyRamanujanPartitionErrorBound (71 / 1000) := by
  intro n hn
  by_cases h : n ≤ 100
  · exact ModeFivePartitions.hardy_ramanujan_error_through_100 n hn h
  · exact tail n (by omega)

#print axioms hardy_ramanujan_error_of_tail

end SharpBounds

namespace ModeFivePartitions

noncomputable def partitionRate : ℝ := Real.pi * Real.sqrt (2 / 3)

/-- The positive-exponential contribution from the first Rademacher summand. -/
noncomputable def shiftedRademacherMain (x : ℝ) : ℝ :=
  let t := Real.sqrt (x - 1 / 24)
  (1 - 1 / (partitionRate * t)) * Real.exp (partitionRate * t) /
    (4 * Real.sqrt 3 * (x - 1 / 24))

theorem rate_bounds : 64 / 25 ≤ partitionRate ∧ partitionRate ≤ 257 / 100 := by
  have hsl : (816 / 1000 : ℝ) ≤ Real.sqrt (2 / 3) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hsu : Real.sqrt (2 / 3) ≤ (817 / 1000 : ℝ) :=
    (Real.sqrt_le_left (by norm_num)).mpr (by norm_num)
  have hpl : (3141 / 1000 : ℝ) ≤ Real.pi := by linarith only [Real.pi_gt_d20]
  have hpu : Real.pi ≤ (3142 / 1000 : ℝ) := by linarith only [Real.pi_lt_d20]
  unfold partitionRate
  constructor
  · exact (by norm_num : (64 / 25 : ℝ) ≤ (3141 / 1000) * (816 / 1000)).trans
      (mul_le_mul hpl hsl (by norm_num) Real.pi_pos.le)
  · exact (mul_le_mul hpu hsu (Real.sqrt_nonneg _) (by norm_num)).trans
      (by norm_num : (3142 / 1000 : ℝ) * (817 / 1000) ≤ 257 / 100)

/-- The shift and the first correction cost at most 13/200 of the locked scale for x ≥ 101. -/
theorem shiftedRademacherMain_error {x : ℝ} (hx : 101 ≤ x) :
    |shiftedRademacherMain x -
        (1 / (4 * x * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * x / 3))| ≤
      (13 / 200 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * x / 3)) / x ^ ((3 : ℝ) / 2) := by
  let s := Real.sqrt x
  let t := Real.sqrt (x - 1 / 24)
  let a := partitionRate
  let A := 1 / (4 * Real.sqrt 3)
  let E := Real.exp (a * s)
  let u := 1 / (a * t)
  let v := a * (s - t)
  let q := x / (x - 1 / 24)
  let r := q * (1 - u) * Real.exp (-v)
  have hx0 : 0 < x := by linarith
  have hd0 : 0 < x - (1 / 24 : ℝ) := by linarith
  have ha0 : 0 < a := by linarith only [rate_bounds.1]
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hs0 : 0 < s := Real.sqrt_pos_of_pos hx0
  have ht0 : 0 < t := Real.sqrt_pos_of_pos hd0
  have hE0 : 0 < E := Real.exp_pos _
  have hs2 : s ^ 2 = x := Real.sq_sqrt hx0.le
  have ht2 : t ^ 2 = x - 1 / 24 := Real.sq_sqrt hd0.le
  have hs10 : 10 ≤ s := (Real.le_sqrt (by norm_num) hx0.le).mpr (by nlinarith)
  have hts : t ≤ s := Real.sqrt_le_sqrt (by linarith)
  have htl : (999 / 1000 : ℝ) * s ≤ t :=
    (Real.le_sqrt (by positivity) hd0.le).mpr (by nlinarith [hs2])
  have hd : s - t = (1 / 24 : ℝ) / (s + t) := by
    apply (eq_div_iff (add_pos hs0 ht0).ne').mpr
    nlinarith only [hs2, ht2]
  have hu0 : 0 ≤ u := by dsimp [u]; positivity
  have hv0 : 0 ≤ v := mul_nonneg ha0.le (sub_nonneg.mpr hts)
  have hsu : s * u ≤ 49 / 125 := by
    dsimp [u]
    rw [mul_one_div]
    apply (div_le_iff₀ (mul_pos ha0 ht0)).mpr
    have h := mul_le_mul rate_bounds.1 htl (by positivity) ha0.le
    calc
      s ≤ (49 / 125 : ℝ) * ((64 / 25 : ℝ) * ((999 / 1000 : ℝ) * s)) := by
        linarith only [hs0]
      _ ≤ _ := mul_le_mul_of_nonneg_left h (by norm_num)
  have hu1 : u ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hs10 hu0
    linarith only [h, hsu]
  have hsv : s * v ≤ 27 / 500 := by
    dsimp [v]
    rw [hd, show s * (a * ((1 / 24 : ℝ) / (s + t))) = a * s / (24 * (s + t)) by rw [div_mul_eq_div_div]; ring]
    apply (div_le_iff₀ (by positivity : 0 < (24 : ℝ) * (s + t))).mpr
    calc
      a * s ≤ (257 / 100 : ℝ) * s := mul_le_mul_of_nonneg_right rate_bounds.2 hs0.le
      _ ≤ _ := by linarith only [htl, hs0]
  have hq1 : 1 ≤ q := (le_div_iff₀ hd0).mpr (by linarith)
  have hsq : s * (q - 1) ≤ 1 / 100 := by
    have hq : q - 1 = 1 / (24 * t ^ 2) := by
      calc
        q - 1 = (x - (x - 1 / 24)) / (x - 1 / 24) := by
          dsimp [q]
          rw [sub_div, div_self hd0.ne']
        _ = _ := by rw [ht2, div_mul_eq_div_div]; ring
    rw [hq, mul_one_div]
    apply (div_le_iff₀ (by positivity : 0 < (24 : ℝ) * t ^ 2)).mpr
    have ht9 : 9 ≤ t := by linarith only [htl, hs10]
    calc
      s ≤ (1000 / 999 : ℝ) * t := by linarith only [htl]
      _ ≤ _ := by nlinarith only [mul_nonneg ht0.le (sub_nonneg.mpr ht9), ht0]
  have hev0 : 0 < Real.exp (-v) := Real.exp_pos _
  have hev1 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv0)
  have hevl : 1 - v ≤ Real.exp (-v) := by linarith only [Real.add_one_le_exp (-v)]
  have hw0 : 0 ≤ (1 - u) * Real.exp (-v) := mul_nonneg (sub_nonneg.mpr hu1) hev0.le
  have hw1 : (1 - u) * Real.exp (-v) ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left hev1 (sub_nonneg.mpr hu1)
    linarith only [h, hu0]
  have hrl : 1 - u - v ≤ r := by
    calc
      _ ≤ (1 - u) * (1 - v) := by nlinarith only [mul_nonneg hu0 hv0]
      _ ≤ (1 - u) * Real.exp (-v) := mul_le_mul_of_nonneg_left hevl (sub_nonneg.mpr hu1)
      _ ≤ r := by
        simpa [r, mul_assoc] using mul_le_mul_of_nonneg_right hq1 hw0
  have hru : r ≤ q := by
    simpa [r, mul_assoc] using mul_le_mul_of_nonneg_left hw1 (zero_le_one.trans hq1)
  have habs : |r - 1| * s ≤ 223 / 500 := by
    rw [← abs_of_pos hs0, ← abs_mul, abs_le]
    constructor
    · have h := mul_le_mul_of_nonneg_right hrl hs0.le
      nlinarith only [h, hsu, hsv]
    · have h := mul_le_mul_of_nonneg_right hru hs0.le
      nlinarith only [h, hsq]
  have hA : A ≤ (29 / 200 : ℝ) := by
    have h3 : (173 / 100 : ℝ) ≤ Real.sqrt 3 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    dsimp [A]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h3]
  have hscaled : A * |r - 1| * s ≤ (13 / 200 : ℝ) := by
    rw [mul_assoc]
    exact (mul_le_mul hA habs (mul_nonneg (abs_nonneg _) hs0.le) (by norm_num)).trans
      (by norm_num)
  have harg : Real.pi * Real.sqrt (2 * x / 3) = a * s := by
    rw [show 2 * x / 3 = 2 / 3 * x by ring, Real.sqrt_mul (by norm_num)]
    simp only [a, s, partitionRate, mul_assoc]
  have hexp : Real.exp (a * t) = E * Real.exp (-v) := by
    rw [show E = Real.exp (a * s) by rfl, ← Real.exp_add]
    congr 1
    dsimp [v]
    ring
  have heq : shiftedRademacherMain x - 1 / (4 * x * Real.sqrt 3) * E =
      E / x * (A * (r - 1)) := by
    have h3 : 0 < Real.sqrt 3 := by positivity
    unfold shiftedRademacherMain
    change (1 - u) * Real.exp (a * t) / (4 * Real.sqrt 3 * (x - 1 / 24)) -
      1 / (4 * x * Real.sqrt 3) * E = _
    rw [hexp]
    dsimp [A, r, q]
    field_simp [hx0.ne', hd0.ne', h3.ne']
  have hpow : x ^ ((3 : ℝ) / 2) = x * s := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [harg, hpow]
  change |shiftedRademacherMain x - 1 / (4 * x * Real.sqrt 3) * E| ≤ _
  rw [heq, abs_mul, abs_mul, abs_of_pos (div_pos hE0 hx0), abs_of_pos hA0]
  apply (le_div_iff₀ (mul_pos hx0 hs0)).mpr
  calc
    _ = E * (A * |r - 1| * s) := by field_simp [hx0.ne']
    _ ≤ E * (13 / 200 : ℝ) := mul_le_mul_of_nonneg_left hscaled hE0.le
    _ = _ := mul_comm _ _

#print axioms shiftedRademacherMain_error

end ModeFivePartitions

namespace ModeFivePartitions

open Set MeasureTheory Finset

noncomputable def rademacherKernel (y : ℝ) : ℝ :=
  (1 - 1 / y) * Real.exp y + (1 + 1 / y) * Real.exp (-y)

private theorem sinh_le_mul_exp (x : ℝ) : Real.sinh x ≤ x * Real.exp x := by
  have h := Real.add_one_le_exp (-2 * x)
  have h' : (1 - Real.exp (-2 * x)) / 2 ≤ x := by linarith only [h]
  have he : Real.exp x * Real.exp (-2 * x) = Real.exp (-x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hh := mul_le_mul_of_nonneg_right h' (Real.exp_pos x).le
  rw [Real.sinh_eq]
  nlinarith only [he, hh]

/-- A direct bound for the Rademacher kernel, retaining its second-order cancellation. -/
theorem rademacherKernel_bounds {y : ℝ} (hy : 0 < y) :
    0 ≤ rademacherKernel y ∧ rademacherKernel y ≤ (2 / 3 : ℝ) * y ^ 2 * Real.exp y := by
  let f : ℝ → ℝ := fun x => x * Real.cosh x - Real.sinh x
  have hf (x : ℝ) : HasDerivAt f (x * Real.sinh x) x := by
    convert ((hasDerivAt_id x).mul (Real.hasDerivAt_cosh x)).sub (Real.hasDerivAt_sinh x) using 1
    · funext z
      rfl
    · simp only [id_eq, one_mul]
      ring
  have hfzero : f 0 = 0 := by simp [f]
  have hfpos : 0 ≤ f y := by
    have hm : MonotoneOn f (Icc 0 y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x _ => (hf x).continuousAt.continuousWithinAt
      · exact fun x _ => (hf x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hf x).deriv]
        have h0 : 0 ≤ x := (interior_subset hx).1
        exact mul_nonneg h0 (Real.sinh_nonneg_iff.mpr h0)
    simpa only [hfzero] using hm ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy.le
  let g := fun x : ℝ => x ^ 3 * (Real.exp y / 3) - f x
  have hg (x : ℝ) : HasDerivAt g (x ^ 2 * Real.exp y - x * Real.sinh x) x := by
    convert ((hasDerivAt_id x).pow 3 |>.mul_const (Real.exp y / 3)).sub (hf x) using 1
    · funext z
      change z ^ 3 * (Real.exp y / 3) - f z = z ^ 3 * (Real.exp y / 3) - f z
      rfl
    · norm_num [id]
      ring
  have hgzero : g 0 = 0 := by simp [g, hfzero]
  have hgpos : 0 ≤ g y := by
    have hm : MonotoneOn g (Icc 0 y) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · exact fun x _ => (hg x).continuousAt.continuousWithinAt
      · exact fun x _ => (hg x).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [(hg x).deriv]
        have hm := interior_subset hx
        have h1 := sinh_le_mul_exp x
        have h2 := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hm.2) hm.1
        have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hm.1
        nlinarith only [h3]
    simpa only [hgzero] using hm ⟨le_rfl, hy.le⟩ ⟨hy.le, le_rfl⟩ hy.le
  have heq : rademacherKernel y = 2 / y * f y := by
    dsimp [rademacherKernel, f]
    rw [Real.cosh_eq, Real.sinh_eq]
    field_simp [hy.ne']
    ring
  rw [heq]
  refine ⟨mul_nonneg (by positivity) hfpos, ?_⟩
  have h := mul_le_mul_of_nonneg_left (sub_nonneg.mp hgpos) (by positivity : 0 ≤ 2 / y)
  calc
    _ ≤ (2 / y) * (y ^ 3 * (Real.exp y / 3)) := h
    _ = _ := by field_simp [hy.ne']

/-- Integral-test budget for the absolute Rademacher coefficients with index at least two. -/
theorem rademacher_power_budget :
    (∑' k : ℕ, ((k : ℝ) + 2) ^ (-(3 / 2 : ℝ))) ≤ 2 := by
  let f := fun x : ℝ => x ^ (-(3 / 2 : ℝ))
  have hm : AntitoneOn f (Ici 1) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le hx) hxy (by norm_num)
  have hi : IntegrableOn f (Ioi 1) := integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  have hn : ∀ x ∈ Ici (1 : ℝ), 0 ≤ f x := fun x hx =>
    Real.rpow_nonneg (zero_le_one.trans hx) _
  have h := hm.tsum_comp_add_le_integral 1 hi (fun x hx => hn x (Set.mem_Ici.mpr (le_of_lt (show (1 : ℝ) < x from hx))))
  change (∑' (n : ℕ), f ↑(n + 1 + 1)) ≤ ∫ x in Ioi (1 : ℝ), f x at h
  have heq : ∫ x in Ioi (1 : ℝ), f x = 2 := by
    rw [integral_Ioi_rpow_of_lt (a := -(3/2 : ℝ)) (by norm_num) one_pos]
    norm_num
  rw [heq] at h
  have hidx (k : ℕ) : f ↑(k + 1 + 1) = ((k : ℝ) + 2) ^ (-(3/2 : ℝ)) := by
    dsimp [f]
    push_cast
    congr 1
    ring
  simpa only [hidx] using h

/-- The exponential saving of half the leading exponent dominates the power n^(3/2). -/
theorem partition_half_exponent_budget {s : ℝ} (hs : 10 ≤ s) :
    (250 : ℝ) * s ^ 3 ≤ Real.exp ((32 / 25 : ℝ) * s) := by
  have hbase : (250000 : ℝ) ≤ Real.exp (64 / 5) :=
    (show (250000 : ℝ) ≤ ∑ i ∈ range 22, (64 / 5 : ℝ) ^ i / Nat.factorial i by
      norm_num [Finset.sum_range_succ, Nat.factorial]).trans
      (Real.sum_le_exp_of_nonneg (by norm_num) _)
  have hs0 : 0 ≤ s / 10 := by linarith
  have hl : s / 10 ≤ 1 + ((32 / 25 : ℝ) * (s - 10)) / 3 := by linarith
  have hpow := (pow_le_pow_left₀ hs0 hl 3).trans
    (Real.one_add_div_pow_le_exp (m := 3) (x := (32 / 25 : ℝ) * (s - 10)) (by linarith))
  calc
    _ = (250000 : ℝ) * (s / 10) ^ 3 := by ring
    _ ≤ Real.exp (64 / 5) * Real.exp ((32 / 25 : ℝ) * (s - 10)) :=
      mul_le_mul hbase hpow (by positivity) (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

#print axioms rademacherKernel_bounds
#print axioms rademacher_power_budget
#print axioms partition_half_exponent_budget

end ModeFivePartitions

namespace ModeFivePartitions

/-- An index-0-based version of the usual Rademacher summand with real coefficients. -/
noncomputable def rademacherTerm (x : ℝ) (coeff : ℕ → ℝ) (k : ℕ) : ℝ :=
  let t := Real.sqrt (x - 1 / 24)
  let m : ℝ := (k : ℝ) + 1
  (1 / (4 * Real.sqrt 3 * (x - 1 / 24))) *
    (coeff (k + 1) / Real.sqrt m) * rademacherKernel (partitionRate * t / m)

private theorem series_rate_coarse :
    (64 / 25 : ℝ) ≤ partitionRate ∧ partitionRate ≤ 257 / 100 := by
  exact rate_bounds

theorem shiftedRademacherRemainder_of_sum {x P : ℝ} (hx : 101 ≤ x)
    (coeff : ℕ → ℝ) (h1 : coeff 1 = 1) (hc : ∀ k : ℕ, |coeff (k + 1)| ≤ (k : ℝ) + 1)
    (hsum : HasSum (rademacherTerm x coeff) P) :
    |P - shiftedRademacherMain x| ≤
      (3 / 500 : ℝ) * Real.exp (Real.pi * Real.sqrt (2 * x / 3)) /
        x ^ ((3 : ℝ) / 2) := by
  let s := Real.sqrt x
  let d := x - 1 / 24
  let t := Real.sqrt d
  let a := partitionRate
  let μ := a * t
  let A := 1 / (4 * Real.sqrt 3)
  let F := 1 / (4 * Real.sqrt 3 * d)
  let Q := Real.exp (a * s / 2)
  let B := (13 / 20 : ℝ) * Q
  let g := fun k : ℕ => ((k : ℝ) + 2) ^ (-(3/2 : ℝ))
  have hx0 : 0 < x := by linarith
  have hd100 : 100 ≤ d := by dsimp [d]; linarith
  have hd0 : 0 < d := by linarith only [hd100]
  have hs0 : 0 < s := Real.sqrt_pos_of_pos hx0
  have hs10 : 10 ≤ s := (Real.le_sqrt (by norm_num) hx0.le).mpr (by nlinarith)
  have ht0 : 0 < t := Real.sqrt_pos_of_pos hd0
  have ht10 : 10 ≤ t := (Real.le_sqrt (by norm_num) hd0.le).mpr (by nlinarith)
  have hts : t ≤ s := Real.sqrt_le_sqrt (by dsimp [d]; linarith)
  have ht2 : t ^ 2 = d := Real.sq_sqrt hd0.le
  obtain ⟨hal, hau⟩ := series_rate_coarse
  have ha0 : 0 < a := by dsimp [a]; linarith only [hal]
  have hμ0 : 0 < μ := mul_pos ha0 ht0
  have hμ1 : 1 ≤ μ := by
    have h := mul_le_mul hal ht10 (by norm_num) ha0.le
    exact (by norm_num : (1 : ℝ) ≤ (64 / 25 : ℝ) * 10).trans h
  have hμs : μ ≤ a * s := mul_le_mul_of_nonneg_left hts ha0.le
  have hQ0 : 0 < Q := Real.exp_pos _
  have hA0 : 0 < A := by dsimp [A]; positivity
  have hFA : F = A / d := by
    dsimp [F, A]
    rw [div_mul_eq_div_div]
  have hF0 : 0 < F := by rw [hFA]; exact div_pos hA0 hd0
  have hA : A ≤ (29 / 200 : ℝ) := by
    have h3 : (173 / 100 : ℝ) ≤ Real.sqrt 3 :=
      (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
    dsimp [A]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith only [h3]
  have hF : F ≤ 1 / 500 := by
    rw [hFA]
    apply (div_le_iff₀ hd0).mpr
    linarith only [hA, hd100]
  have hcoef : F * (2 / 3) * μ ^ 2 ≤ 13 / 20 := by
    have heq : F * (2 / 3) * μ ^ 2 = A * (2 / 3) * a ^ 2 := by
      rw [hFA]
      dsimp only [μ]
      rw [mul_pow, ← mul_assoc, show A / d * (2 / 3) * a ^ 2 * t ^ 2 =
        A * (2 / 3) * a ^ 2 * (t ^ 2 / d) by ring, ht2, div_self hd0.ne', mul_one]
    rw [heq]
    have h := pow_le_pow_left₀ ha0.le (show a ≤ 257 / 100 from hau) 2
    exact (mul_le_mul (mul_le_mul_of_nonneg_right hA (by norm_num)) h (sq_nonneg _)
      (by norm_num)).trans (by norm_num)
  have hterm (k : ℕ) : |rademacherTerm x coeff (k + 1)| ≤ B * g k := by
    let m : ℝ := (k : ℝ) + 2
    have hm : 2 ≤ m := by
      dsimp [m]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hm0 : 0 < m := by linarith only [hm]
    have hms : 0 < Real.sqrt m := Real.sqrt_pos_of_pos hm0
    have hY := div_pos hμ0 hm0
    obtain ⟨hK0, hK⟩ := rademacherKernel_bounds hY
    have hcmp : μ / m ≤ a * s / 2 :=
      ((div_le_div_of_nonneg_left hμ0.le (by norm_num) hm).trans
        (div_le_div_of_nonneg_right hμs (by norm_num)))
    have hncast : ((↑(k + 1) : ℝ) + 1) = m := by push_cast; dsimp [m]; ring
    have hc' : |coeff ((k + 1) + 1)| ≤ m := by simpa only [hncast] using hc (k + 1)
    have hrp : g k = 1 / (m * Real.sqrt m) := by
      change m ^ (-(3 / 2 : ℝ)) = _
      rw [Real.rpow_neg hm0.le, show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num,
        Real.rpow_add hm0, Real.rpow_one, ← Real.sqrt_eq_rpow, one_div]
    change |F * (coeff ((k + 1) + 1) / Real.sqrt ((↑(k + 1) : ℝ) + 1)) *
        rademacherKernel (μ / ((↑(k + 1) : ℝ) + 1))| ≤ _
    rw [hncast, abs_mul, abs_mul, abs_of_pos hF0, abs_div, abs_of_pos hms, abs_of_nonneg hK0, hrp]
    calc
      _ ≤ F * (m / Real.sqrt m) * ((2 / 3 : ℝ) * (μ / m) ^ 2 * Q) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc' hms.le) hF0.le
        · exact hK.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hcmp) (by positivity))
        · exact hK0
        · positivity
      _ = (F * (2 / 3) * μ ^ 2 * Q) * (1 / (m * Real.sqrt m)) := by
        field_simp [hm0.ne', hms.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoef hQ0.le) (by positivity)
  have hg : Summable g := by
    have hh := (Real.summable_nat_rpow (p := -(3 / 2 : ℝ))).mpr (by norm_num)
    have hs := (summable_nat_add_iff 2).mpr hh
    simpa only [g, Nat.cast_add, Nat.cast_ofNat] using hs
  have hBg : Summable (fun k => B * g k) := hg.mul_left _
  have htnorm : Summable (fun k : ℕ => ‖rademacherTerm x coeff (k + 1)‖) := by
    apply hBg.of_nonneg_of_le (fun _ => norm_nonneg _)
    simpa only [Real.norm_eq_abs] using hterm
  have htail : |∑' k : ℕ, rademacherTerm x coeff (k + 1)| ≤ 2 * B := by
    calc
      _ ≤ ∑' k : ℕ, |rademacherTerm x coeff (k + 1)| := by
        simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm htnorm
      _ ≤ ∑' k : ℕ, B * g k :=
        (by simpa only [Real.norm_eq_abs] using htnorm : Summable
          (fun k : ℕ => |rademacherTerm x coeff (k + 1)|)).tsum_le_tsum hterm hBg
      _ = B * (∑' k : ℕ, g k) := tsum_mul_left
      _ ≤ 2 * B := by rw [mul_comm (2 : ℝ)]; exact
        mul_le_mul_of_nonneg_left rademacher_power_budget (by dsimp [B]; positivity)
  have hfirst : rademacherTerm x coeff 0 - shiftedRademacherMain x =
      F * (1 + 1 / μ) * Real.exp (-μ) := by
    unfold rademacherTerm shiftedRademacherMain rademacherKernel
    simp only [Nat.cast_zero, zero_add, Real.sqrt_one, div_one, h1, mul_one]
    change F * ((1 - 1 / μ) * Real.exp μ + (1 + 1 / μ) * Real.exp (-μ)) -
      ((1 - 1 / μ) * Real.exp μ) / (4 * Real.sqrt 3 * d) = _
    dsimp only [F]
    ring
  have hfirst0 : 0 ≤ F * (1 + 1 / μ) * Real.exp (-μ) := by positivity
  have hfirstB : |rademacherTerm x coeff 0 - shiftedRademacherMain x| ≤ (1 / 100 : ℝ) * Q := by
    have hμinv : 1 / μ ≤ 1 := by
      exact (div_le_iff₀ hμ0).mpr (by simpa using hμ1)
    have hFM : F * (1 + 1 / μ) ≤ (1 / 100 : ℝ) :=
      (mul_le_mul hF (show 1 + 1 / μ ≤ 2 by linarith) (by positivity) (by norm_num)).trans
        (by norm_num)
    have hE : Real.exp (-μ) ≤ Q := Real.exp_le_exp.mpr (by
      have h := mul_nonneg ha0.le hs0.le
      linarith only [h, hμ0])
    rw [hfirst, abs_of_nonneg hfirst0]
    exact mul_le_mul hFM hE (Real.exp_pos _).le (by norm_num)
  have hsplit : P = rademacherTerm x coeff 0 + ∑' k : ℕ, rademacherTerm x coeff (k + 1) :=
    hsum.tsum_eq.symm.trans hsum.summable.tsum_eq_zero_add
  have hbetween : |P - shiftedRademacherMain x| ≤ (3 / 2 : ℝ) * Q := by
    rw [hsplit, show rademacherTerm x coeff 0 + (∑' k : ℕ, rademacherTerm x coeff (k + 1)) -
      shiftedRademacherMain x = (rademacherTerm x coeff 0 - shiftedRademacherMain x) +
        (∑' k : ℕ, rademacherTerm x coeff (k + 1)) by ring]
    have habs := (abs_add_le _ _).trans (add_le_add hfirstB htail)
    dsimp [B] at habs
    linarith only [habs, hQ0]
  have hpow : x ^ ((3 : ℝ) / 2) = s ^ 3 := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add hx0, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
    calc
      x * s = s ^ 2 * s := congrArg (fun y : ℝ => y * s) (Real.sq_sqrt hx0.le).symm
      _ = s ^ 3 := by ring
  have harg : Real.pi * Real.sqrt (2 * x / 3) = a * s := by
    rw [show 2 * x / 3 = 2 / 3 * x by ring, Real.sqrt_mul (by norm_num)]
    simp only [a, s, partitionRate, mul_assoc]
  have hEs : (250 : ℝ) * s ^ 3 ≤ Q :=
    (partition_half_exponent_budget hs10).trans (Real.exp_le_exp.mpr (by
      have h := mul_le_mul_of_nonneg_right hal hs0.le
      dsimp [a]
      linarith only [h]))
  rw [harg, hpow]
  apply hbetween.trans
  apply (le_div_iff₀ (pow_pos hs0 _)).mpr
  have hQsq : Q ^ 2 = Real.exp (a * s) := by
    dsimp [Q]
    rw [pow_two, ← Real.exp_add]
    congr 1
    ring
  rw [← hQsq]
  have hb := mul_le_mul_of_nonneg_left hEs hQ0.le
  nlinarith only [hb]

end ModeFivePartitions

namespace SharpBounds

open ModeFivePartitions

/-- The exact Rademacher series with the elementary coefficient bound implies the stated remainder. -/
theorem hardy_ramanujan_error_of_rademacher_series
    (formula : ∀ n : ℕ, 101 ≤ n → ∃ coeff : ℕ → ℝ,
      coeff 1 = 1 ∧ (∀ k : ℕ, |coeff (k + 1)| ≤ (k : ℝ) + 1) ∧
      HasSum (rademacherTerm n coeff) (Fintype.card (Nat.Partition n) : ℝ)) :
    HardyRamanujanPartitionErrorBound (71 / 1000) := by
  apply hardy_ramanujan_error_of_tail
  intro n hn
  obtain ⟨c, h1, hc, hsum⟩ := formula n hn
  have hx : (101 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := shiftedRademacherRemainder_of_sum hx c h1 hc hsum
  have h2 := shiftedRademacherMain_error hx
  dsimp only
  let m := (1 / (4 * (n : ℝ) * Real.sqrt 3)) * Real.exp (Real.pi * Real.sqrt (2 * (n : ℝ) / 3))
  let p : ℝ := Fintype.card (Nat.Partition n)
  let r := shiftedRademacherMain n
  change |p - m| ≤ _
  have h := (abs_add_le (p - r) (r - m)).trans (add_le_add h1 h2)
  rw [show p - r + (r - m) = p - m by ring] at h
  exact h.trans_eq (by ring)

#print axioms hardy_ramanujan_error_of_rademacher_series

end SharpBounds

namespace ModeFivePartitions

open Finset

private noncomputable def sawResidue (r k : ℕ) : ℝ :=
  if r % k = 0 then 0 else (r % k : ℕ) / (k : ℝ) - 1 / 2

/-- The classical Dedekind sum with denominator `k`. -/
noncomputable def rademacherDedekindSum (h k : ℕ) : ℝ :=
  ∑ r ∈ range k, sawResidue r k * sawResidue (h * r) k

/-- The real part of the Rademacher coefficient A_k(n). -/
noncomputable def rademacherCoeff (n k : ℕ) : ℝ :=
  ∑ h ∈ (range k).filter (fun h => Nat.Coprime h k),
    Real.cos (Real.pi * rademacherDedekindSum h k - 2 * Real.pi * n * h / k)

theorem rademacherCoeff_one (n : ℕ) : rademacherCoeff n 1 = 1 := by
  simp [rademacherCoeff, rademacherDedekindSum, sawResidue]

theorem abs_rademacherCoeff_le (n k : ℕ) : |rademacherCoeff n k| ≤ (k : ℝ) := by
  let S := (range k).filter (fun h => Nat.Coprime h k)
  let f := fun h : ℕ =>
    Real.cos (Real.pi * rademacherDedekindSum h k - 2 * Real.pi * n * h / k)
  have hcard : S.card ≤ k := (Finset.card_filter_le _ _).trans_eq (Finset.card_range k)
  calc
    _ = |∑ i ∈ S, f i| := rfl
    _ ≤ ∑ i ∈ S, |f i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ S, (1 : ℝ) := Finset.sum_le_sum fun i _ => Real.abs_cos_le_one _
    _ ≤ _ := by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one] using
      (show (S.card : ℝ) ≤ (k : ℝ) by exact_mod_cast hcard)

end ModeFivePartitions

namespace SharpBounds

open ModeFivePartitions

/-- The only remaining analytic input is the exact Rademacher series for n ≥ 101. -/
theorem hardy_ramanujan_error_of_exact_series
    (formula : ∀ n : ℕ, 101 ≤ n →
      HasSum (rademacherTerm n (rademacherCoeff n)) (Fintype.card (Nat.Partition n) : ℝ)) :
    HardyRamanujanPartitionErrorBound (71 / 1000) :=
  hardy_ramanujan_error_of_rademacher_series fun n hn =>
    ⟨rademacherCoeff n, rademacherCoeff_one n,
      fun k => by simpa only [Nat.cast_add, Nat.cast_one] using abs_rademacherCoeff_le n (k + 1),
      formula n hn⟩

#print axioms ModeFivePartitions.rademacherCoeff_one
#print axioms ModeFivePartitions.abs_rademacherCoeff_le
#print axioms hardy_ramanujan_error_of_exact_series

end SharpBounds

end

section

/-
Verification of the analytic integral and Farey ingredients of Rademacher's partition series.
For the Ford-circle construction in a formal proof, see Manuel Eberl and Lawrence C. Paulson,
"Rademacher's Series for the Partition Function", Archive of Formal Proofs (2026).
This Lean development evaluates the vertical integral by Fourier inversion of the Gamma density.
-/


open MeasureTheory Set Filter
open scoped Topology

namespace ModeFivePartitions

private noncomputable def gammaIntegrand (a : ℝ) (z : ℂ) (t : ℝ) : ℂ :=
  (t ^ (a - 1) : ℝ) * Complex.exp (-z * t)

private theorem gammaIntegrand_norm (a t : ℝ) (z : ℂ) (ht : 0 < t) :
    ‖gammaIntegrand a z t‖ = t ^ (a - 1) * Real.exp (-z.re * t) := by
  simp [gammaIntegrand, Complex.norm_exp, Complex.mul_re,
    Complex.norm_real, abs_of_nonneg (Real.rpow_nonneg ht.le _)]

private theorem gammaIntegrand_integrable (a : ℝ) (z : ℂ) (ha : 0 < a) (hz : 0 < z.re) :
    IntegrableOn (gammaIntegrand a z) (Ioi (0 : ℝ)) := by
  have h := integrableOn_rpow_mul_exp_neg_mul_rpow
    (p := 1) (s := a - 1) (b := z.re) (by linarith) one_pos hz
  have h' : IntegrableOn (fun t : ℝ => t ^ (a - 1) * Real.exp (-z.re * t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using h
  apply h'.mono'
  · unfold gammaIntegrand
    fun_prop
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (gammaIntegrand_norm a t z ht).le

private theorem gammaHolomorphic {a : ℝ} (ha : 0 < a) :
    DifferentiableOn ℂ (fun z => ∫ t in Ioi (0 : ℝ), gammaIntegrand a z t)
      {z | 0 < z.re} := by
  intro z hz
  obtain ⟨δ, hδ, hδz⟩ := exists_between (show 0 < z.re from hz)
  let U := {w : ℂ | δ < w.re}
  let F' := fun (w : ℂ) (t : ℝ) => gammaIntegrand a w t * (-(t : ℂ))
  let bound := fun t : ℝ => t ^ a * Real.exp (-δ * t)
  have hu : U ∈ 𝓝 z :=
    (Complex.continuous_re.isOpen_preimage _ isOpen_Ioi).mem_nhds hδz
  have hbound : IntegrableOn bound (Ioi (0 : ℝ)) := by
    simpa only [bound, Real.rpow_one] using
      integrableOn_rpow_mul_exp_neg_mul_rpow
        (p := 1) (s := a) (b := δ) (by linarith) one_pos hδ
  have hmeas (w : ℂ) :
      AEStronglyMeasurable (gammaIntegrand a w) (volume.restrict (Ioi (0 : ℝ))) := by
    unfold gammaIntegrand
    fun_prop
  have h'meas : AEStronglyMeasurable (F' z) (volume.restrict (Ioi (0 : ℝ))) := by
    unfold F' gammaIntegrand
    fun_prop
  have hdom : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))), ∀ w ∈ U, ‖F' w t‖ ≤ bound t := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
    have ht' : 0 < t := ht
    change δ < w.re at hw
    dsimp only [F', bound]
    rw [norm_mul, gammaIntegrand_norm a t w ht', norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht']
    calc
      _ = (t ^ (a - 1) * t) * Real.exp (-w.re * t) := by ring
      _ = t ^ a * Real.exp (-w.re * t) := by
        rw [show t ^ (a - 1) * t = t ^ a from
          (by rw [Real.rpow_add ht', Real.rpow_one] :
            t ^ ((a - 1) + 1) = t ^ (a - 1) * t).symm.trans
            (congrArg (fun r : ℝ => t ^ r) (sub_add_cancel a 1))]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) ht'.le))
        (Real.rpow_nonneg ht'.le _)
  have hderiv (w : ℂ) (t : ℝ) : HasDerivAt (gammaIntegrand a · t) (F' w t) w := by
    have hx := (((hasDerivAt_id w).neg.mul_const (t : ℂ)).cexp).const_mul
      ((t ^ (a - 1) : ℝ) : ℂ)
    convert hx using 1
    · rfl
    · simp [F', gammaIntegrand, mul_assoc, Pi.neg_apply]
  exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le hu
    (Eventually.of_forall hmeas) (gammaIntegrand_integrable a z ha hz) h'meas hdom hbound
    (Eventually.of_forall fun t w _ => hderiv w t)).2.differentiableAt).differentiableWithinAt

/-- Laplace transform of the Gamma density for complex parameters in the open right half-plane. -/
theorem gamma_integral_complex_scale {a : ℝ} {z : ℂ} (ha : 0 < a) (hz : 0 < z.re) :
    (∫ t in Ioi (0 : ℝ), (t ^ (a - 1) : ℝ) * Complex.exp (-z * t)) =
      (1 / z) ^ (a : ℂ) * Complex.Gamma a := by
  let U := {z : ℂ | 0 < z.re}
  let f := fun z : ℂ => ∫ t in Ioi (0 : ℝ), gammaIntegrand a z t
  let g := fun z : ℂ => (1 / z) ^ (a : ℂ) * Complex.Gamma a
  have hU : IsOpen U := Complex.continuous_re.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi
  have hf : AnalyticOnNhd ℂ f U := (gammaHolomorphic ha).analyticOnNhd hU
  have hg : AnalyticOnNhd ℂ g U := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro w hw
    have hw' : 0 < w.re := hw
    have hw0 : w ≠ 0 := by
      intro he
      rw [he, Complex.zero_re] at hw'
      exact (lt_irrefl 0) hw'
    have hi : 0 < (1 / w).re := by
      rw [one_div, Complex.inv_re]
      exact div_pos hw' (Complex.normSq_pos.mpr hw0)
    have hd := ((differentiableAt_const (c := (1 : ℂ))).div differentiableAt_id hw0).cpow
      (differentiableAt_const (c := (a : ℂ))) (Or.inl hi)
    exact (hd.mul_const _).differentiableWithinAt
  have hre : ∀ x : ℝ, 0 < x → f (x : ℂ) = g (x : ℂ) := by
    intro x hx
    refine Eq.trans ?_ (Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (a : ℂ)) (by simpa) hx)
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have ht' : 0 ≤ t := (show 0 < t from ht).le
    rw [gammaIntegrand, Complex.ofReal_cpow ht', Complex.ofReal_sub, Complex.ofReal_one, neg_mul]
  have h1 : (1 : ℝ) ∈ closure (Ioo (1 : ℝ) 2) := by
    rw [closure_Ioo (by norm_num : (1 : ℝ) ≠ 2)]
    exact ⟨le_rfl, by norm_num⟩
  have h1' : (1 : ℂ) ∈ closure ((fun x : ℝ => (x : ℂ)) '' Ioo (1 : ℝ) 2) := by
    simpa only [Complex.ofReal_one] using
      (Complex.continuous_ofReal.continuousWithinAt.mem_closure_image h1)
  have hcl : (1 : ℂ) ∈ closure ({z | f z = g z} \ {(1 : ℂ)}) := by
    apply closure_mono _ h1'
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨hre x (zero_lt_one.trans hx.1), ?_⟩
    simpa [← Complex.ofReal_one] using hx.1.ne'
  exact hf.eqOn_of_preconnected_of_mem_closure hg (convex_halfSpace_re_gt 0).isPreconnected
    (show (1 : ℂ) ∈ U by simp [U]) hcl hz

#print axioms gamma_integral_complex_scale

end ModeFivePartitions

namespace ModeFivePartitions

open scoped FourierTransform RealInnerProductSpace

/-- The right vertical line used in the Ford-circle substitution. -/
noncomputable def laplaceLine (y : ℝ) : ℂ := 1 + (y : ℂ) * Complex.I

@[simp] theorem laplaceLine_re (y : ℝ) : (laplaceLine y).re = 1 := by
  simp [laplaceLine, Complex.add_re, Complex.mul_re]

@[simp] theorem laplaceLine_im (y : ℝ) : (laplaceLine y).im = y := by
  simp [laplaceLine, Complex.add_im, Complex.mul_im]

private theorem laplaceLine_ne_zero (y : ℝ) : laplaceLine y ≠ 0 := by
  intro h
  have hz := congrArg Complex.re h
  simp at hz

theorem laplace_inverse_power_norm_le (a y : ℝ) (ha : 2 ≤ a) :
    ‖(1 / laplaceLine y) ^ (a : ℂ)‖ ≤ (1 + y ^ 2)⁻¹ := by
  have hn : 1 ≤ ‖laplaceLine y‖ := by
    simpa only [laplaceLine_re, abs_one] using Complex.abs_re_le_norm (laplaceLine y)
  have hpos := one_pos.trans_le hn
  rw [Complex.norm_cpow_real, norm_div, norm_one, one_div]
  calc
    _ ≤ (‖laplaceLine y‖⁻¹) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (inv_pos.mpr hpos) (inv_le_one_of_one_le₀ hn) ha
    _ = _ := by
      rw [Real.rpow_two, inv_pow, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
        laplaceLine_re, laplaceLine_im, one_mul, pow_two]

set_option maxHeartbeats 800000 in
theorem laplace_inverse_power_integrable (a : ℝ) (ha : 2 ≤ a) :
    Integrable (fun y => (1 / laplaceLine y) ^ (a : ℂ)) := by
  apply integrable_inv_one_add_sq.mono'
  · have hl : Continuous laplaceLine := by unfold laplaceLine; fun_prop
    have hOne : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
    have hDiv : Continuous (fun t : ℝ => (1 : ℂ) / laplaceLine t) :=
      hOne.div hl laplaceLine_ne_zero
    have h : Continuous (fun y => (1 / laplaceLine y) ^ (a : ℂ)) := by
      refine continuous_iff_continuousAt.mpr fun y => ?_
      have hpos : 0 < (1 / laplaceLine y).re := by
        rw [one_div, Complex.inv_re, laplaceLine_re]
        exact div_pos one_pos (Complex.normSq_pos.mpr (laplaceLine_ne_zero y))
      have hPow : ContinuousAt (fun z : ℂ => z ^ (a : ℂ)) (1 / laplaceLine y) :=
        continuousAt_cpow_const (Or.inl hpos)
      exact ContinuousAt.comp' (f := fun t : ℝ => (1 : ℂ) / laplaceLine t)
        (x := y) hPow hDiv.continuousAt
    exact h.aestronglyMeasurable
  · exact ae_of_all _ fun y => laplace_inverse_power_norm_le a y ha

private noncomputable def gammaDensity (a : ℝ) : ℝ → ℂ :=
  (Ioi (0 : ℝ)).indicator (gammaIntegrand a 1)

private theorem gammaDensity_fourier (a : ℝ) (ha : 0 < a) (y : ℝ) :
    𝓕 (gammaDensity a) y = (1 / laplaceLine (2 * Real.pi * y)) ^ (a : ℂ) * Complex.Gamma a := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  have heq : (fun t : ℝ => Complex.exp (↑(-2 * Real.pi * t * y) * Complex.I) • gammaDensity a t) =
      (Ioi (0 : ℝ)).indicator (gammaIntegrand a (laplaceLine (2 * Real.pi * y))) := by
    funext t
    by_cases ht : t ∈ Ioi (0 : ℝ)
    · rw [gammaDensity, indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul,
        gammaIntegrand, gammaIntegrand, mul_left_comm, ← Complex.exp_add]
      congr 2
      unfold laplaceLine
      push_cast
      ring
    · simp [gammaDensity, indicator_of_notMem ht]
  rw [heq, integral_indicator measurableSet_Ioi]
  exact gamma_integral_complex_scale ha (by simp)

private theorem gammaDensity_continuousAt (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    ContinuousAt (gammaDensity a) b := by
  rcases lt_or_gt_of_ne hb with h | h
  · have hz : ContinuousAt (fun _ : ℝ => (0 : ℂ)) b := continuousAt_const
    apply hz.congr
    filter_upwards [isOpen_Iio.mem_nhds (show b ∈ Iio (0 : ℝ) from h)] with t ht
    have h' : ¬ t ∈ Ioi (0 : ℝ) := fun he => (lt_asymm (show t < 0 from ht)) (show 0 < t from he)
    simp [gammaDensity, indicator_of_notMem h']
  · have hraw : ContinuousAt (gammaIntegrand a 1) b := by
      have hp := Real.continuousAt_rpow_const b (a - 1) (Or.inl hb)
      exact (Complex.continuous_ofReal.continuousAt.comp hp).mul (by fun_prop)
    apply hraw.congr
    filter_upwards [isOpen_Ioi.mem_nhds (show b ∈ Ioi (0 : ℝ) from h)] with t ht
    simp [gammaDensity, indicator_of_mem ht]

private theorem integral_vertical_frequency {a b : ℝ} (ha : 2 ≤ a) (hb : b ≠ 0) :
    (∫ y : ℝ, Complex.exp ((b : ℂ) * y * Complex.I) *
        (1 / laplaceLine y) ^ (a : ℂ)) * Complex.Gamma a =
      (2 * Real.pi : ℝ) • gammaDensity a b := by
  have ha0 : 0 < a := by linarith
  have hd : Integrable (gammaDensity a) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      (gammaIntegrand_integrable a 1 ha0 (by simp))
  let s : ℝ := 2 * Real.pi
  have hs : 0 < s := mul_pos (by norm_num) Real.pi_pos
  have hF : Integrable (𝓕 (gammaDensity a)) := by
    rw [show 𝓕 (gammaDensity a) =
      (fun y => (1 / laplaceLine (s * y)) ^ (a : ℂ) * Complex.Gamma a)
      from funext (gammaDensity_fourier a ha0)]
    exact ((laplace_inverse_power_integrable a ha).comp_mul_left' hs.ne').mul_const _
  have hInv := hd.fourierInv_fourier_eq hF (gammaDensity_continuousAt a hb)
  rw [Real.fourierInv_eq'] at hInv
  simp only [Real.inner_apply, smul_eq_mul] at hInv
  simp_rw [gammaDensity_fourier a ha0] at hInv
  let G : ℝ → ℂ := fun y => Complex.exp ((b : ℂ) * y * Complex.I) *
    (1 / laplaceLine y) ^ (a : ℂ)
  have hchange : (fun y : ℝ =>
      Complex.exp (↑(2 * Real.pi * (y * b)) * Complex.I) *
        ((1 / laplaceLine (2 * Real.pi * y)) ^ (a : ℂ) * Complex.Gamma a)) =
      (fun y : ℝ => G (s * y) * Complex.Gamma a) := by
    funext y
    have he : Complex.exp (↑(2 * Real.pi * (y * b)) * Complex.I) =
        Complex.exp ((b : ℂ) * ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
      congr 1
      push_cast
      ring
    rw [he]
    exact (mul_assoc _ _ _).symm
  rw [hchange, integral_mul_const, Measure.integral_comp_mul_left,
    abs_of_pos (inv_pos.mpr hs), Complex.real_smul] at hInv
  apply (mul_left_cancel₀ (show (s : ℂ)⁻¹ ≠ 0 by exact inv_ne_zero (Complex.ofReal_ne_zero.mpr hs.ne')))
  rw [Complex.real_smul, inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr hs.ne')]
  rwa [Complex.ofReal_inv, mul_assoc] at hInv

/-- Fourier inversion of the Gamma transform along the full right vertical line. -/
theorem inverse_laplace_power {a b : ℝ} (ha : 2 ≤ a) (hb : b ≠ 0) :
    (∫ y : ℝ, Complex.exp ((b : ℂ) * laplaceLine y) *
        (1 / laplaceLine y) ^ (a : ℂ)) * Complex.Gamma a =
      (2 * Real.pi : ℝ) • (Ioi (0 : ℝ)).indicator (fun x => ((x ^ (a - 1) : ℝ) : ℂ)) b := by
  have h := integral_vertical_frequency ha hb
  have hex (y : ℝ) : Complex.exp ((b : ℂ) * laplaceLine y) =
      Complex.exp (b : ℂ) * Complex.exp ((b : ℂ) * y * Complex.I) := by
    rw [← Complex.exp_add, laplaceLine, mul_add, mul_one, mul_assoc]
  let Q := ∫ y : ℝ, Complex.exp ((b : ℂ) * y * Complex.I) *
    (1 / laplaceLine y) ^ (a : ℂ)
  have hi : (∫ y : ℝ, Complex.exp ((b : ℂ) * laplaceLine y) *
      (1 / laplaceLine y) ^ (a : ℂ)) = Complex.exp (b : ℂ) * Q := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with y
    rw [hex, mul_assoc]
  rw [hi, mul_assoc, show Q * Complex.Gamma a = _ from h]
  have hd : Complex.exp (b : ℂ) * gammaDensity a b =
      (Ioi (0 : ℝ)).indicator (fun x => ((x ^ (a - 1) : ℝ) : ℂ)) b := by
    by_cases hpos : b ∈ Ioi (0 : ℝ)
    · rw [gammaDensity, indicator_of_mem hpos, indicator_of_mem hpos, gammaIntegrand,
        neg_one_mul, mul_left_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    · simp [gammaDensity, indicator_of_notMem hpos]
  rw [Complex.real_smul, Complex.real_smul, mul_left_comm (Complex.exp (b : ℂ)), hd]

#print axioms inverse_laplace_power

end ModeFivePartitions

open MeasureTheory Set

namespace ModeFivePartitions

/-- The full vertical integral after inversion of the standard Ford arc. -/
noncomputable def fordVerticalIntegral (a A B : ℝ) : ℂ :=
  ∫ y : ℝ, Complex.exp ((B : ℂ) * laplaceLine y) *
    (1 / laplaceLine y) ^ (a : ℂ) *
      Complex.exp ((A : ℂ) * (1 / laplaceLine y))

private theorem abs_reciprocal_laplaceLine (y : ℝ) : ‖1 / laplaceLine y‖ ≤ 1 := by
  have hn : 1 ≤ ‖laplaceLine y‖ := by
    simpa only [laplaceLine_re, abs_one] using Complex.abs_re_le_norm (laplaceLine y)
  rw [norm_div, norm_one, one_div]
  exact inv_le_one_of_one_le₀ hn

set_option maxHeartbeats 800000 in
/-- Expanding the small inverse-line exponential and integrating each Gamma transform. -/
theorem fordVerticalIntegral_hasSum {a A B : ℝ} (ha : 2 ≤ a) (hB : B ≠ 0) :
    HasSum
      (fun j : ℕ => ((A : ℂ) ^ j / (j.factorial : ℂ)) *
        ((2 * Real.pi : ℝ) • (Ioi (0 : ℝ)).indicator
          (fun x => ((x ^ (a + j - 1) : ℝ) : ℂ)) B) /
        Complex.Gamma ((a : ℂ) + (j : ℂ))) (fordVerticalIntegral a A B) := by
  let K : ℝ → ℂ := fun y => Complex.exp ((B : ℂ) * laplaceLine y) *
    (1 / laplaceLine y) ^ (a : ℂ)
  let P : ℝ → ℂ := fun y => (A : ℂ) * (1 / laplaceLine y)
  let F : ℕ → ℝ → ℂ := fun j y => K y * (P y ^ j / (j.factorial : ℂ))
  let g : ℝ → ℝ := fun y => Real.exp B * (1 + y ^ 2)⁻¹
  let w : ℕ → ℝ := fun j => |A| ^ j / j.factorial
  let bound : ℕ → ℝ → ℝ := fun j y => w j * g y
  have hsum : Summable w := by
    simpa only [w, smul_eq_mul, div_eq_inv_mul] using
      (NormedSpace.expSeries_summable' (𝕂 := ℝ) (|A| : ℝ))
  have hg : Integrable g :=
    integrable_inv_one_add_sq.const_mul _
  have hg' : Integrable (fun y => ∑' j, bound j y) := by
    have h : (fun y => ∑' j, bound j y) = fun y => (∑' j, w j) * g y := by
      funext y
      exact tsum_mul_right
    rw [h]
    exact hg.const_mul _
  have hcont : Continuous laplaceLine := by
    unfold laplaceLine
    fun_prop
  have hnonzero (y : ℝ) : laplaceLine y ≠ 0 := by
    intro h
    have hz := congrArg Complex.re h
    simp at hz
  have hK : ∀ y : ℝ, ‖K y‖ ≤ g y := by
    intro y
    have hn : ‖Complex.exp ((B : ℂ) * laplaceLine y)‖ = Real.exp B := by
      rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        laplaceLine_re, mul_one, zero_mul, sub_zero]
    rw [show ‖K y‖ = Real.exp B * ‖(1 / laplaceLine y) ^ (a : ℂ)‖ by dsimp [K]; rw [norm_mul, hn]]
    exact mul_le_mul_of_nonneg_left (laplace_inverse_power_norm_le a y ha) (Real.exp_pos _).le
  have hP (y : ℝ) : ‖P y‖ ≤ |A| := by
    dsimp [P]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_reciprocal_laplaceLine y)
  have hb (j : ℕ) : ∀ᵐ y ∂volume, ‖F j y‖ ≤ bound j y := by
    apply ae_of_all
    intro y
    dsimp only [F, bound, w]
    rw [norm_mul, norm_div, norm_pow, Complex.norm_natCast]
    rw [mul_comm]
    apply mul_le_mul
    · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hP y) j)
        (Nat.cast_nonneg _)
    · exact hK y
    · exact norm_nonneg _
    · positivity
  have hm (j : ℕ) : AEStronglyMeasurable (F j) volume := by
    have hOne : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
    have hL : Continuous (fun y => 1 / laplaceLine y) := hOne.div hcont hnonzero
    have hAcont : Continuous (fun _ : ℝ => (A : ℂ)) := continuous_const
    have hBcont : Continuous (fun _ : ℝ => (B : ℂ)) := continuous_const
    have hPm : Continuous P := hAcont.mul hL
    have hE : Continuous (fun y => Complex.exp ((B : ℂ) * laplaceLine y)) :=
      Complex.continuous_exp.comp (hBcont.mul hcont)
    have hLpow : AEStronglyMeasurable (fun y => (1 / laplaceLine y) ^ (a : ℂ)) volume :=
      (laplace_inverse_power_integrable a ha).1
    have hD : Continuous (fun y => P y ^ j / (j.factorial : ℂ)) := by
      simp_rw [div_eq_mul_inv]
      exact (hPm.pow j).mul continuous_const
    exact (hE.aestronglyMeasurable.mul hLpow).mul hD.aestronglyMeasurable
  have hs (y : ℝ) : HasSum (fun j : ℕ => F j y) (K y * Complex.exp (P y)) := by
    have h : HasSum (fun j : ℕ => P y ^ j / (j.factorial : ℂ)) (Complex.exp (P y)) := by
      rw [Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
      exact (by simpa only [smul_eq_mul, div_eq_inv_mul] using
        (NormedSpace.expSeries_summable' (𝕂 := ℂ) (P y)) :
        Summable (fun j : ℕ => P y ^ j / (j.factorial : ℂ))).hasSum
    exact h.mul_left _
  have hi :
      HasSum (fun j : ℕ => ∫ y : ℝ, F j y) (fordVerticalIntegral a A B) :=
    hasSum_integral_of_dominated_convergence bound hm hb
      (ae_of_all _ fun y => hsum.mul_right (g y)) hg' (ae_of_all _ hs)
  refine hi.congr_fun fun j => ?_
  have hF (y : ℝ) : F j y = (A : ℂ) ^ j / (j.factorial : ℂ) *
      (Complex.exp ((B : ℂ) * laplaceLine y) * (1 / laplaceLine y) ^ ((a : ℂ) + (j : ℂ))) := by
    have hn : 1 / laplaceLine y ≠ (0 : ℂ) := one_div_ne_zero (hnonzero y)
    dsimp [F, K, P]
    rw [Complex.cpow_add _ _ hn, Complex.cpow_natCast, mul_pow]
    ring
  have hj : 2 ≤ a + (j : ℝ) := ha.trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
  have h0 : Complex.Gamma ((a : ℂ) + (j : ℂ)) ≠ 0 := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_add, Complex.Gamma_ofReal]
    exact Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos (by linarith only [hj])).ne'
  have hinv := inverse_laplace_power hj hB
  rw [Complex.ofReal_add, Complex.ofReal_natCast] at hinv
  simp_rw [hF, integral_const_mul]
  rw [mul_div_assoc, ← (eq_div_iff h0).mpr hinv]

/-- When the vertical frequency is negative, every Gamma density term vanishes. -/
theorem fordVerticalIntegral_eq_zero_of_neg {a A B : ℝ} (ha : 2 ≤ a) (hB : B < 0) :
    fordVerticalIntegral a A B = 0 := by
  have hs := fordVerticalIntegral_hasSum (A := A) ha hB.ne
  have hb : B ∉ Ioi (0 : ℝ) := fun hn => (lt_asymm hn) hB
  simp only [Set.indicator_of_notMem hb, smul_zero, mul_zero, zero_div] at hs
  exact hs.unique hasSum_zero

#print axioms fordVerticalIntegral_hasSum
#print axioms fordVerticalIntegral_eq_zero_of_neg

end ModeFivePartitions

namespace ModeFivePartitions

/-- The half-integer Gamma factor in the positive Rademacher integral. -/
theorem gamma_five_halves_coeff (j : ℕ) :
    Real.Gamma ((j : ℝ) + 5 / 2) * (j.factorial : ℝ) * ((4 : ℝ) ^ j * (j + 1)) =
      ((2 * j + 3).factorial : ℝ) * Real.sqrt Real.pi / 8 := by
  induction j with
  | zero =>
    have h := Real.Gamma_nat_add_one_add_half 1
    norm_num at h ⊢
    linarith only [h]
  | succ j ih =>
    have hz : (j : ℝ) + 5 / 2 ≠ 0 := by positivity
    rw [Nat.factorial_succ j, show 2 * (j + 1) + 3 = (2 * j + 3) + 1 + 1 by omega,
      Nat.factorial_succ ((2 * j + 3) + 1), Nat.factorial_succ (2 * j + 3), pow_succ]
    push_cast
    rw [show (j : ℝ) + 1 + 5 / 2 = ((j : ℝ) + 5 / 2) + 1 by ring,
      Real.Gamma_add_one hz]
    calc
      _ = (2 * (j : ℝ) + 5) * (2 * (j : ℝ) + 4) *
          (Real.Gamma ((j : ℝ) + 5 / 2) * (j.factorial : ℝ) * ((4 : ℝ) ^ j * (j + 1))) := by
        ring
      _ = _ := by rw [ih]; ring

/-- The power series of the hyperbolic kernel, with its zero constant term removed. -/
theorem rademacherKernel_hasSum {z : ℝ} (hz : 0 < z) :
    HasSum (fun j : ℕ =>
      (4 * ((j : ℝ) + 1)) * z ^ (2 * j + 2) / ((2 * j + 3).factorial : ℝ))
      (rademacherKernel z) := by
  let G := fun n : ℕ => 2 * (z ^ (2 * n) / ((2 * n).factorial : ℝ) -
    (z ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)) / z)
  have hG : HasSum G (2 * (Real.cosh z - Real.sinh z / z)) :=
    ((Real.hasSum_cosh z).sub ((Real.hasSum_sinh z).div_const z)).mul_left _
  have hz0 : (0 : ℝ) < z := hz
  have hcoef (n : ℕ) : G n = (4 * (n : ℝ)) * z ^ (2 * n) / ((2 * n + 1).factorial : ℝ) := by
    have hfac : 0 < ((2 * n).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * n)
    have hn : (2 * (n : ℝ) + 1) ≠ 0 := by positivity
    unfold G
    rw [Nat.factorial_succ (2 * n), pow_succ]
    push_cast
    field_simp [hz.ne', hfac.ne', hn]
    ring
  have hsum0 : (∑ i ∈ Finset.range 1, G i) = 0 := by
    rw [Finset.sum_range_one, hcoef 0]
    norm_num
  have hshift := (hasSum_nat_add_iff' 1).mpr hG
  rw [hsum0, sub_zero] at hshift
  have hval : 2 * (Real.cosh z - Real.sinh z / z) = rademacherKernel z := by
    rw [rademacherKernel, Real.cosh_eq, Real.sinh_eq]
    ring
  rw [hval] at hshift
  refine hshift.congr_fun fun j => ?_
  rw [hcoef, show 2 * (j + 1) = 2 * j + 2 by omega,
    show 2 * j + 2 + 1 = 2 * j + 3 by omega]
  push_cast
  ring

#print axioms gamma_five_halves_coeff
#print axioms rademacherKernel_hasSum

end ModeFivePartitions

open Set

namespace ModeFivePartitions

/-- The complete inverse Ford-line integral at positive frequency, evaluated in closed form. -/
theorem fordVerticalIntegral_five_halves {A B : ℝ} (hA : 0 < A) (hB : 0 < B) :
    fordVerticalIntegral (5 / 2) A B =
      ((Real.sqrt Real.pi * Real.sqrt B / A *
        rademacherKernel (2 * Real.sqrt (A * B)) : ℝ) : ℂ) := by
  let z := 2 * Real.sqrt (A * B)
  let S := Real.sqrt Real.pi
  let L := S * Real.sqrt B / A
  have hz : 0 < z := by dsimp [z]; positivity
  have hz2 : z ^ 2 = 4 * (A * B) := by
    dsimp [z]
    rw [mul_pow, Real.sq_sqrt (mul_pos hA hB).le]
    norm_num
  have hS0 : 0 < S := Real.sqrt_pos_of_pos Real.pi_pos
  have hS2 : S ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hK := Complex.hasSum_ofReal.mpr ((rademacherKernel_hasSum hz).mul_left L)
  apply (fordVerticalIntegral_hasSum (a := 5 / 2) (A := A) (B := B)
    (by norm_num) hB.ne').unique
  refine hK.congr_fun fun j => ?_
  have hj0 : 0 < (j.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hf0 : 0 < ((2 * j + 3).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * j + 3)
  have hg0 : 0 < Real.Gamma ((5 / 2 : ℝ) + j) :=
    Real.Gamma_pos_of_pos (by positivity)
  have hG := gamma_five_halves_coeff j
  rw [add_comm (j : ℝ)] at hG
  have hp : B ^ ((5 / 2 : ℝ) + j - 1) = B * Real.sqrt B * B ^ j := by
    rw [show (5 / 2 : ℝ) + j - 1 = (1 + 1 / 2) + j by ring,
      Real.rpow_add hB, Real.rpow_add hB, Real.rpow_one, ← Real.sqrt_eq_rpow,
      Real.rpow_natCast]
  have hcoef : (1 : ℝ) / ((j.factorial : ℝ) * Real.Gamma ((5 / 2 : ℝ) + j)) =
      8 * ((4 : ℝ) ^ j * (j + 1)) / (((2 * j + 3).factorial : ℝ) * S) := by
    have hprod : ((j.factorial : ℝ) * Real.Gamma ((5 / 2 : ℝ) + j)) *
        (8 * ((4 : ℝ) ^ j * (j + 1))) = ((2 * j + 3).factorial : ℝ) * S := by
      calc
        _ = 8 * (Real.Gamma (5 / 2 + (j : ℝ)) * (j.factorial : ℝ) * (4 ^ j * (j + 1))) := by ring
        _ = _ := by rw [hG]; dsimp [S]; ring
    apply (eq_div_iff (mul_ne_zero hf0.ne' hS0.ne')).mpr
    rw [← hprod]
    field_simp [hj0.ne', hg0.ne']
  have hZ : z ^ (2 * j + 2) = (4 : ℝ) ^ j * A ^ j * B ^ j * (4 * (A * B)) := by
    rw [pow_add, pow_mul, hz2, mul_pow, mul_pow]
    ring
  have hcast : Complex.Gamma (((5 / 2 : ℝ) : ℂ) + (j : ℂ)) =
      (Real.Gamma ((5 / 2 : ℝ) + (j : ℝ)) : ℂ) := by
    rw [show (j : ℂ) = ((j : ℝ) : ℂ) by norm_cast, ← Complex.ofReal_add, Complex.Gamma_ofReal]
  rw [Set.indicator_of_mem (show B ∈ Ioi (0 : ℝ) from hB), Complex.real_smul, hcast]
  norm_cast
  calc
    _ = 2 * Real.pi * A ^ j * (B * Real.sqrt B * B ^ j) *
        (1 / ((j.factorial : ℝ) * Real.Gamma ((5 / 2 : ℝ) + j))) := by rw [hp]; ring
    _ = _ := by
      rw [hcoef, hZ, ← hS2]
      dsimp [L]
      field_simp [hA.ne', hf0.ne', hS0.ne']
      push_cast
      ring

/-- The complete positive-frequency integral has the normalization of one Rademacher summand. -/
theorem fordVerticalIntegral_normalization {x k : ℝ} (hx : 1 / 24 < x) (hk : 0 < k) :
    (k ^ (-(5 / 2 : ℝ))) •
      fordVerticalIntegral (5 / 2) (2 * Real.pi * (x - 1 / 24) / k ^ 2) (Real.pi / 12) =
      ((1 / (4 * Real.sqrt 3 * (x - 1 / 24)) * (1 / Real.sqrt k) *
        rademacherKernel (partitionRate * Real.sqrt (x - 1 / 24) / k) : ℝ) : ℂ) := by
  let D := x - 1 / 24
  have hD : 0 < D := sub_pos.mpr hx
  have hA : 0 < 2 * Real.pi * D / k ^ 2 := by positivity
  have hB : 0 < Real.pi / 12 := by positivity
  have hz : 2 * Real.sqrt ((2 * Real.pi * D / k ^ 2) * (Real.pi / 12)) =
      partitionRate * Real.sqrt D / k := by
    apply (sq_eq_sq₀ (by positivity) (by unfold partitionRate; positivity)).mp
    unfold partitionRate
    rw [mul_pow, Real.sq_sqrt (mul_pos hA hB).le, div_pow, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num), Real.sq_sqrt hD.le]
    ring
  have hr : Real.sqrt Real.pi * Real.sqrt (Real.pi / 12) = Real.pi / (2 * Real.sqrt 3) := by
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt Real.pi_pos.le, Real.sq_sqrt hB.le, div_pow, mul_pow,
      Real.sq_sqrt (by norm_num)]
    ring
  have hk0 : Real.sqrt k ≠ 0 := (Real.sqrt_pos_of_pos hk).ne'
  have hp : k ^ (-(5 / 2 : ℝ)) * k ^ 2 = 1 / Real.sqrt k := by
    rw [Real.rpow_neg hk.le,
      show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num, Real.rpow_add hk, Real.rpow_two,
      ← Real.sqrt_eq_rpow]
    field_simp [hk.ne', hk0]
  change (k ^ (-(5 / 2 : ℝ))) •
      fordVerticalIntegral (5 / 2) (2 * Real.pi * D / k ^ 2) (Real.pi / 12) = _
  rw [fordVerticalIntegral_five_halves hA hB, Complex.real_smul, ← Complex.ofReal_mul,
    Complex.ofReal_inj, hz, hr, ← hp]
  have hratio (d : ℝ) (hd : d ≠ 0) :
      (Real.pi / (2 * Real.sqrt 3)) / (2 * Real.pi * d / k ^ 2) =
        k ^ 2 / (4 * Real.sqrt 3 * d) := by
    have hpi0 := Real.pi_pos.ne'
    have hs0 : Real.sqrt (3 : ℝ) ≠ 0 := by positivity
    field_simp [hpi0, hs0, hd, hk.ne']
    norm_num
  rw [hratio D hD.ne']
  ring

#print axioms fordVerticalIntegral_five_halves
#print axioms fordVerticalIntegral_normalization

end ModeFivePartitions

namespace ModeFivePartitions

/-- The Ford circle above a rational point a/c. -/
def OnFordCircle (a c : ℝ) (τ : ℂ) : Prop :=
  (τ.re - a / c) ^ 2 + (τ.im - 1 / (2 * c ^ 2)) ^ 2 = (1 / (2 * c ^ 2)) ^ 2

/-- The rotation and rescaling used to take a Ford circle to the unit-diameter circle. -/
noncomputable def fordArcCoordinate (a c : ℝ) (τ : ℂ) : ℂ :=
  ⟨c ^ 2 * τ.im, -(c ^ 2 * (τ.re - a / c))⟩

/-- Inversion takes the Ford circle in the upper half-plane to the line Re w = 1. -/
theorem fordArcCoordinate_inv {a c : ℝ} {τ : ℂ} (hc : 0 < c) (hτ : 0 < τ.im)
    (h : OnFordCircle a c τ) :
    (fordArcCoordinate a c τ)⁻¹.re = 1 ∧
    (fordArcCoordinate a c τ)⁻¹.im = (τ.re - a / c) / τ.im := by
  have hc0 := hc.ne'
  have hd : (τ.re - a / c) ^ 2 + τ.im ^ 2 = τ.im / c ^ 2 := by
    unfold OnFordCircle at h
    have H := congrArg (fun x : ℝ => x * (c ^ 2) ^ 2 * 4) h
    field_simp [hc0] at H ⊢
    nlinarith only [H, mul_pos (pow_pos hc 2) (pow_pos hc 2)]
  have hn : Complex.normSq (fordArcCoordinate a c τ) = c ^ 2 * τ.im := by
    rw [Complex.normSq_apply]
    change (c ^ 2 * τ.im) * (c ^ 2 * τ.im) +
        -(c ^ 2 * (τ.re - a / c)) * -(c ^ 2 * (τ.re - a / c)) = _
    calc
      _ = (c ^ 2) ^ 2 * ((τ.re - a / c) ^ 2 + τ.im ^ 2) := by ring
      _ = _ := by rw [hd]; field_simp [hc0]
  rw [Complex.inv_re, Complex.inv_im, hn]
  change (c ^ 2 * τ.im) / (c ^ 2 * τ.im) = 1 ∧
    (-(-(c ^ 2 * (τ.re - a / c)))) / (c ^ 2 * τ.im) = _
  constructor
  · exact div_self (mul_pos (pow_pos hc 2) hτ).ne'
  · rw [neg_neg]
    field_simp [hc0, hτ.ne']

noncomputable def fordTangency (a b c d : ℝ) : ℂ :=
  ⟨(a * c + b * d) / (c ^ 2 + d ^ 2), 1 / (c ^ 2 + d ^ 2)⟩

/-- The two Farey-neighbor circles meet at the displayed point above the real axis. -/
theorem fordTangency_mem {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hdet : (b * c - a * d) ^ 2 = 1) :
    OnFordCircle a c (fordTangency a b c d) ∧
      OnFordCircle b d (fordTangency a b c d) := by
  have hsum : 0 < c ^ 2 + d ^ 2 := by positivity
  have hr : (fordTangency a b c d).re - a / c =
      d * (b * c - a * d) / (c * (c ^ 2 + d ^ 2)) := by
    change (a * c + b * d) / (c ^ 2 + d ^ 2) - a / c = _
    field_simp [hc.ne', hsum.ne']
    ring
  have hs : (fordTangency a b c d).re - b / d =
      -(c * (b * c - a * d)) / (d * (c ^ 2 + d ^ 2)) := by
    change (a * c + b * d) / (c ^ 2 + d ^ 2) - b / d = _
    field_simp [hd.ne', hsum.ne']
    ring
  constructor
  · unfold OnFordCircle
    rw [hr]
    change (d * (b * c - a * d) / (c * (c ^ 2 + d ^ 2))) ^ 2 +
      (1 / (c ^ 2 + d ^ 2) - 1 / (2 * c ^ 2)) ^ 2 = (1 / (2 * c ^ 2)) ^ 2
    rw [div_pow, mul_pow, hdet]
    field_simp [hc.ne', hsum.ne']
    ring
  · unfold OnFordCircle
    rw [hs]
    change (-(c * (b * c - a * d)) / (d * (c ^ 2 + d ^ 2))) ^ 2 +
      (1 / (c ^ 2 + d ^ 2) - 1 / (2 * d ^ 2)) ^ 2 = (1 / (2 * d ^ 2)) ^ 2
    rw [div_pow, neg_sq, mul_pow, hdet]
    field_simp [hd.ne', hsum.ne']
    ring

#print axioms fordArcCoordinate_inv
#print axioms fordTangency_mem

/-- At a Farey edge the two inversions give the exact heights of the vertical segments. -/
theorem fordTangency_inverse_endpoints {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hdet : b * c - a * d = 1) :
    (fordArcCoordinate a c (fordTangency a b c d))⁻¹ = ⟨1, d / c⟩ ∧
      (fordArcCoordinate b d (fordTangency a b c d))⁻¹ = ⟨1, -(c / d)⟩ := by
  let τ := fordTangency a b c d
  have hsum : 0 < c ^ 2 + d ^ 2 := by positivity
  have hτ : 0 < τ.im := one_div_pos.mpr hsum
  obtain ⟨hl, hr⟩ := fordTangency_mem hc hd (show (b * c - a * d) ^ 2 = 1 by
    rw [hdet, one_pow])
  obtain ⟨hlr, hli⟩ := fordArcCoordinate_inv hc hτ hl
  obtain ⟨hrr, hri⟩ := fordArcCoordinate_inv hd hτ hr
  constructor
  · apply Complex.ext hlr
    rw [hli]
    change ((a * c + b * d) / (c ^ 2 + d ^ 2) - a / c) /
      (1 / (c ^ 2 + d ^ 2)) = d / c
    field_simp [hc.ne', hsum.ne']
    nlinarith only [congrArg (fun z : ℝ => z * d) hdet]
  · apply Complex.ext hrr
    rw [hri]
    change ((a * c + b * d) / (c ^ 2 + d ^ 2) - b / d) /
      (1 / (c ^ 2 + d ^ 2)) = -(c / d)
    field_simp [hd.ne', hsum.ne']
    nlinarith only [congrArg (fun z : ℝ => z * c) hdet]

#print axioms fordTangency_inverse_endpoints
end ModeFivePartitions

namespace ModeFivePartitions

/-- Every residue class modulo c has a representative in the last c positive integers up to N. -/
private theorem last_residue (N c r : ℤ) (hc : 0 < c) (hcN : c ≤ N) :
    ∃ d q : ℤ, 0 < d ∧ d ≤ N ∧ N < d + c ∧ d = r + c * q := by
  let d := N - (N - r) % c
  let q := (N - r) / c
  have h0 := Int.emod_nonneg (N - r) hc.ne'
  have h1 := Int.emod_lt_of_pos (N - r) hc
  refine ⟨d, q, ?_, ?_, ?_, ?_⟩
  · dsimp [d]; omega
  · dsimp [d]; omega
  · dsimp [d]; omega
  · have he := Int.mul_ediv_add_emod (N - r) c
    dsimp [d, q]
    omega

/-- Two unimodular fractions have no fraction with smaller denominator than their mediant between them. -/
theorem denominator_ge_of_unimodular_between
    {a b c d u v : ℤ} (hc : 0 < c) (hd : 0 < d)
    (hdet : b * c - a * d = 1) (hl : a * v < u * c) (hr : u * d < b * v) :
    c + d ≤ v := by
  have hl1 : 1 ≤ u * c - a * v := by omega
  have hr1 : 1 ≤ b * v - u * d := by omega
  have he : d * (u * c - a * v) + c * (b * v - u * d) = v := by
    have ht := congrArg (fun x : ℤ => v * x) hdet
    nlinarith only [ht]
  calc
    c + d = d * 1 + c * 1 := by ring
    _ ≤ d * (u * c - a * v) + c * (b * v - u * d) :=
      add_le_add (mul_le_mul_of_nonneg_left hl1 hd.le) (mul_le_mul_of_nonneg_left hr1 hc.le)
    _ = v := he

/-- A reduced fraction in [0,1) has a right Farey neighbor of any order N ≥ c. -/
theorem exists_right_farey_neighbor (a c N : ℕ) (ha : a < c) (hcN : c ≤ N)
    (hg : Nat.Coprime a c) :
    ∃ b d : ℕ, 0 < d ∧ d ≤ N ∧ N < d + c ∧ b ≤ d ∧
      (b : ℤ) * c - (a : ℤ) * d = 1 := by
  have hac : (a : ℤ) < c := by exact_mod_cast ha
  have hc : 0 < (c : ℤ) := (Int.natCast_nonneg a).trans_lt hac
  have hcN' : (c : ℤ) ≤ N := by exact_mod_cast hcN
  have hG := Nat.gcd_eq_gcd_ab a c
  rw [hg.gcd_eq_one, Nat.cast_one] at hG
  obtain ⟨d, q, hd, hdN, hlarge, hres⟩ :=
    last_residue (N : ℤ) c (-(Nat.gcdA a c)) hc hcN'
  let b : ℤ := Nat.gcdB a c + (a : ℤ) * q
  have hdet : b * (c : ℤ) - (a : ℤ) * d = 1 := by
    rw [hres]
    dsimp [b]
    nlinarith only [hG]
  have hb0 : 0 ≤ b := by
    by_contra! hn
    have h1 := mul_neg_of_neg_of_pos hn hc
    have h2 := mul_nonneg (Int.natCast_nonneg a) hd.le
    linarith only [hdet, h1, h2]
  have hbd : b ≤ d := by
    have h1 : (a : ℤ) + 1 ≤ c := by omega
    have hm := mul_le_mul_of_nonneg_right h1 hd.le
    have hd1 : 1 ≤ d := by omega
    by_contra! hn
    have hn' := mul_lt_mul_of_pos_right hn hc
    nlinarith only [hdet, hm, hd1, hn']
  refine ⟨b.toNat, d.toNat, ?_⟩
  exact_mod_cast (show (0 : ℤ) < (d.toNat : ℤ) ∧ (d.toNat : ℤ) ≤ N ∧
    (N : ℤ) < (d.toNat : ℤ) + c ∧ (b.toNat : ℤ) ≤ d.toNat ∧
      (b.toNat : ℤ) * c - (a : ℤ) * d.toNat = 1 by
        rw [Int.toNat_of_nonneg hb0, Int.toNat_of_nonneg hd.le]
        exact ⟨hd, hdN, hlarge, hbd, hdet⟩)

/-- A reduced fraction in (0,1] has a left Farey neighbor of any order N ≥ c. -/
theorem exists_left_farey_neighbor (a c N : ℕ) (ha : 0 < a) (hac : a ≤ c) (hcN : c ≤ N)
    (hg : Nat.Coprime a c) :
    ∃ b d : ℕ, 0 < d ∧ d ≤ N ∧ N < d + c ∧ b ≤ d ∧
      (a : ℤ) * d - (b : ℤ) * c = 1 := by
  have ha' : 0 < (a : ℤ) := by exact_mod_cast ha
  have hac' : (a : ℤ) ≤ c := by exact_mod_cast hac
  have hc : 0 < (c : ℤ) := ha'.trans_le hac'
  have hcN' : (c : ℤ) ≤ N := by exact_mod_cast hcN
  have hG := Nat.gcd_eq_gcd_ab a c
  rw [hg.gcd_eq_one, Nat.cast_one] at hG
  obtain ⟨d, q, hd, hdN, hlarge, hres⟩ :=
    last_residue (N : ℤ) c (Nat.gcdA a c) hc hcN'
  let b : ℤ := (a : ℤ) * q - Nat.gcdB a c
  have hdet : (a : ℤ) * d - b * (c : ℤ) = 1 := by
    rw [hres]
    dsimp [b]
    nlinarith only [hG]
  have hb0 : 0 ≤ b := by
    have hai : (1 : ℤ) ≤ a := by omega
    have hdi : (1 : ℤ) ≤ d := by omega
    have hp := mul_le_mul hai hdi (by norm_num : (0 : ℤ) ≤ 1) ha'.le
    by_contra! hn
    have hNeg := mul_neg_of_neg_of_pos hn hc
    linarith only [hdet, hp, hNeg]
  have hbd : b ≤ d := by
    have hm := mul_le_mul_of_nonneg_right hac' hd.le
    by_contra! hn
    have hn' := mul_lt_mul_of_pos_right hn hc
    linarith only [hdet, hm, hn']
  refine ⟨b.toNat, d.toNat, ?_⟩
  exact_mod_cast (show (0 : ℤ) < (d.toNat : ℤ) ∧ (d.toNat : ℤ) ≤ N ∧
    (N : ℤ) < (d.toNat : ℤ) + c ∧ (b.toNat : ℤ) ≤ d.toNat ∧
      (a : ℤ) * d.toNat - (b.toNat : ℤ) * c = 1 by
        rw [Int.toNat_of_nonneg hb0, Int.toNat_of_nonneg hd.le]
        exact ⟨hd, hdN, hlarge, hbd, hdet⟩)

#print axioms denominator_ge_of_unimodular_between
#print axioms exists_right_farey_neighbor
#print axioms exists_left_farey_neighbor

end ModeFivePartitions

open MeasureTheory Set Filter Finset
open scoped Topology

namespace ModeFivePartitions

/-- The summability budget after counting at most k numerators at denominator k. -/
theorem ford_cusp_weight_summable :
    Summable (fun k : ℕ => ((k : ℝ) + 1) * ((k : ℝ) + 1) ^ (-(5 / 2 : ℝ))) := by
  have h : Summable (fun k : ℕ => (k : ℝ) ^ (-(3 / 2 : ℝ))) :=
    Real.summable_nat_rpow.mpr (by norm_num)
  have hs : Summable (fun k : ℕ => ((k : ℝ) + 1) ^ (-(3 / 2 : ℝ))) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (summable_nat_add_iff 1).mpr h
  refine hs.congr fun k => ?_
  have hk : 0 < (k : ℝ) + 1 := by positivity
  symm
  calc
    _ = ((k : ℝ) + 1) ^ (1 + -(5 / 2 : ℝ)) := by rw [Real.rpow_add hk, Real.rpow_one]
    _ = _ := by norm_num

/-- Replace each finite Ford-arc integral by its full vertical limit in a summable cusp family. -/
theorem ford_cusp_hasSum_of_cutoffs
    (f : ℕ → ℕ → ℝ → ℂ) (g : ℝ → ℝ) (w : ℕ → ℝ)
    (left right : ℕ → ℕ → ℕ → ℝ) (p : ℂ)
    (hf : ∀ k h, AEStronglyMeasurable (f k h) volume)
    (hg : Integrable g) (hg0 : ∀ y, 0 ≤ g y) (hw0 : ∀ k, 0 ≤ w k)
    (hw : Summable (fun k : ℕ => ((k : ℝ) + 1) * w k))
    (hdom : ∀ k h y, ‖f k h y‖ ≤ w k * g y)
    (hcover : ∀ k h y, ∀ᶠ N : ℕ in atTop, y ∈ Icc (left N k h) (right N k h))
    (hfinite : ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ range N, ∑ h ∈ range (k + 1),
        ∫ y in Icc (left N k h) (right N k h), f k h y) = p) :
    HasSum (fun k : ℕ => ∑ h ∈ range (k + 1), ∫ y : ℝ, f k h y) p := by
  let trunc := fun N k : ℕ => if k < N then
      ∑ h ∈ range (k + 1), ∫ y in Icc (left N k h) (right N k h), f k h y
    else 0
  let full := fun k : ℕ => ∑ h ∈ range (k + 1), ∫ y : ℝ, f k h y
  let budget := fun k : ℕ => ((k : ℝ) + 1) * w k * ∫ y : ℝ, g y
  have hb : Summable budget := hw.mul_right _
  have hgI : 0 ≤ ∫ y : ℝ, g y := integral_nonneg hg0
  have hi (k h : ℕ) (E : Set ℝ) (hE : MeasurableSet E) :
      ‖∫ y in E, f k h y‖ ≤ w k * ∫ y : ℝ, g y := by
    rw [← integral_indicator hE, ← integral_const_mul]
    apply norm_integral_le_of_norm_le (hg.const_mul (w k))
    apply ae_of_all
    intro y
    by_cases hy : y ∈ E
    · simpa only [indicator_of_mem hy] using hdom k h y
    · rw [indicator_of_notMem hy, norm_zero]
      exact mul_nonneg (hw0 k) (hg0 y)
  have hfull (k : ℕ) : ‖full k‖ ≤ budget k := by
    dsimp [full, budget]
    calc
      _ ≤ ∑ h ∈ range (k + 1), ‖∫ y : ℝ, f k h y‖ := norm_sum_le _ _
      _ ≤ ∑ _h ∈ range (k + 1), w k * ∫ y : ℝ, g y := by
        apply Finset.sum_le_sum
        intro h _
        simpa only [Measure.restrict_univ] using hi k h univ MeasurableSet.univ
      _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
        Nat.cast_one, mul_assoc]
  have ht (N k : ℕ) : ‖trunc N k‖ ≤ budget k := by
    dsimp [trunc, budget]
    split_ifs with hN
    · calc
        _ ≤ ∑ h ∈ range (k + 1), ‖∫ y in Icc (left N k h) (right N k h), f k h y‖ :=
          norm_sum_le _ _
        _ ≤ ∑ _h ∈ range (k + 1), w k * ∫ y : ℝ, g y := by
          apply Finset.sum_le_sum
          intro h _
          exact hi k h _ measurableSet_Icc
        _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add,
          Nat.cast_one, mul_assoc]
    · exact norm_zero.trans_le (mul_nonneg (mul_nonneg (by positivity) (hw0 k)) hgI)
  have hlim (k h : ℕ) :
      Tendsto (fun N : ℕ => ∫ y in Icc (left N k h) (right N k h), f k h y)
        atTop (𝓝 (∫ y : ℝ, f k h y)) := by
    simp_rw [← integral_indicator measurableSet_Icc]
    apply tendsto_integral_of_dominated_convergence (fun y => w k * g y)
    · intro N
      exact (hf k h).indicator measurableSet_Icc
    · exact hg.const_mul _
    · intro N
      apply ae_of_all
      intro y
      by_cases hy : y ∈ Icc (left N k h) (right N k h)
      · simpa only [indicator_of_mem hy] using hdom k h y
      · rw [indicator_of_notMem hy, norm_zero]
        exact mul_nonneg (hw0 k) (hg0 y)
    · apply ae_of_all
      intro y
      apply tendsto_const_nhds.congr'
      filter_upwards [hcover k h y] with N hN
      exact (indicator_of_mem hN _).symm
  have hpoint (k : ℕ) : Tendsto (fun N => trunc N k) atTop (𝓝 (full k)) := by
    apply (tendsto_finsetSum _ fun h _ => hlim k h).congr'
    filter_upwards [eventually_gt_atTop k] with N hN
    simp [trunc, hN]
  have htend := tendsto_tsum_of_dominated_convergence hb hpoint
    (Eventually.of_forall fun N k => ht N k)
  have hconst : (fun N => ∑' k, trunc N k) =ᶠ[atTop] fun _ => p := by
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    rw [tsum_eq_sum (s := range N)]
    · rw [← hfinite N hN]
      apply Finset.sum_congr rfl
      intro k hk
      simp [trunc, Finset.mem_range.mp hk]
    · intro k hk
      simp [trunc, show ¬ k < N by simpa only [Finset.mem_range] using hk]
  have heq : (∑' k, full k) = p := tendsto_nhds_unique (htend.congr' hconst) tendsto_const_nhds
  exact heq ▸ (hb.of_norm_bounded hfull).hasSum

#print axioms ford_cusp_weight_summable
#print axioms ford_cusp_hasSum_of_cutoffs

end ModeFivePartitions

open MeasureTheory

namespace ModeFivePartitions

/-- Positive q-power modes make no contribution on the full inverse Ford line. -/
theorem ford_vertical_mode_cancellation {a A B T : ℝ} (ha : 2 ≤ a) (hB : B < T)
    (hT : 0 < T) (coeff : ℕ → ℂ) (q : ℝ → ℂ)
    (hs : Summable (fun m : ℕ => ‖coeff m‖ * Real.exp (-T * m)))
    (hq : ∀ y : ℝ, HasSum
      (fun m : ℕ => coeff m * Complex.exp ((-(T * m) : ℝ) * laplaceLine y)) (q y)) :
    (∫ y : ℝ, Complex.exp ((B : ℂ) * laplaceLine y) * (1 / laplaceLine y) ^ (a : ℂ) *
      Complex.exp ((A : ℂ) * (1 / laplaceLine y)) * q y) =
      coeff 0 * fordVerticalIntegral a A B := by
  let V : ℝ → ℂ := fun y => 1 / laplaceLine y
  let K : ℝ → ℂ := fun y => Complex.exp ((B : ℂ) * laplaceLine y) * V y ^ (a : ℂ) *
    Complex.exp ((A : ℂ) * V y)
  let F : ℕ → ℝ → ℂ := fun m y => coeff m *
    (Complex.exp (((B - T * m : ℝ) : ℂ) * laplaceLine y) * V y ^ (a : ℂ) *
      Complex.exp ((A : ℂ) * V y))
  let g : ℝ → ℝ := fun y => Real.exp (B + |A|) * (1 + y ^ 2)⁻¹
  let w : ℕ → ℝ := fun m => ‖coeff m‖ * Real.exp (-T * m)
  let bound : ℕ → ℝ → ℝ := fun m y => w m * g y
  have hsum : Summable w := hs
  have hg : Integrable g := integrable_inv_one_add_sq.const_mul _
  have hg' : Integrable (fun y => ∑' m, bound m y) := by
    have heq : (fun y => ∑' m, bound m y) = fun y => (∑' m, w m) * g y := by
      funext y
      exact tsum_mul_right
    rw [heq]
    exact hg.const_mul _
  have hV (y : ℝ) : ‖V y‖ ≤ 1 := by
    have hnorm : 1 ≤ ‖laplaceLine y‖ := by
      simpa only [laplaceLine_re, abs_one] using Complex.abs_re_le_norm (laplaceLine y)
    dsimp [V]
    rw [norm_div, norm_one, one_div]
    exact inv_le_one_of_one_le₀ hnorm
  have hE (y : ℝ) : ‖Complex.exp ((A : ℂ) * V y)‖ ≤ Real.exp |A| := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      _ ≤ ‖(A : ℂ) * V y‖ := Complex.re_le_norm _
      _ ≤ _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_right (abs_nonneg _) (hV y)
  have hBnorm (m : ℕ) (y : ℝ) :
      ‖Complex.exp (((B - T * m : ℝ) : ℂ) * laplaceLine y)‖ = Real.exp (B - T * m) := by
    simp [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, laplaceLine_re]
  have hdom (m : ℕ) : ∀ᵐ y ∂volume, ‖F m y‖ ≤ bound m y := by
    apply ae_of_all
    intro y
    dsimp only [F, bound, w, g]
    calc
      _ = ‖coeff m‖ * (Real.exp (B - T * m) * ‖V y ^ (a : ℂ)‖ *
          ‖Complex.exp ((A : ℂ) * V y)‖) := by simp only [norm_mul, hBnorm]
      _ ≤ ‖coeff m‖ * (Real.exp (B - T * m) * (1 + y ^ 2)⁻¹ * Real.exp |A|) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul (mul_le_mul_of_nonneg_left
            (laplace_inverse_power_norm_le a y ha) (Real.exp_pos _).le)
            (hE y) (norm_nonneg _) (by positivity)) (norm_nonneg _)
      _ = _ := by rw [Real.exp_add, show B - T * m = B + (-T * m) by ring, Real.exp_add]; ring
  have hc : Continuous laplaceLine := by unfold laplaceLine; fun_prop
  have hn (y : ℝ) : laplaceLine y ≠ 0 := by
    intro he
    have h := congrArg Complex.re he
    simp at h
  have hOne : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
  have hVc : Continuous V := hOne.div hc hn
  have hEA : AEStronglyMeasurable (fun y => Complex.exp ((A : ℂ) * V y)) volume := by
    have hCA : Continuous (fun _ : ℝ => (A : ℂ)) := continuous_const
    exact (Complex.continuous_exp.comp (hCA.mul hVc)).aestronglyMeasurable
  have hmeas (m : ℕ) : AEStronglyMeasurable (F m) volume := by
    have hK : AEStronglyMeasurable (fun y => V y ^ (a : ℂ)) volume :=
      (laplace_inverse_power_integrable a ha).1
    have hCB : Continuous (fun _ : ℝ => ((B - T * m : ℝ) : ℂ)) := continuous_const
    have hExp : AEStronglyMeasurable
        (fun y => Complex.exp (((B - T * m : ℝ) : ℂ) * laplaceLine y)) volume :=
      (Complex.continuous_exp.comp (hCB.mul hc)).aestronglyMeasurable
    exact (hExp.mul hK |>.mul hEA).const_mul _
  have hF (y : ℝ) (m : ℕ) :
      F m y = K y * (coeff m * Complex.exp ((-(T * m) : ℝ) * laplaceLine y)) := by
    dsimp [F, K]
    have harg : ((B - T * (m : ℝ) : ℝ) : ℂ) * laplaceLine y =
        (B : ℂ) * laplaceLine y + ((-(T * (m : ℝ)) : ℝ) : ℂ) * laplaceLine y := by
      push_cast
      ring
    rw [harg, Complex.exp_add]
    ring
  have hlim (y : ℝ) : HasSum (fun m => F m y) (K y * q y) :=
    ((hq y).mul_left (K y)).congr_fun (hF y)
  have hInt :=
    hasSum_integral_of_dominated_convergence bound hmeas hdom
      (ae_of_all _ fun y => hsum.mul_right (g y)) hg' (ae_of_all _ hlim)
  have hint (m : ℕ) : (∫ y : ℝ, F m y) =
      if m = 0 then coeff 0 * fordVerticalIntegral a A B else 0 := by
    have hnorm : (∫ y : ℝ, F m y) = coeff m * fordVerticalIntegral a A (B - T * m) := by
      dsimp [F, fordVerticalIntegral]
      rw [integral_const_mul]
    rw [hnorm]
    split_ifs with hm
    · simp [hm]
    · have hM : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm)
      have hn : B - T * m < 0 := by
        have hx := mul_le_mul_of_nonneg_left hM hT.le
        linarith only [hx, hB]
      rw [fordVerticalIntegral_eq_zero_of_neg ha hn, mul_zero]
  have hs0 : HasSum (fun m : ℕ => if m = 0 then coeff 0 * fordVerticalIntegral a A B else 0)
      (coeff 0 * fordVerticalIntegral a A B) := hasSum_ite_eq _ _
  exact hInt.unique (hs0.congr_fun hint)

#print axioms ford_vertical_mode_cancellation

end ModeFivePartitions

open MeasureTheory Set
open scoped Interval

namespace ModeFivePartitions

private theorem primitive_integral_along {U : Set ℂ} {f F : ℂ → ℂ}
    (hF : ∀ z ∈ U, HasDerivAt F (f z) z) (hf : ContinuousOn f U)
    (γ γ' : ℝ → ℂ) (a b : ℝ) (hγ : MapsTo γ (uIcc a b) U)
    (hd : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t)
    (hdc : ContinuousOn γ' (uIcc a b)) :
    (∫ t in a..b, f (γ t) * γ' t) = F (γ b) - F (γ a) := by
  have hγc : ContinuousOn γ (uIcc a b) :=
    fun t ht => (hd t ht).continuousAt.continuousWithinAt
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun t ht => by
      simpa only [Function.comp_apply, Pi.mul_apply, smul_eq_mul, mul_comm (γ' t)] using
        (hF (γ t) (hγ ht)).scomp t (hd t ht))
    (((hf.comp hγc hγ).mul hdc).intervalIntegrable)

/-- Analytic integrals agree along differentiable paths with the same endpoints in an open convex set. -/
theorem contour_deform_open_convex {U : Set ℂ} (hU : Convex ℝ U) (ho : IsOpen U)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    (γ γ' δ δ' : ℝ → ℂ) (a b c d : ℝ)
    (hγ : MapsTo γ (uIcc a b) U) (hδ : MapsTo δ (uIcc c d) U)
    (hγd : ∀ t ∈ uIcc a b, HasDerivAt γ (γ' t) t)
    (hδd : ∀ t ∈ uIcc c d, HasDerivAt δ (δ' t) t)
    (hγc : ContinuousOn γ' (uIcc a b)) (hδc : ContinuousOn δ' (uIcc c d))
    (hstart : γ a = δ c) (hfinish : γ b = δ d) :
    (∫ t in a..b, f (γ t) * γ' t) = ∫ t in c..d, f (δ t) * δ' t := by
  obtain ⟨F, hF⟩ := hU.exists_forall_hasDerivWithinAt hf
  have hF' (z : ℂ) (hz : z ∈ U) : HasDerivAt F (f z) z :=
    (hF z hz).hasDerivAt (ho.mem_nhds hz)
  rw [primitive_integral_along hF' hf.continuousOn γ γ' a b hγ hγd hγc,
    primitive_integral_along hF' hf.continuousOn δ δ' c d hδ hδd hδc, hstart, hfinish]

/-- The Ford arc recovered from the vertical line parameter. -/
noncomputable def inverseFordArc (a c y : ℝ) : ℂ :=
  (a : ℂ) / c + (Complex.I / (c : ℂ) ^ 2) * (laplaceLine y)⁻¹

theorem inverseFordArc_im_pos {a c : ℝ} (hc : 0 < c) (y : ℝ) :
    0 < (inverseFordArc a c y).im := by
  have hL : laplaceLine y ≠ 0 := fun he => by
    have hh := congrArg Complex.re he
    simp at hh
  have hRe : 0 < (laplaceLine y)⁻¹.re := by
    rw [Complex.inv_re, laplaceLine_re]
    exact div_pos one_pos (Complex.normSq_pos.mpr hL)
  have hD : (0 : ℝ) < c ^ 2 := pow_pos hc 2
  unfold inverseFordArc
  rw [Complex.add_im, show ((a : ℂ) / c).im = 0 by rw [← Complex.ofReal_div, Complex.ofReal_im],
    zero_add]
  rw [show Complex.I / ((c : ℂ) ^ 2) = ((1 / c ^ 2 : ℝ) : ℂ) * Complex.I by
    rw [div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv, one_div, mul_comm] ]
  simp only [zero_add, Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    Complex.I_re, Complex.I_im, mul_zero, zero_mul, sub_zero, zero_add, add_zero, mul_one]
  exact mul_pos (one_div_pos.mpr hD) hRe

theorem inverseFordArc_deriv (a c y : ℝ) :
    HasDerivAt (inverseFordArc a c) (1 / ((c : ℂ) ^ 2 * laplaceLine y ^ 2)) y := by
  have hI : HasDerivAt laplaceLine Complex.I y := by
    have hr : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) y := by
      exact Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have h := (hr.mul_const Complex.I).const_add (1 : ℂ)
    rw [one_mul] at h
    exact h
  have hL : laplaceLine y ≠ 0 := fun he => by
    have hh := congrArg Complex.re he
    simp at hh
  have h := ((hI.inv hL).const_mul (Complex.I / (c : ℂ) ^ 2)).const_add ((a : ℂ) / c)
  refine h.congr_deriv ?_
  rw [show Complex.I / (c : ℂ) ^ 2 * (-Complex.I / laplaceLine y ^ 2) =
      (Complex.I * (-Complex.I)) / ((c : ℂ) ^ 2 * laplaceLine y ^ 2) by rw [div_mul_div_comm] ]
  rw [mul_neg, Complex.I_mul_I, neg_neg]


/-- A point of the Ford circle is recovered from its real vertical coordinate. -/
theorem inverseFordArc_recovers {a c : ℝ} {τ : ℂ} (hc : 0 < c) (hy : 0 < τ.im)
    (h : OnFordCircle a c τ) :
    inverseFordArc a c ((τ.re - a / c) / τ.im) = τ := by
  obtain ⟨hu, hv⟩ := fordArcCoordinate_inv hc hy h
  have he : laplaceLine ((τ.re - a / c) / τ.im) = (fordArcCoordinate a c τ)⁻¹ := by
    apply Complex.ext <;> simp only [laplaceLine_re, laplaceLine_im, hu, hv]
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  rw [inverseFordArc, he, inv_inv]
  apply Complex.ext
  · rw [Complex.add_re, ← Complex.ofReal_div, Complex.ofReal_re]
    rw [show Complex.I / ((c : ℂ) ^ 2) = (((1 / c ^ 2 : ℝ) : ℝ) : ℂ) * Complex.I by
      rw [div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv, one_div, mul_comm] ]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.ofReal_re, zero_mul, mul_zero, add_zero, sub_zero, zero_sub, mul_one]
    dsimp [fordArcCoordinate]
    field_simp [hc.ne']
    ring
  · rw [Complex.add_im, ← Complex.ofReal_div, Complex.ofReal_im, zero_add]
    rw [show Complex.I / ((c : ℂ) ^ 2) = (((1 / c ^ 2 : ℝ) : ℝ) : ℂ) * Complex.I by
      rw [div_eq_mul_inv, ← Complex.ofReal_pow, ← Complex.ofReal_inv, one_div, mul_comm] ]
    simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_im,
      Complex.ofReal_re, zero_mul, mul_zero, add_zero, zero_add, sub_zero, mul_one]
    dsimp [fordArcCoordinate]
    field_simp [hc.ne']

/-- Each Ford chord can be deformed to its parametrized circular arc. -/
theorem inverseFordArc_integral_eq_chord (a c u v : ℝ) (hc : 0 < c)
    (f : ℂ → ℂ) (hf : DifferentiableOn ℂ f {z : ℂ | 0 < z.im}) :
    let z₀ := inverseFordArc a c u
    let z₁ := inverseFordArc a c v
    (∫ t in u..v, f (inverseFordArc a c t) *
      (1 / ((c : ℂ) ^ 2 * laplaceLine t ^ 2))) =
        ∫ t in (0 : ℝ)..1, f (z₀ + (t : ℂ) * (z₁ - z₀)) * (z₁ - z₀) := by
  dsimp only
  let U := {z : ℂ | 0 < z.im}
  let z₀ := inverseFordArc a c u
  let z₁ := inverseFordArc a c v
  have h0 : 0 < z₀.im := inverseFordArc_im_pos hc u
  have h1 : 0 < z₁.im := inverseFordArc_im_pos hc v
  have hU : Convex ℝ U := convex_halfSpace_im_gt 0
  have ho : IsOpen U := Complex.continuous_im.isOpen_preimage (Ioi (0 : ℝ)) isOpen_Ioi
  refine contour_deform_open_convex hU ho hf _ _ _ _ u v 0 1
    (fun t _ => inverseFordArc_im_pos hc t) ?_ (fun t _ => inverseFordArc_deriv _ _ _)
    ?_ ?_ continuousOn_const ?_ ?_
  · intro t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by simpa [Set.uIcc_of_le zero_le_one] using ht
    change 0 < (z₀ + (t : ℂ) * (z₁ - z₀)).im
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.sub_im, zero_mul, add_zero]
    rw [show z₀.im + t * (z₁.im - z₀.im) = (1 - t) * z₀.im + t * z₁.im by ring]
    rcases eq_or_lt_of_le ht'.2 with he | ht1
    · rw [he, sub_self, zero_mul, zero_add, one_mul]
      exact h1
    · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.mpr ht1) h0) (mul_nonneg ht'.1 h1.le)
  · intro t _
    have he : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    have hh := (he.mul_const (z₁ - z₀)).const_add z₀
    rwa [one_mul] at hh
  · have hh : Continuous laplaceLine := by unfold laplaceLine; fun_prop
    have hC : Continuous (fun _ : ℝ => (c : ℂ) ^ 2) := continuous_const
    have hOne : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
    exact (hOne.div (hC.mul (hh.pow 2)) fun t => by
      apply mul_ne_zero (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hc.ne'))
      apply pow_ne_zero
      intro he
      have hh := congrArg Complex.re he
      simp at hh).continuousOn
  · simp
  · simp

#print axioms inverseFordArc_recovers
#print axioms inverseFordArc_integral_eq_chord

#print axioms contour_deform_open_convex
#print axioms inverseFordArc_im_pos
#print axioms inverseFordArc_deriv

end ModeFivePartitions

end

section

/- The proofs below are adapted from PaperLib's HalfWeightEta module
   (google-deepmind/formal-papers, 73c76b4ba5589d4214cc55baeacc7d3984d29c86).
   See the donor's license in the source archive. -/

open UpperHalfPlane hiding I
open Real Complex ModularForm
open scoped Manifold MatrixGroups ModularForm Topology

namespace Derivative
noncomputable section

private theorem mdifferentiable_SL_smul (γ : SL(2, ℤ)) : MDiff (fun τ : ℍ => γ • τ) := by
  let g := Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) γ)
  change MDiff (fun τ : ℍ => g • τ)
  apply UpperHalfPlane.mdifferentiable_smul
  simp [g]

theorem eta_mdifferentiable : MDiff (fun τ : ℍ ↦ η τ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (fun z hz ↦ (differentiableAt_eta_of_mem_upperHalfPlaneSet hz)
    |>.differentiableWithinAt) fun z hz ↦ by simp [ofComplex_apply_of_im_pos hz]

/-- Holomorphy of the reciprocal Dedekind eta function `τ ↦ (η τ)⁻¹` on `ℍ`. -/
theorem inv_eta_mdifferentiable : MDiff (fun τ : ℍ ↦ (η τ)⁻¹) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  refine DifferentiableOn.congr (fun z hz ↦
    ((differentiableAt_eta_of_mem_upperHalfPlaneSet hz).inv
      (eta_ne_zero hz)).differentiableWithinAt) fun z hz ↦ by
    simp [ofComplex_apply_of_im_pos hz]

/-- Level-one weight-$12$ invariance of `η ^ 24`: for every `γ : SL(2, ℤ)` and `τ : ℍ`,
`(η ((γ • τ : ℍ) : ℂ)) ^ 24 = denom γ τ ^ 12 * (η τ) ^ 24`. -/
theorem eta_pow_24_SL (γ : SL(2, ℤ)) (τ : ℍ) :
    (η ((γ • τ : ℍ) : ℂ)) ^ 24 = denom γ τ ^ 12 * (η τ) ^ 24 := by
  have hsl : ((CuspForm.discriminant : ℍ → ℂ) ∣[(12 : ℤ)] γ) τ =
      CuspForm.discriminant τ :=
    congrFun (CuspForm.discriminant.slash_action_eq' _ ⟨γ, rfl⟩) τ
  have h2 : (η ((γ • τ : ℍ) : ℂ)) ^ 24 * denom γ τ ^ (-12 : ℤ) = (η τ) ^ 24 := by
    simpa only [ModularForm.SL_slash_apply, CuspForm.coe_discriminant,
      ModularForm.discriminant] using hsl
  have hden0 : denom γ τ ≠ 0 := denom_ne_zero γ τ
  have hz := congrArg (denom γ τ ^ (12 : ℤ) * ·) h2
  rw [← mul_assoc, mul_comm (denom γ τ ^ (12 : ℤ)), mul_assoc, ← zpow_add₀ hden0,
    show (12 : ℤ) + -12 = 0 by norm_num, zpow_zero, mul_one,
    show denom γ τ ^ (12 : ℤ) = denom γ τ ^ 12 from zpow_ofNat _ 12] at hz
  exact hz

/-- Explicit holomorphic half-weight multiplier `s : ℍ → ℂ` for `γ : SL(2, ℤ)` satisfying
`s τ ^ 2 = (denom γ τ)⁻¹` and `D s = (-(1 / 2 : ℂ)) • (slAutomorphicDefect γ * s)`.
When `γ 1 0 ≠ 0`, `s τ = (denom γ τ) ^ (-(1 / 2 : ℂ))`; when `γ 1 0 = 0`, `s` is constant
(`1` if `γ 1 1 = 1` and `I` if `γ 1 1 = -1`). -/
def etaHalfWeightFactor (γ : SL(2, ℤ)) (τ : ℍ) : ℂ :=
  if γ 1 0 = 0 then (if γ 1 1 = 1 then 1 else I) else denom γ τ ^ (-(1 / 2 : ℂ))

/-- Function-level defining formula for `Derivative.etaHalfWeightFactor`. -/
theorem etaHalfWeightFactor_def (γ : SL(2, ℤ)) :
    etaHalfWeightFactor γ = fun τ : ℍ ↦
      if γ 1 0 = 0 then (if γ 1 1 = 1 then 1 else I) else denom γ τ ^ (-(1 / 2 : ℂ)) := by
  ext τ; rw [etaHalfWeightFactor]

/-- Pointwise evaluation of `Derivative.etaHalfWeightFactor`. -/
@[simp, grind =]
theorem etaHalfWeightFactor_apply (γ : SL(2, ℤ)) (τ : ℍ) :
    etaHalfWeightFactor γ τ =
      if γ 1 0 = 0 then (if γ 1 1 = 1 then 1 else I) else denom γ τ ^ (-(1 / 2 : ℂ)) := by
  rw [etaHalfWeightFactor]

private lemma denom_eq_linear (γ : SL(2, ℤ)) (z : ℂ) :
    denom γ z = (γ 1 0 : ℂ) * z + (γ 1 1 : ℂ) := by
  simp [denom]

private lemma denom_mem_slitPlane_of_ne_zero {γ : SL(2, ℤ)} (hc : γ 1 0 ≠ 0) {z : ℂ}
    (hz : 0 < z.im) : denom γ z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]; right
  rw [denom_eq_linear, Complex.add_im, Complex.mul_im]; simp [hc, hz.ne']

private lemma hasDerivAt_etaHalfWeightFactor (γ : SL(2, ℤ)) (τ : ℍ) :
    HasDerivAt (etaHalfWeightFactor γ ∘ ofComplex)
      ((-(1 / 2 : ℂ)) * (γ 1 0 : ℂ) / denom γ τ * etaHalfWeightFactor γ τ) (τ : ℂ) := by
  by_cases hc : γ 1 0 = 0
  · have heq : (etaHalfWeightFactor γ ∘ ofComplex) =
        fun _ : ℂ ↦ (if γ 1 1 = 1 then 1 else I) := by
      ext z; simp [etaHalfWeightFactor, hc]
    rw [heq]; simpa [hc] using hasDerivAt_const (τ : ℂ) (if γ 1 1 = 1 then (1 : ℂ) else I)
  · have hcomp : (etaHalfWeightFactor γ ∘ ofComplex) =ᶠ[𝓝 (τ : ℂ)]
        fun z : ℂ ↦ denom γ z ^ (-(1 / 2 : ℂ)) := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
      simp [etaHalfWeightFactor, hc, ofComplex_apply_of_im_pos hz]
    have hd_den : HasDerivAt (fun z : ℂ ↦ denom γ z) (γ 1 0 : ℂ) (τ : ℂ) := by
      have hd := (((hasDerivAt_id (τ : ℂ)).const_mul (γ 1 0 : ℂ)).add_const
        (γ 1 1 : ℂ)).congr_deriv (mul_one _)
      exact hd.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun z ↦ (denom_eq_linear γ z).symm)
    have hpow := (Complex.hasStrictDerivAt_cpow_const (c := -(1 / 2 : ℂ))
      (denom_mem_slitPlane_of_ne_zero hc τ.im_pos)).hasDerivAt.comp (τ : ℂ) hd_den
    refine (hpow.congr_of_eventuallyEq hcomp).congr_deriv ?_
    have hsub : denom γ τ ^ (-(1 / 2 : ℂ) - 1) =
        (denom γ τ)⁻¹ * denom γ τ ^ (-(1 / 2 : ℂ)) := by
      rw [sub_eq_add_neg, Complex.cpow_add _ _ (denom_ne_zero γ τ), Complex.cpow_neg_one]; ring
    simp only [etaHalfWeightFactor, hc, ↓reduceIte]; rw [hsub]; ring

/-- Holomorphy of `Derivative.etaHalfWeightFactor γ` on `ℍ`. -/
theorem etaHalfWeightFactor_mdifferentiable (γ : SL(2, ℤ)) : MDiff (etaHalfWeightFactor γ) := by
  rw [UpperHalfPlane.mdifferentiable_iff]
  intro z hz
  exact ((hasDerivAt_etaHalfWeightFactor γ ⟨z, hz⟩).differentiableAt).differentiableWithinAt

/-- Squaring identity `etaHalfWeightFactor γ τ ^ 2 = (denom γ τ)⁻¹` for all `γ : SL(2, ℤ)`
and `τ : ℍ`. -/
theorem etaHalfWeightFactor_sq (γ : SL(2, ℤ)) (τ : ℍ) :
    etaHalfWeightFactor γ τ ^ 2 = (denom γ τ)⁻¹ := by
  by_cases hc : γ 1 0 = 0
  · have hdet : (γ : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := γ.2
    rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
    have hden : denom γ τ = (γ 1 1 : ℂ) := by simp [ModularGroup.denom_apply, hc]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hdet with ⟨_, h1⟩ | ⟨_, h1⟩ <;>
      simp [etaHalfWeightFactor, hc, h1, hden, Complex.I_sq]
  · simp only [etaHalfWeightFactor, hc, ↓reduceIte, pow_two,
      ← Complex.cpow_add _ _ (denom_ne_zero γ τ)]
    rw [show -(1 / 2 : ℂ) + -(1 / 2 : ℂ) = -1 by norm_num, Complex.cpow_neg_one]

/-- Nonvanishing of `Derivative.etaHalfWeightFactor γ τ` on `ℍ`. -/
theorem etaHalfWeightFactor_ne_zero (γ : SL(2, ℤ)) (τ : ℍ) :
    etaHalfWeightFactor γ τ ≠ 0 := by
  intro h0
  have hsq := etaHalfWeightFactor_sq γ τ
  rw [h0, zero_pow two_ne_zero] at hsq
  exact inv_ne_zero (denom_ne_zero γ τ) hsq.symm

def etaInvMultiplier (γ : SL(2, ℤ)) : ℂ :=
  (η ((γ • UpperHalfPlane.I : ℍ) : ℂ))⁻¹ /
    (etaHalfWeightFactor γ UpperHalfPlane.I * (η UpperHalfPlane.I)⁻¹)

/-- Function-level defining formula for `Derivative.etaInvMultiplier`. -/
theorem etaInvMultiplier_def (γ : SL(2, ℤ)) :
    etaInvMultiplier γ =
      (η ((γ • UpperHalfPlane.I : ℍ) : ℂ))⁻¹ /
        (etaHalfWeightFactor γ UpperHalfPlane.I * (η UpperHalfPlane.I)⁻¹) := by
  rw [etaInvMultiplier]

private lemma etaInvQuot_pow_24 (γ : SL(2, ℤ)) (τ : ℍ) :
    ((η ((γ • τ : ℍ) : ℂ))⁻¹ /
      (etaHalfWeightFactor γ τ * (η τ)⁻¹)) ^ 24 = 1 := by
  have hs24 : etaHalfWeightFactor γ τ ^ 24 = (denom γ τ ^ 12)⁻¹ := by
    rw [show (24 : ℕ) = 2 * 12 by norm_num, pow_mul, etaHalfWeightFactor_sq, inv_pow]
  rw [div_pow, mul_pow, hs24, inv_pow, inv_pow, eta_pow_24_SL γ τ, mul_inv]
  field_simp [denom_ne_zero γ τ, eta_ne_zero τ.2]

/-- `etaInvMultiplier γ` is a $24$-th root of unity: `etaInvMultiplier γ ^ 24 = 1`. -/
theorem etaInvMultiplier_pow_24 (γ : SL(2, ℤ)) : etaInvMultiplier γ ^ 24 = 1 :=
  etaInvQuot_pow_24 γ UpperHalfPlane.I

/-- Pointwise half-weight transformation law for `η(τ)⁻¹`:
`η(γ • τ)⁻¹ = etaInvMultiplier γ * etaHalfWeightFactor γ τ * η(τ)⁻¹`. -/
theorem inv_eta_SL_smul (γ : SL(2, ℤ)) (τ : ℍ) :
    (η ((γ • τ : ℍ) : ℂ))⁻¹ =
      etaInvMultiplier γ * etaHalfWeightFactor γ τ * (η τ)⁻¹ := by
  let Q : ℍ → ℂ := fun u ↦
    (η ((γ • u : ℍ) : ℂ))⁻¹ / (etaHalfWeightFactor γ u * (η u)⁻¹)
  have hQ_mdiff : MDiff Q :=
    (inv_eta_mdifferentiable.comp (mdifferentiable_SL_smul γ)).div
      ((etaHalfWeightFactor_mdifferentiable γ).mul inv_eta_mdifferentiable)
      fun u ↦ mul_ne_zero (etaHalfWeightFactor_ne_zero γ u) (inv_ne_zero (eta_ne_zero u.2))
  have hQ_diff : DifferentiableOn ℂ (Q ∘ ofComplex) upperHalfPlaneSet :=
    UpperHalfPlane.mdifferentiable_iff.mp hQ_mdiff
  have hderiv0 : ∀ z ∈ upperHalfPlaneSet, deriv (Q ∘ ofComplex) z = 0 := by
    intro z hz
    let u : ℍ := ⟨z, hz⟩
    have hQu : HasDerivAt (Q ∘ ofComplex) (deriv (Q ∘ ofComplex) z) z :=
      ((hQ_diff z hz).differentiableAt (isOpen_upperHalfPlaneSet.mem_nhds hz)).hasDerivAt
    have hpow_const :
        (fun _ : ℂ ↦ (1 : ℂ)) =ᶠ[𝓝 z] fun w : ℂ ↦ (Q ∘ ofComplex) w ^ 24 := by
      filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
      simpa only [Function.comp_apply, ofComplex_apply_of_im_pos hw, Q] using
        (etaInvQuot_pow_24 γ ⟨w, hw⟩).symm
    have h0 := ((hQu.pow 24).congr_of_eventuallyEq hpow_const).deriv
    rw [deriv_const] at h0
    have hQne : Q u ≠ 0 := fun hq0 ↦ by
      have h1 := etaInvQuot_pow_24 γ u; change Q u ^ 24 = 1 at h1
      rw [hq0, zero_pow (by norm_num)] at h1; exact zero_ne_one h1
    have h24ne : (24 : ℂ) * ((Q ∘ ofComplex) z) ^ 23 ≠ 0 :=
      mul_ne_zero (by norm_num) (pow_ne_zero 23 (by
        simpa only [u, Function.comp_apply, ofComplex_apply_of_im_pos hz] using hQne))
    exact (mul_eq_zero.mp h0.symm).resolve_left h24ne
  have hτ : (τ : ℂ) ∈ upperHalfPlaneSet := τ.2
  have hI : (UpperHalfPlane.I : ℂ) ∈ upperHalfPlaneSet := UpperHalfPlane.I.2
  have hconst := isOpen_upperHalfPlaneSet.is_const_of_deriv_eq_zero
    (Convex.isPreconnected (convex_halfSpace_im_gt 0)) hQ_diff hderiv0 hτ hI
  have hQeq : Q τ = etaInvMultiplier γ := by
    simpa only [Q, etaInvMultiplier, Function.comp_apply, ofComplex_apply_of_im_pos τ.2,
      ofComplex_apply_of_im_pos UpperHalfPlane.I.2] using hconst
  have hden0 : etaHalfWeightFactor γ τ * (η τ)⁻¹ ≠ 0 :=
    mul_ne_zero (etaHalfWeightFactor_ne_zero γ τ) (inv_ne_zero (eta_ne_zero τ.2))
  dsimp only [Q] at hQeq
  rw [← hQeq, mul_assoc, div_mul_cancel₀ _ hden0]


#print axioms Derivative.inv_eta_SL_smul
#print axioms Derivative.etaInvMultiplier_pow_24

end
end Derivative

end

section

open Finset Filter Set PowerSeries
open scoped Topology PowerSeries.WithPiTopology BigOperators

namespace ModeFivePartitions

private noncomputable def geometricFactor (m : ℕ) : ℂ⟦X⟧ :=
  ∑' j : ℕ, X ^ (m * j)

private theorem geometricFactor_coeff {m : ℕ} (hm : 0 < m) (n : ℕ) :
    (geometricFactor m).coeff n = if m ∣ n then 1 else 0 := by
  have hs : Summable (fun j : ℕ => (X : ℂ⟦X⟧) ^ (m * j)) := by
    simp_rw [pow_mul]
    apply PowerSeries.WithPiTopology.summable_pow_of_constantCoeff_eq_zero
    rw [map_pow, constantCoeff_X, zero_pow hm.ne']
  have hx := ((PowerSeries.WithPiTopology.hasSum_iff_hasSum_coeff ℂ).mp hs.hasSum) n
  unfold geometricFactor
  rw [← hx.tsum_eq]
  simp_rw [PowerSeries.coeff_X_pow]
  by_cases h : m ∣ n
  · obtain ⟨j, rfl⟩ := h
    rw [ite_eq_left (dvd_mul_right m j), tsum_eq_single j]
    · simp
    · intro b hb
      simp only [ite_eq_right (show m * j ≠ m * b by
        exact fun hh => hb (Nat.eq_of_mul_eq_mul_left hm hh).symm)]
  · have he (j : ℕ) : n ≠ m * j := fun hj => h ⟨j,hj⟩
    simp [h, he]

private theorem geometricFactor_eval {q : ℂ} (hq : ‖q‖ < 1) {m : ℕ} (hm : 0 < m) :
    Summable (fun n => ‖(geometricFactor m).coeff n * q^n‖) ∧
      HasSum (fun n => (geometricFactor m).coeff n * q^n) (1 - q^m)⁻¹ := by
  let g := fun j : ℕ => m * j
  have hg : Function.Injective g := fun _ _ h => Nat.eq_of_mul_eq_mul_left hm h
  have hqn : ‖q ^ m‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq hm.ne'
  have hb (n : ℕ) : Function.extend g (fun j => (q ^ m) ^ j) (fun _ => 0) n =
      (geometricFactor m).coeff n * q ^ n := by
    rw [geometricFactor_coeff hm]
    by_cases hd : m ∣ n
    · obtain ⟨j,rfl⟩ := hd
      change Function.extend g (fun j => (q ^ m) ^ j) (fun _ => 0) (g j) = _
      rw [hg.extend_apply, ite_eq_left (dvd_mul_right m j), one_mul, pow_mul]
    · rw [Function.extend_apply' _ _ _ (show n ∉ Set.range g from
        fun ⟨j,hj⟩ => hd ⟨j,hj.symm⟩), ite_eq_right hd, zero_mul]
  have hbN (n : ℕ) : Function.extend g (fun j => ‖(q ^ m) ^ j‖) (fun _ => 0) n =
      ‖(geometricFactor m).coeff n * q ^ n‖ := by
    by_cases hd : m ∣ n
    · obtain ⟨j,rfl⟩ := hd
      change Function.extend g (fun j => ‖(q ^ m) ^ j‖) (fun _ => 0) (g j) = _
      rw [hg.extend_apply, ← hb (g j), hg.extend_apply]
    · have hnr : n ∉ Set.range g := fun ⟨j,hj⟩ => hd ⟨j,hj.symm⟩
      rw [Function.extend_apply' _ _ _ hnr, ← hb, Function.extend_apply' _ _ _ hnr, norm_zero]
  have hs := summable_norm_geometric_of_norm_lt_one hqn
  have he := hasSum_geometric_of_norm_lt_one hqn
  exact ⟨((hasSum_extend_zero hg).2 hs.hasSum).summable.congr hbN,
    ((hasSum_extend_zero hg).2 he).congr_fun (fun n => (hb n).symm)⟩

private theorem analytic_coeff_mul {q a b : ℂ} {A B : ℂ⟦X⟧}
    (hAn : Summable (fun n => ‖A.coeff n * q ^ n‖))
    (hBn : Summable (fun n => ‖B.coeff n * q ^ n‖))
    (hA : HasSum (fun n => A.coeff n * q ^ n) a)
    (hB : HasSum (fun n => B.coeff n * q ^ n) b) :
    Summable (fun n => ‖(A * B).coeff n * q ^ n‖) ∧
      HasSum (fun n => (A * B).coeff n * q ^ n) (a * b) := by
  have h (n : ℕ) : (∑ kl ∈ Finset.antidiagonal n,
      (A.coeff kl.1 * q ^ kl.1) * (B.coeff kl.2 * q ^ kl.2)) =
      (A * B).coeff n * q ^ n := by
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro kl hk
    rw [← Finset.mem_antidiagonal.mp hk, pow_add]
    ring
  have hn := (summable_norm_sum_mul_antidiagonal_of_summable_norm hAn hBn).congr
    (fun n => congrArg norm (h n))
  refine ⟨hn, ?_⟩
  convert hn.of_norm.hasSum using 1
  rw [← hA.tsum_eq, ← hB.tsum_eq, tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hAn hBn]
  exact tsum_congr h

private noncomputable def restrictedCount (N n : ℕ) : ℕ :=
  (Nat.Partition.restricted n (fun m => m ≤ N)).card

private theorem restrictedCount_le (N n : ℕ) :
    restrictedCount N n ≤ Fintype.card (Nat.Partition n) := Finset.card_le_univ _

private theorem restrictedCount_eq {N n : ℕ} (h : n ≤ N) :
    restrictedCount N n = Fintype.card (Nat.Partition n) := by
  unfold restrictedCount Nat.Partition.restricted
  rw [Finset.filter_true_of_mem]
  · exact Finset.card_univ
  · intro p _ i hi
    exact (Nat.Partition.le_of_mem_parts hi).trans h

private theorem restrictedCount_prod_series (N : ℕ) :
    (PowerSeries.mk fun n => (restrictedCount N n : ℂ)) =
      ∏ i ∈ Finset.range N, geometricFactor (i + 1) := by
  unfold restrictedCount
  rw [Nat.Partition.powerSeriesMk_card_restricted_eq_tprod]
  rw [tprod_eq_prod (s := Finset.range N)]
  · apply Finset.prod_congr rfl
    intro i hi
    rw [ite_eq_left (Nat.succ_le_of_lt (Finset.mem_range.mp hi))]
    rfl
  · intro i hi
    rw [ite_eq_right (by simpa only [Finset.mem_range, Nat.succ_le_iff] using hi)]

private theorem finite_euler_eval {q : ℂ} (hq : ‖q‖ < 1) (N : ℕ) :
    Summable (fun n => ‖(restrictedCount N n : ℂ) * q ^ n‖) ∧
      HasSum (fun n => (restrictedCount N n : ℂ) * q ^ n)
        (∏ i ∈ Finset.range N, (1 - q ^ (i+1))⁻¹) := by
  suffices hh : Summable (fun n =>
      ‖(∏ i ∈ Finset.range N, geometricFactor (i + 1)).coeff n * q ^ n‖) ∧
      HasSum (fun n => (∏ i ∈ Finset.range N, geometricFactor (i + 1)).coeff n * q ^ n)
        (∏ i ∈ Finset.range N, (1 - q ^ (i+1))⁻¹) by
    simpa only [← restrictedCount_prod_series, PowerSeries.coeff_mk] using hh
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty, PowerSeries.coeff_one]
    have h : HasSum (fun n : ℕ => if n = 0 then (1 : ℂ) else 0) 1 := hasSum_ite_eq 0 1
    have h' : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 := hasSum_ite_eq 0 1
    have he (n : ℕ) : ((if n = 0 then (1 : ℂ) else 0) * q ^ n) =
        if n = 0 then 1 else 0 := by
      by_cases hn : n = 0
      · simp [hn]
      · simp [hn]
    exact ⟨h'.summable.congr (fun n => by rw [he]; split_ifs <;> simp),
      h.congr_fun (fun n => he n)⟩
  | succ N ih =>
    have hg := geometricFactor_eval hq (Nat.succ_pos N)
    simp only [Finset.prod_range_succ]
    exact analytic_coeff_mul ih.1 hg.1 ih.2 hg.2

private theorem euler_hasProd {q : ℂ} (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => (1 - q ^ (n + 1))⁻¹) (∏' n : ℕ, (1 - q ^ (n + 1))⁻¹) := by
  have hne : ∏' n : ℕ, (1 - q ^ (n + 1)) ≠ 0 := by
    have hN : Summable (fun n : ℕ => ‖-(q ^ (n + 1))‖) := by
      simp only [norm_neg, norm_pow]
      exact (summable_nat_add_iff 1).mpr (summable_geometric_of_lt_one (norm_nonneg _) hq)
    have hF (n : ℕ) : 1 + -(q ^ (n + 1)) ≠ 0 := by
      rw [← sub_eq_add_neg]
      apply sub_ne_zero.mpr
      intro heq
      have hlt : ‖q ^ (n + 1)‖ < 1 := by
        rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) hq (Nat.succ_ne_zero n)
      rw [← heq, norm_one] at hlt
      exact (lt_irrefl _) hlt
    simpa only [← sub_eq_add_neg] using tprod_one_add_ne_zero_of_summable hF hN
  exact ((ModularForm.multipliable_one_sub_pow hq).hasProd.inv₀ hne).multipliable.hasProd

theorem summable_partitionCard_mul_pow {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ) * r ^ n) := by
  have hq : ‖(r : ℂ)‖ < 1 := by simpa [Complex.norm_real, Real.norm_of_nonneg hr0] using hr1
  let P : ℕ → ℂ := fun N => ∏ i ∈ Finset.range N, (1 - (r : ℂ) ^ (i+1))⁻¹
  have hP := (euler_hasProd hq).tendsto_prod_nat
  have hb := Metric.isBounded_range_of_tendsto P hP
  obtain ⟨C,hC⟩ := (isBounded_iff_forall_norm_le.mp hb)
  apply summable_of_sum_range_le (c := C) (fun _ => by positivity)
  intro N
  have h := (finite_euler_eval hq N).2
  have hR : HasSum (fun n : ℕ => (restrictedCount N n : ℝ) * r ^ n) (P N).re := by
    have hh := Complex.reCLM.hasSum h
    simpa only [P, Complex.reCLM_apply, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re] using hh
  have hsum := hR.summable.sum_le_tsum (Finset.range N) (fun _ _ => by positivity)
  rw [hR.tsum_eq] at hsum
  refine le_trans ?_ (le_trans (Complex.re_le_norm _) (hC _ ⟨N,rfl⟩))
  convert hsum using 1
  apply Finset.sum_congr rfl
  intro n hn
  rw [restrictedCount_eq (Finset.mem_range.mp hn).le]

theorem partitionEuler_hasSum {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ => (Fintype.card (Nat.Partition n) : ℂ) * q ^ n)
      (∏' i : ℕ, (1 - q ^ (i + 1))⁻¹) := by
  let f := fun N n : ℕ => (restrictedCount N n : ℂ) * q ^ n
  let g := fun n : ℕ => (Fintype.card (Nat.Partition n) : ℂ) * q ^ n
  let b := fun n : ℕ => (Fintype.card (Nat.Partition n) : ℝ) * ‖q‖ ^ n
  have hB : Summable b := summable_partitionCard_mul_pow (norm_nonneg _) hq
  have hG : Summable g := (hB.congr (fun n => by simp [b,g,norm_pow])).of_norm
  have ht : Tendsto (fun N : ℕ => ∑' n, f N n) atTop (𝓝 (∑' n, g n)) := by
    apply tendsto_tsum_of_dominated_convergence hB
    · intro n
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop n] with N hN
      simp [f,g,restrictedCount_eq hN]
    · exact Eventually.of_forall fun N n => by
        simp only [f,b,norm_mul,Complex.norm_natCast,norm_pow]
        gcongr
        exact restrictedCount_le _ _
  have hprod : Tendsto (fun N : ℕ => ∑' n, f N n) atTop
      (𝓝 (∏' i : ℕ, (1 - q ^ (i + 1))⁻¹)) := by
    simpa only [f, (fun N => (finite_euler_eval hq N).2.tsum_eq)] using (euler_hasProd hq).tendsto_prod_nat
  simpa only [tendsto_nhds_unique ht hprod] using hG.hasSum

#print axioms summable_partitionCard_mul_pow
#print axioms partitionEuler_hasSum

end ModeFivePartitions

end

section

namespace ModeFivePartitions

theorem partition_power_series_abs_summable {C : ℝ} (hC : 0 < C) :
    Summable (fun m : ℕ => (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-C * m)) := by
  refine (summable_partitionCard_mul_pow (Real.exp_pos (-C)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hC))).congr fun m => ?_
  rw [← Real.exp_nat_mul]
  congr 2
  ring

/-- The complex Euler series using the Mathlib cardinality for ordinary partitions. -/
theorem partition_hasSum_eta {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun m : ℕ => (Fintype.card (Nat.Partition m) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * z) ^ m)
      (Complex.exp (2 * Real.pi * Complex.I * z / 24) / ModularForm.eta z) := by
  let q := Complex.exp (2 * Real.pi * Complex.I * z)
  have hre : (2 * Real.pi * Complex.I * z).re = -(2 * Real.pi * z.im) := by
    simp [Complex.mul_re, Complex.mul_im]
  have hq : ‖q‖ < 1 := by
    rw [show ‖q‖ = Real.exp (-(2 * Real.pi * z.im)) by
      dsimp [q]; rw [Complex.norm_exp, hre], Real.exp_lt_one_iff]
    exact neg_neg_of_pos (mul_pos (by positivity) hz)
  have hs := partitionEuler_hasSum hq
  have hp : (∏' k : ℕ, (1 - q ^ (k + 1))) ≠ 0 := by
    simp only [q, ← ModularForm.eta_q_eq_pow]
    exact ModularForm.eta_tprod_ne_zero hz
  rw [(ModularForm.multipliable_one_sub_pow hq).tprod_inv₀ hp] at hs
  have he : ModularForm.eta z = Complex.exp (2 * Real.pi * Complex.I * z / 24) *
      ∏' k : ℕ, (1 - q ^ (k + 1)) := by
    rw [ModularForm.eta, Function.Periodic.qParam]
    simp only [q, ModularForm.eta_q_eq_pow]
    congr 2
  rw [he, div_eq_mul_inv, mul_inv_rev]
  have hn := Complex.exp_ne_zero (2 * Real.pi * Complex.I * z / 24)
  rw [show Complex.exp (2 * Real.pi * Complex.I * z / 24) *
        ((∏' k : ℕ, (1 - q ^ (k + 1)))⁻¹ *
          (Complex.exp (2 * Real.pi * Complex.I * z / 24))⁻¹) =
      (∏' k : ℕ, (1 - q ^ (k + 1)))⁻¹ by
        rw [← mul_left_comm _ (Complex.exp _), mul_inv_cancel₀ hn, mul_one]]
  exact hs

#print axioms partition_power_series_abs_summable
#print axioms partition_hasSum_eta

end ModeFivePartitions

end

section

open MeasureTheory Set
open scoped Interval

namespace ModeFivePartitions

/-- The holomorphic integrand extracting the n-th partition number. -/
noncomputable def partitionContourIntegrand (n : ℕ) (z : ℂ) : ℂ :=
  Complex.exp (-(2 * Real.pi * Complex.I) * ((n : ℂ) - 1 / 24) * z) / ModularForm.eta z

theorem differentiableOn_partitionContourIntegrand (n : ℕ) :
    DifferentiableOn ℂ (partitionContourIntegrand n) {z : ℂ | 0 < z.im} := by
  intro z hz
  have hnum : DifferentiableAt ℂ
      (fun z : ℂ => Complex.exp (-(2 * Real.pi * Complex.I) * ((n : ℂ) - 1 / 24) * z)) z :=
    by fun_prop
  exact (hnum.div (ModularForm.differentiableAt_eta_of_mem_upperHalfPlaneSet hz)
    (ModularForm.eta_ne_zero hz)).differentiableWithinAt

private noncomputable def partitionMode (n m : ℕ) (z : ℂ) : ℂ :=
  (Fintype.card (Nat.Partition m) : ℂ) *
    Complex.exp ((2 * Real.pi * Complex.I) * ((m : ℂ) - n) * z)

private theorem partitionContour_hasSum (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    HasSum (fun m : ℕ => partitionMode n m z) (partitionContourIntegrand n z) := by
  let X : ℂ := -(2 * Real.pi * Complex.I) * n * z
  have hp := (partition_hasSum_eta hz).mul_left (Complex.exp X)
  convert hp using 1
  · funext m
    unfold partitionMode
    rw [← Complex.exp_nat_mul]
    rw [mul_left_comm (Complex.exp X), ← Complex.exp_add]
    congr 2
    dsimp [X]
    ring
  · unfold partitionContourIntegrand
    rw [← mul_div_assoc, ← Complex.exp_add]
    congr 2
    dsimp [X]
    ring

private theorem partitionMode_norm (n m : ℕ) (z : ℂ) :
    ‖partitionMode n m z‖ =
      (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-(2 * Real.pi * z.im) * (m - (n : ℝ))) := by
  rw [partitionMode, norm_mul, Complex.norm_natCast, Complex.norm_exp]
  congr 2
  simp [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im]
  ring

private theorem partitionMode_horizontal_integral (n m : ℕ) (z : ℂ) :
    (∫ t in (0 : ℝ)..1, partitionMode n m (z + (t : ℂ))) =
      if m = n then (Fintype.card (Nat.Partition n) : ℂ) else 0 := by
  by_cases h : m = n
  · subst m
    simp [partitionMode]
  · let w : ℂ := 2 * Real.pi * Complex.I * ((m : ℂ) - n)
    have hw : w ≠ 0 := by
      dsimp [w]
      exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (sub_ne_zero.mpr (by exact_mod_cast h))
    have hexp : Complex.exp w = 1 := by
      have he := Complex.exp_int_mul_two_pi_mul_I ((m : ℤ) - (n : ℤ))
      convert he using 2
      push_cast
      dsimp [w]
      ring
    have hF (t : ℝ) : partitionMode n m (z + (t : ℂ)) =
        ((Fintype.card (Nat.Partition m) : ℂ) * Complex.exp (w * z)) * Complex.exp (w * t) := by
      simp only [partitionMode, w]
      rw [mul_add, Complex.exp_add, ← mul_assoc]
    simp_rw [hF]
    rw [intervalIntegral.integral_const_mul, integral_exp_mul_complex hw, ite_eq_right h]
    simp [hexp]

/-- The Fourier coefficient integral is independent of the height and starting point. -/
theorem partition_horizontal_integral (n : ℕ) {z : ℂ} (hz : 0 < z.im) :
    (∫ t in (0 : ℝ)..1, partitionContourIntegrand n (z + (t : ℂ))) =
      (Fintype.card (Nat.Partition n) : ℂ) := by
  let C : ℝ := 2 * Real.pi * z.im
  have hC : 0 < C := by dsimp [C]; positivity
  let bound : ℕ → ℝ → ℝ := fun m _ =>
    ((Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-C * m)) * Real.exp (C * n)
  let F : ℕ → ℝ → ℂ := fun m t => partitionMode n m (z + (t : ℂ))
  have hB (t : ℝ) : Summable (fun m => bound m t) :=
    (partition_power_series_abs_summable hC).mul_right _
  have hF (m : ℕ) : Continuous (F m) := by dsimp [F, partitionMode]; fun_prop
  have hNorm (m : ℕ) (t : ℝ) : ‖F m t‖ = bound m t := by
    dsimp only [F]
    rw [partitionMode_norm, Complex.add_im, Complex.ofReal_im, add_zero]
    change (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-C * (m - (n : ℝ))) = _
    rw [show -C * (m - (n : ℝ)) = -C * m + C * n by ring, Real.exp_add]
    simp [bound, mul_assoc]
  have hI : IntervalIntegrable (fun t => ∑' m, bound m t) volume 0 1 := by
    change IntervalIntegrable (fun _ : ℝ => ∑' m, bound m 0) volume 0 1
    exact intervalIntegrable_const
  have hterm (t : ℝ) : HasSum (fun m => F m t) (partitionContourIntegrand n (z + (t : ℂ))) :=
    partitionContour_hasSum n (by simpa only [Complex.add_im, Complex.ofReal_im, add_zero] using hz)
  have hsum := intervalIntegral.hasSum_integral_of_dominated_convergence
    (F := F) bound (fun m => (hF m).aestronglyMeasurable)
    (fun m => ae_of_all _ fun t _ => (hNorm m t).le)
    (ae_of_all _ fun t _ => hB t) hI (ae_of_all _ fun t _ => hterm t)
  have hs0 : HasSum (fun m : ℕ => if m = n then (Fintype.card (Nat.Partition n) : ℂ) else 0)
      (Fintype.card (Nat.Partition n) : ℂ) := hasSum_ite_eq _ _
  exact hsum.unique (hs0.congr_fun fun m => partitionMode_horizontal_integral n m z)

#print axioms differentiableOn_partitionContourIntegrand
#print axioms partition_horizontal_integral

end ModeFivePartitions

end

section

open Complex
open UpperHalfPlane hiding I
open scoped MatrixGroups

namespace ModeFivePartitions

/-- Bézout data for a reduced cusp, with positive denominator. -/
structure FordCusp where
  a : ℕ
  c : ℕ
  c_pos : 0 < c
  α : ℤ
  β : ℤ
  bezout : (a : ℤ) * α + (c : ℤ) * β = 1

def FordCusp.ofCoprime (a c : ℕ) (hc : 0 < c) (h : Nat.Coprime a c) : FordCusp :=
  ⟨a, c, hc, (if a = 0 then 0 else Nat.gcdA a c), (if a = 0 then 1 else Nat.gcdB a c), by
    by_cases ha : a = 0
    · subst a
      have hc1 : c = 1 := by simpa using h
      simp [hc1]
    · simpa only [ite_eq_right ha, h.gcd_eq_one, Nat.cast_one] using (Nat.gcd_eq_gcd_ab a c).symm⟩

def FordCusp.zero : FordCusp := ⟨0, 1, by decide, 0, 1, by norm_num⟩

def FordCusp.matrix (s : FordCusp) : SL(2, ℤ) :=
  ⟨!![-s.α, -s.β; (s.c : ℤ), -(s.a : ℤ)], by
    rw [Matrix.det_fin_two]
    change (-s.α) * (-(s.a : ℤ)) - (-s.β) * (s.c : ℤ) = 1
    linear_combination s.bezout⟩

@[simp] theorem FordCusp.matrix00 (s : FordCusp) : s.matrix 0 0 = -s.α := rfl
@[simp] theorem FordCusp.matrix01 (s : FordCusp) : s.matrix 0 1 = -s.β := rfl
@[simp] theorem FordCusp.matrix10 (s : FordCusp) : s.matrix 1 0 = (s.c : ℤ) := rfl
@[simp] theorem FordCusp.matrix11 (s : FordCusp) : s.matrix 1 1 = -(s.a : ℤ) := rfl

@[simp] theorem FordCusp.matrix_zero : FordCusp.zero.matrix = ModularGroup.S := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

noncomputable def FordCusp.point (s : FordCusp) (y : ℝ) : ℍ :=
  ⟨inverseFordArc s.a s.c y, inverseFordArc_im_pos (by exact_mod_cast s.c_pos) y⟩

noncomputable def FordCusp.transformedLine (s : FordCusp) (y : ℝ) : ℂ :=
  -(s.α : ℂ) / s.c + Complex.I * laplaceLine y

private theorem cusp_laplace_ne_zero (y : ℝ) : laplaceLine y ≠ 0 := by
  intro he
  have hh := congrArg Complex.re he
  simp at hh

theorem FordCusp.coe_denominator (s : FordCusp) (y : ℝ) :
    (s.c : ℂ) * (s.point y : ℂ) - s.a = Complex.I / ((s.c : ℂ) * laplaceLine y) := by
  have hc : (s.c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.c_pos.ne'
  change (s.c : ℂ) * inverseFordArc s.a s.c y - s.a = _
  rw [inverseFordArc]
  push_cast
  field_simp [hc, cusp_laplace_ne_zero y]
  ring

theorem FordCusp.coe_smul_point (s : FordCusp) (y : ℝ) :
    ((s.matrix • s.point y : ℍ) : ℂ) = s.transformedLine y := by
  have hc : (s.c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.c_pos.ne'
  have hb : (s.a : ℂ) * (s.α : ℂ) + (s.c : ℂ) * (s.β : ℂ) = 1 := by
    exact_mod_cast s.bezout
  rw [UpperHalfPlane.coe_specialLinearGroup_apply]
  simp only [FordCusp.matrix00, FordCusp.matrix01, FordCusp.matrix10, FordCusp.matrix11]
  change ((-(s.α : ℂ)) * (s.point y : ℂ) + -(s.β : ℂ)) /
    ((s.c : ℂ) * (s.point y : ℂ) + -(s.a : ℂ)) = _
  rw [← sub_eq_add_neg, ← sub_eq_add_neg, s.coe_denominator]
  have hn : Complex.I / ((s.c : ℂ) * laplaceLine y) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (mul_ne_zero hc (cusp_laplace_ne_zero y))
  apply (div_eq_iff hn).mpr
  have hcross : (-(s.α : ℂ)) * (s.point y : ℂ) - (s.β : ℂ) =
      (-(s.α : ℂ) * ((s.c : ℂ) * (s.point y : ℂ) - (s.a : ℂ)) - 1) / (s.c : ℂ) := by
    apply (eq_div_iff hc).mpr
    linear_combination -hb
  rw [hcross, s.coe_denominator, FordCusp.transformedLine, add_mul]
  have hI : Complex.I * laplaceLine y * (Complex.I / ((s.c : ℂ) * laplaceLine y)) =
      -(1 / (s.c : ℂ)) := by
    field_simp [hc, cusp_laplace_ne_zero y]
    exact Complex.I_sq
  rw [hI]
  ring

private theorem mul_cpow_I_right_half {z : ℂ} (h : 0 < z.re) (t : ℂ) :
    (Complex.I * z) ^ t = Complex.I ^ t * z ^ t := by
  apply Complex.mul_cpow _ t
  have harg := abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl h))
  rw [Complex.arg_I]
  exact ⟨by linarith only [harg.1, Real.pi_pos], by linarith only [harg.2]⟩

private theorem ofReal_mul_cpow_right_half {r : ℝ} (hr : 0 < r) {z : ℂ}
    (hz : 0 < z.re) (t : ℂ) : ((r : ℂ) * (Complex.I * z)) ^ t =
    (r : ℂ) ^ t * (Complex.I ^ t * z ^ t) := by
  rw [← mul_cpow_I_right_half hz]
  apply Complex.mul_cpow _ t
  rw [Complex.arg_ofReal_of_nonneg hr.le, zero_add]
  exact ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

private theorem cusp_multiplier_norm (γ : SL(2, ℤ)) :
    ‖Derivative.etaInvMultiplier γ‖ = 1 := by
  have h := congrArg norm (Derivative.etaInvMultiplier_pow_24 γ)
  rw [norm_pow, norm_one] at h
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by decide)).mp h

/-- The unit phase of the transformed integrand at a Ford cusp. -/
noncomputable def FordCusp.phase (s : FordCusp) (n : ℕ) : ℂ :=
  (Derivative.etaInvMultiplier s.matrix)⁻¹ * Complex.I ^ (1 / 2 : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I *
      (((s.α : ℂ) / 24 - ((n : ℂ) - 1 / 24) * (s.a : ℂ)) / (s.c : ℂ)))

theorem FordCusp.norm_phase (s : FordCusp) (n : ℕ) : ‖s.phase n‖ = 1 := by
  have hI : ‖Complex.I ^ (1 / 2 : ℂ)‖ = 1 := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      Complex.norm_cpow_real, Complex.norm_I, Real.one_rpow]
  have hexre :
      (2 * Real.pi * Complex.I *
        (((s.α : ℂ) / 24 - ((n : ℂ) - 1 / 24) * (s.a : ℂ)) / (s.c : ℂ))).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im, Complex.sub_re, Complex.sub_im]
  rw [FordCusp.phase, norm_mul, norm_mul, norm_inv, cusp_multiplier_norm, hI,
    Complex.norm_exp, hexre, Real.exp_zero, inv_one, one_mul, one_mul]

theorem FordCusp.phase_zero (n : ℕ) : FordCusp.zero.phase n = 1 := by
  have hs : ModularGroup.S • UpperHalfPlane.I = UpperHalfPlane.I := by
    rw [UpperHalfPlane.modular_S_smul]
    apply UpperHalfPlane.ext
    change (-Complex.I)⁻¹ = Complex.I
    simp
  have hFactor :
      Derivative.etaHalfWeightFactor ModularGroup.S UpperHalfPlane.I =
        (Complex.I ^ (1 / 2 : ℂ))⁻¹ := by
    rw [Derivative.etaHalfWeightFactor_apply, Complex.cpow_neg]
    simp [UpperHalfPlane.denom]
  have hη : (ModularForm.eta (UpperHalfPlane.I : ℂ))⁻¹ ≠ 0 :=
    inv_ne_zero (ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos)
  have hmod := Derivative.inv_eta_SL_smul ModularGroup.S UpperHalfPlane.I
  rw [hs, hFactor] at hmod
  have hunit := (mul_right_cancel₀ hη) (show
      Derivative.etaInvMultiplier ModularGroup.S * (Complex.I ^ (1 / 2 : ℂ))⁻¹ *
        (ModularForm.eta (UpperHalfPlane.I : ℂ))⁻¹ =
      1 * (ModularForm.eta (UpperHalfPlane.I : ℂ))⁻¹ by simpa only [one_mul] using hmod.symm)
  have hunit' := congrArg Inv.inv hunit
  rw [mul_inv_rev, inv_inv, inv_one, mul_comm] at hunit'
  rw [FordCusp.phase, FordCusp.matrix_zero]
  simpa only [FordCusp.zero, Int.cast_zero, Nat.cast_zero,
    Nat.cast_one, div_one, zero_div, mul_zero, sub_zero, Complex.exp_zero, mul_one] using hunit'

#print axioms FordCusp.coe_smul_point
#print axioms FordCusp.norm_phase
#print axioms FordCusp.phase_zero


private theorem FordCusp.halfWeight (s : FordCusp) (y : ℝ) :
    Derivative.etaHalfWeightFactor s.matrix (s.point y) =
      ((Complex.I / ((s.c : ℂ) * laplaceLine y)) ^ (1 / 2 : ℂ))⁻¹ := by
  have hc : (s.c : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr s.c_pos.ne'
  rw [Derivative.etaHalfWeightFactor_apply, s.matrix10, ite_eq_right hc, Complex.cpow_neg]
  congr 2
  change (s.c : ℂ) * (s.point y : ℂ) + -(s.a : ℂ) = _
  rw [← sub_eq_add_neg, s.coe_denominator]

private theorem cusp_v_pos (y : ℝ) : 0 < (1 / laplaceLine y).re := by
  rw [one_div, Complex.inv_re, laplaceLine_re]
  exact div_pos one_pos (Complex.normSq_pos.mpr (cusp_laplace_ne_zero y))

private theorem FordCusp.root_jacobian (s : FordCusp) (y : ℝ) :
    (Complex.I / ((s.c : ℂ) * laplaceLine y)) ^ (1 / 2 : ℂ) *
        (1 / ((s.c : ℂ) ^ 2 * laplaceLine y ^ 2)) =
      Complex.ofReal ((s.c : ℝ) ^ (-(5 / 2 : ℝ))) *
        Complex.I ^ (1 / 2 : ℂ) * (1 / laplaceLine y) ^ (5 / 2 : ℂ) := by
  let V := 1 / laplaceLine y
  have hv : V ≠ 0 := div_ne_zero one_ne_zero (cusp_laplace_ne_zero y)
  have hc : (s.c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr s.c_pos.ne'
  have hcr : 0 < (s.c : ℝ) := by exact_mod_cast s.c_pos
  have heq : Complex.I / ((s.c : ℂ) * laplaceLine y) =
      (((s.c : ℝ)⁻¹ : ℝ) : ℂ) * (Complex.I * V) := by
    push_cast
    dsimp [V]
    field_simp
  have hJ : 1 / ((s.c : ℂ) ^ 2 * laplaceLine y ^ 2) = (s.c : ℂ)⁻¹ ^ 2 * V ^ 2 := by
    dsimp [V]
    rw [one_div, one_div, mul_inv_rev, inv_pow, inv_pow, mul_comm]
  have hcscale : (((s.c : ℝ)⁻¹ : ℝ) : ℂ) ^ (1 / 2 : ℂ) * (s.c : ℂ)⁻¹ ^ 2 =
      Complex.ofReal ((s.c : ℝ) ^ (-(5 / 2 : ℝ))) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, ← Complex.ofReal_cpow
      (inv_nonneg_of_nonneg hcr.le)]
    change _ * (((s.c : ℝ) : ℂ)⁻¹ ^ (2 : ℕ)) = _
    rw [← Complex.ofReal_inv, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      ← Real.rpow_two, ← Real.rpow_add (inv_pos.mpr hcr), Real.inv_rpow hcr.le,
      ← Real.rpow_neg hcr.le]
    norm_num
  have hvscale : V ^ (1 / 2 : ℂ) * V ^ (2 : ℕ) = V ^ (5 / 2 : ℂ) := by
    rw [← Complex.cpow_natCast V 2, ← Complex.cpow_add _ _ hv]
    congr 1
    norm_num
  rw [heq, ofReal_mul_cpow_right_half (inv_pos.mpr hcr) (cusp_v_pos y), hJ]
  linear_combination (Complex.I ^ (1 / 2 : ℂ) * V ^ (1 / 2 : ℂ) * V ^ (2 : ℕ)) * hcscale +
    (Complex.ofReal ((s.c : ℝ) ^ (-(5 / 2 : ℝ))) * Complex.I ^ (1 / 2 : ℂ)) * hvscale

@[simp] theorem FordCusp.transformedLine_im (s : FordCusp) (y : ℝ) :
    (s.transformedLine y).im = 1 := by
  simp [FordCusp.transformedLine, Complex.add_im, Complex.div_im, Complex.mul_im]

noncomputable def FordCusp.qSeries (s : FordCusp) (y : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * s.transformedLine y / 24) /
    ModularForm.eta (s.transformedLine y)

noncomputable def FordCusp.qCoefficient (s : FordCusp) (m : ℕ) : ℂ :=
  (Fintype.card (Nat.Partition m) : ℂ) *
    Complex.exp (2 * Real.pi * Complex.I * (-(s.α : ℂ) / s.c) * m)

theorem FordCusp.qSeries_hasSum (s : FordCusp) (y : ℝ) :
    HasSum (fun m : ℕ => s.qCoefficient m *
      Complex.exp ((-(2 * Real.pi * m) : ℝ) * laplaceLine y)) (s.qSeries y) := by
  have hp := partition_hasSum_eta (z := s.transformedLine y) (by simp)
  refine hp.congr_fun fun m => ?_
  rw [FordCusp.qCoefficient, mul_assoc, ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  rw [FordCusp.transformedLine]
  linear_combination -(2 * (Real.pi : ℂ) * laplaceLine y * m) * Complex.I_sq

private theorem FordCusp.norm_qCoefficient (s : FordCusp) (m : ℕ) :
    ‖s.qCoefficient m‖ = (Fintype.card (Nat.Partition m) : ℝ) := by
  rw [FordCusp.qCoefficient, norm_mul, Complex.norm_natCast, Complex.norm_exp]
  have hz : (2 * Real.pi * Complex.I * (-(s.α : ℂ) / s.c) * (m : ℂ)).re = 0 := by
    simp [Complex.mul_re, Complex.mul_im, Complex.div_re, Complex.div_im]
  rw [hz, Real.exp_zero, mul_one]

private theorem FordCusp.qCoefficient_zero (s : FordCusp) : s.qCoefficient 0 = 1 := by
  simp [FordCusp.qCoefficient, Fintype.card_unique]

noncomputable def FordCusp.frequency (s : FordCusp) (n : ℕ) : ℝ :=
  2 * Real.pi * ((n : ℝ) - 1 / 24) / (s.c : ℝ) ^ 2

noncomputable def FordCusp.integrand (s : FordCusp) (n : ℕ) (y : ℝ) : ℂ :=
  partitionContourIntegrand n (s.point y) * (1 / ((s.c : ℂ) ^ 2 * laplaceLine y ^ 2))

private theorem FordCusp.integrand_transform (s : FordCusp) (n : ℕ) (y : ℝ) :
    s.integrand n y =
      (s.phase n * Complex.ofReal ((s.c : ℝ) ^ (-(5 / 2 : ℝ)))) *
        (Complex.exp ((Real.pi / 12 : ℝ) * laplaceLine y) *
        (1 / laplaceLine y) ^ (5 / 2 : ℂ) *
        Complex.exp ((s.frequency n : ℂ) * (1 / laplaceLine y)) * s.qSeries y) := by
  let M := Derivative.etaInvMultiplier s.matrix
  let R := (Complex.I / ((s.c : ℂ) * laplaceLine y)) ^ (1 / 2 : ℂ)
  have hM : M ≠ 0 := by
    intro he
    have hm : ‖M‖ = 1 := cusp_multiplier_norm s.matrix
    simp [he] at hm
  have hR : R ≠ 0 := by
    dsimp [R]
    apply Complex.cpow_ne_zero_iff.mpr
    exact Or.inl (div_ne_zero Complex.I_ne_zero (mul_ne_zero
      (Nat.cast_ne_zero.mpr s.c_pos.ne') (cusp_laplace_ne_zero y)))
  have hmod := Derivative.inv_eta_SL_smul s.matrix (s.point y)
  rw [s.halfWeight, s.coe_smul_point] at hmod
  have hsolve : (ModularForm.eta (s.point y : ℂ))⁻¹ =
      M⁻¹ * R * (ModularForm.eta (s.transformedLine y))⁻¹ := by
    rw [hmod]
    change _ = M⁻¹ * R * (M * R⁻¹ * _)
    rw [← mul_assoc, show M⁻¹ * R * (M * R⁻¹) = (M⁻¹ * M) * (R⁻¹ * R) by ring,
      inv_mul_cancel₀ hM, inv_mul_cancel₀ hR, one_mul, one_mul]
  have hE :
      Complex.exp (-(2 * Real.pi * Complex.I) * ((n : ℂ) - 1 / 24) * (s.point y : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I *
        (((s.α : ℂ) / 24 - ((n : ℂ) - 1 / 24) * (s.a : ℂ)) / (s.c : ℂ))) *
      Complex.exp ((Real.pi / 12 : ℝ) * laplaceLine y) *
      Complex.exp ((s.frequency n : ℂ) * (1 / laplaceLine y)) *
      Complex.exp (2 * Real.pi * Complex.I * s.transformedLine y / 24) := by
    rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    simp only [FordCusp.point, inverseFordArc, FordCusp.transformedLine, FordCusp.frequency]
    push_cast
    linear_combination -((Real.pi : ℂ) * ((n : ℂ) - 1 / 24) * 2 /
      ((s.c : ℂ) ^ 2 * laplaceLine y) + (Real.pi : ℂ) * laplaceLine y / 12) * Complex.I_sq
  rw [FordCusp.integrand, partitionContourIntegrand, div_eq_mul_inv, hsolve, hE,
    FordCusp.phase, FordCusp.qSeries, div_eq_mul_inv]
  let J : ℂ := 1 / ((s.c : ℂ) ^ 2 * laplaceLine y ^ 2)
  have hj := s.root_jacobian y
  change R * J = _ at hj
  change _ * J = _
  let P := Complex.exp (2 * Real.pi * Complex.I *
    (((s.α : ℂ) / 24 - ((n : ℂ) - 1 / 24) * (s.a : ℂ)) / (s.c : ℂ)))
  let B := Complex.exp ((Real.pi / 12 : ℝ) * laplaceLine y)
  let A := Complex.exp ((s.frequency n : ℂ) * (1 / laplaceLine y))
  let E := Complex.exp (2 * Real.pi * Complex.I * s.transformedLine y / 24)
  let H := (ModularForm.eta (s.transformedLine y))⁻¹
  let D := Complex.ofReal ((s.c : ℝ) ^ (-(5 / 2 : ℝ)))
  let L := Complex.I ^ (1 / 2 : ℂ)
  let V := (1 / laplaceLine y) ^ (5 / 2 : ℂ)
  change P * B * A * E * (M⁻¹ * R * H) * J =
    (M⁻¹ * L * P * D) * (B * V * A * (E * H))
  change R * J = D * L * V at hj
  calc
    _ = (P * B * A * E * M⁻¹ * H) * (R * J) := by ring
    _ = _ := by rw [hj]; ring

theorem FordCusp.integral_eq_main (s : FordCusp) {n : ℕ} (hn : 1 ≤ n) :
    (∫ y : ℝ, s.integrand n y) =
      s.phase n *
        ((1 / (4 * Real.sqrt 3 * ((n : ℝ) - 1 / 24)) * (1 / Real.sqrt s.c) *
          rademacherKernel
            (partitionRate * Real.sqrt ((n : ℝ) - 1 / 24) / s.c) : ℝ) : ℂ) := by
  simp_rw [s.integrand_transform]
  rw [MeasureTheory.integral_const_mul]
  have hT : 0 < 2 * Real.pi := by positivity
  have hs : Summable (fun m : ℕ => ‖s.qCoefficient m‖ * Real.exp (-(2 * Real.pi) * m)) := by
    simpa only [s.norm_qCoefficient] using partition_power_series_abs_summable hT
  have hB : Real.pi / 12 < 2 * Real.pi := by linarith only [Real.pi_pos]
  have hm := ford_vertical_mode_cancellation (a := 5 / 2) (A := s.frequency n)
    (by norm_num) hB hT s.qCoefficient s.qSeries hs
    (by simpa only [neg_mul] using s.qSeries_hasSum)
  rw [show ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) by norm_num] at hm
  rw [hm, s.qCoefficient_zero, one_mul, mul_assoc]
  congr 1
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hc : 0 < (s.c : ℝ) := by exact_mod_cast s.c_pos
  exact fordVerticalIntegral_normalization (x := n) (k := s.c)
    (by linarith only [hnr]) hc

#print axioms FordCusp.qSeries_hasSum
#print axioms FordCusp.integrand_transform
#print axioms FordCusp.integral_eq_main


/-- An integrable majorant shared by all cusps for the coefficient of q^n. -/
noncomputable def partitionCuspMajorant (n : ℕ) (y : ℝ) : ℝ :=
  (Real.exp (Real.pi / 12) * Real.exp (2 * Real.pi * n) *
    (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-(2 * Real.pi) * m))) *
    (1 + y ^ 2)⁻¹

theorem partitionCuspMajorant_integrable (n : ℕ) :
    MeasureTheory.Integrable (partitionCuspMajorant n) :=
  integrable_inv_one_add_sq.const_mul _

theorem partitionCuspMajorant_nonneg (n : ℕ) (y : ℝ) :
    0 ≤ partitionCuspMajorant n y := by
  have hs : 0 ≤ ∑' m : ℕ,
      (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-(2 * Real.pi) * m) :=
    tsum_nonneg fun _ => by positivity
  unfold partitionCuspMajorant
  positivity

private theorem FordCusp.qSeries_norm_le (s : FordCusp) (y : ℝ) :
    ‖s.qSeries y‖ ≤ ∑' m : ℕ,
      (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-(2 * Real.pi) * m) := by
  let F := fun m : ℕ => s.qCoefficient m *
    Complex.exp ((-(2 * Real.pi * m) : ℝ) * laplaceLine y)
  have heq (m : ℕ) : ‖F m‖ =
      (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-(2 * Real.pi) * m) := by
    dsimp [F]
    simp only [norm_mul, s.norm_qCoefficient, Complex.norm_exp, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, laplaceLine_re, mul_one, zero_mul, sub_zero,
      neg_mul]
  have hsum : Summable (fun m => ‖F m‖) :=
    (partition_power_series_abs_summable (by positivity : 0 < 2 * Real.pi)).congr
      fun m => (heq m).symm
  rw [← (s.qSeries_hasSum y).tsum_eq]
  simpa only [heq] using norm_tsum_le_tsum_norm hsum

theorem FordCusp.integrand_norm_le (s : FordCusp) {n : ℕ} (hn : 1 ≤ n) (y : ℝ) :
    ‖s.integrand n y‖ ≤ (s.c : ℝ) ^ (-(5 / 2 : ℝ)) * partitionCuspMajorant n y := by
  have hnc : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hcp : (1 : ℝ) ≤ s.c := by exact_mod_cast s.c_pos
  have hc2 : (1 : ℝ) ≤ (s.c : ℝ) ^ 2 := by nlinarith only [hcp]
  have hA0 : 0 ≤ s.frequency n := by
    unfold FordCusp.frequency
    exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (sq_nonneg _)
  have hA1 : s.frequency n ≤ 2 * Real.pi * n := by
    unfold FordCusp.frequency
    exact (div_le_self
      (mul_nonneg (by positivity) (by linarith : 0 ≤ (n : ℝ) - 1 / 24)) hc2).trans
      (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have hV (t : ℝ) : ‖1 / laplaceLine t‖ ≤ 1 := by
    have h := Complex.abs_re_le_norm (laplaceLine t)
    simp only [laplaceLine_re, abs_one] at h
    rw [norm_div, norm_one, one_div]
    exact inv_le_one_of_one_le₀ h
  have hEA : ‖Complex.exp ((s.frequency n : ℂ) * (1 / laplaceLine y))‖ ≤
      Real.exp (2 * Real.pi * n) := by
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hA0]
    exact (mul_le_of_le_one_right hA0 (hV y)).trans hA1
  have hEB : ‖Complex.exp ((Real.pi / 12 : ℝ) * laplaceLine y)‖ = Real.exp (Real.pi / 12) := by
    simp only [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      laplaceLine_re, mul_one, zero_mul, sub_zero]
  have hv := laplace_inverse_power_norm_le (5 / 2) y (by norm_num)
  rw [show ((5 / 2 : ℝ) : ℂ) = (5 / 2 : ℂ) by norm_num] at hv
  rw [s.integrand_transform, norm_mul, norm_mul, s.norm_phase, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), norm_mul, norm_mul, norm_mul, hEB,
    partitionCuspMajorant]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ Real.exp (Real.pi / 12) * (1 + y ^ 2)⁻¹ * Real.exp (2 * Real.pi * n) *
        (∑' m : ℕ, (Fintype.card (Nat.Partition m) : ℝ) * Real.exp (-(2 * Real.pi) * m)) := by
      gcongr
      exact s.qSeries_norm_le y
    _ = _ := by ring

private theorem continuous_arc_integrand (a c : ℝ) (hc : 0 < c) (n : ℕ) :
    Continuous (fun y => partitionContourIntegrand n (inverseFordArc a c y) *
      (1 / ((c : ℂ) ^ 2 * laplaceLine y ^ 2))) := by
  let U : Set ℂ := {z | 0 < z.im}
  have hL : Continuous laplaceLine := by unfold laplaceLine; fun_prop
  have hP : Continuous (inverseFordArc a c) := continuous_iff_continuousAt.mpr
    fun y => (inverseFordArc_deriv a c y).continuousAt
  have hU : Set.MapsTo (inverseFordArc a c) Set.univ U :=
    fun y _ => inverseFordArc_im_pos hc y
  have hD : ContinuousOn (partitionContourIntegrand n) U :=
    (differentiableOn_partitionContourIntegrand n).continuousOn
  have hF : Continuous (fun y => partitionContourIntegrand n (inverseFordArc a c y)) :=
    continuousOn_univ.mp (hD.comp hP.continuousOn hU)
  have hJ : Continuous (fun y : ℝ => 1 / ((c : ℂ) ^ 2 * laplaceLine y ^ 2)) := by
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    have hD' : Continuous (fun y : ℝ => (c : ℂ) ^ 2 * laplaceLine y ^ 2) := by fun_prop
    have hone : Continuous (fun _ : ℝ => (1 : ℂ)) := continuous_const
    exact hone.div hD' (fun y => mul_ne_zero (pow_ne_zero 2 hc')
      (pow_ne_zero 2 (cusp_laplace_ne_zero y)))
  exact hF.mul hJ

theorem FordCusp.continuous_integrand (s : FordCusp) (n : ℕ) : Continuous (s.integrand n) := by
  have hc : 0 < (s.c : ℝ) := by exact_mod_cast s.c_pos
  change Continuous (fun y : ℝ => partitionContourIntegrand n (inverseFordArc s.a s.c y) *
    (1 / ((s.c : ℂ) ^ 2 * laplaceLine y ^ 2)))
  simpa only [Complex.ofReal_natCast] using continuous_arc_integrand s.a s.c hc n

#print axioms FordCusp.integrand_norm_le
#print axioms FordCusp.continuous_integrand

end ModeFivePartitions

end

section

open Complex MeasureTheory Set
open scoped BigOperators Interval

namespace ModeFivePartitions

private def Upper : Set ℂ := {z | 0 < z.im}

private theorem segment_in_upper {a b : ℂ} (ha : a ∈ Upper) (hb : b ∈ Upper) :
    MapsTo (fun t : ℝ => a + (t : ℂ) * (b - a)) (uIcc 0 1) Upper := by
  have hc : Convex ℝ Upper := convex_halfSpace_im_gt 0
  rw [uIcc_of_le (zero_le_one' ℝ)]
  intro t ht
  have he : a + (t : ℂ) * (b - a) = (1 - t) • a + t • b := by
    simp only [Complex.real_smul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  change a + (t : ℂ) * (b - a) ∈ Upper
  rw [he]
  exact hc ha hb (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)

private theorem chord_eq_primitive {f F : ℂ → ℂ} (hf : ContinuousOn f Upper)
    (hF : ∀ z ∈ Upper, HasDerivAt F (f z) z) {a b : ℂ} (ha : a ∈ Upper)
    (hb : b ∈ Upper) :
    (∫ t in (0 : ℝ)..1, f (a + (t : ℂ) * (b - a)) * (b - a)) = F b - F a := by
  let γ : ℝ → ℂ := fun t => a + (t : ℂ) * (b - a)
  have hd (t : ℝ) : HasDerivAt γ (b - a) t := by
    have h : HasDerivAt (fun x : ℝ => (x : ℂ)) (1 : ℂ) t :=
      Complex.ofRealCLM.hasFDerivAt.hasDerivAt
    simpa [γ] using (h.mul_const (b - a)).const_add a
  have hγ : MapsTo γ (uIcc 0 1) Upper := segment_in_upper ha hb
  have hc : ContinuousOn γ (uIcc 0 1) :=
    fun z hz => (hd z).continuousAt.continuousWithinAt
  have hi : IntervalIntegrable (fun t => f (γ t) * (b - a)) volume 0 1 :=
    ((hf.comp hc hγ).mul continuousOn_const).intervalIntegrable
  have hD (t : ℝ) (ht : t ∈ uIcc 0 1) :
      HasDerivAt (F ∘ γ) (f (γ t) * (b - a)) t := by
    simpa only [smul_eq_mul, mul_comm (b - a)] using (hF (γ t) (hγ ht)).scomp t (hd t)
  simpa [γ] using intervalIntegral.integral_eq_sub_of_hasDerivAt hD hi

/-- A finite chain of upper-half-plane chords across a unit period extracts the partition count. -/
theorem partition_chord_chain (n L : ℕ) (z : ℕ → ℂ)
    (hz : ∀ i ≤ L, 0 < (z i).im) (hclose : z L = z 0 + 1) :
    (∑ i ∈ Finset.range L, ∫ t in (0 : ℝ)..1,
      partitionContourIntegrand n (z i + (t : ℂ) * (z (i + 1) - z i)) *
        (z (i + 1) - z i)) = (Fintype.card (Nat.Partition n) : ℂ) := by
  have hf := differentiableOn_partitionContourIntegrand n
  have ho : IsOpen Upper := isOpen_lt continuous_const Complex.continuous_im
  have hc : Convex ℝ Upper := convex_halfSpace_im_gt 0
  obtain ⟨F, hF⟩ := hc.exists_forall_hasDerivWithinAt hf
  have hp (w : ℂ) (hw : w ∈ Upper) :
      HasDerivAt F (partitionContourIntegrand n w) w :=
    (hF w hw).hasDerivAt (ho.mem_nhds hw)
  calc
    _ = ∑ i ∈ Finset.range L, (F (z (i + 1)) - F (z i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hlt := Finset.mem_range.mp hi
      exact chord_eq_primitive hf.continuousOn hp (hz i hlt.le) (hz (i + 1) hlt)
    _ = F (z L) - F (z 0) := Finset.sum_range_sub (F ∘ z) L
    _ = (Fintype.card (Nat.Partition n) : ℂ) := by
      rw [← chord_eq_primitive hf.continuousOn hp (hz 0 (Nat.zero_le L)) (hz L le_rfl)]
      simp only [hclose, add_sub_cancel_left, mul_one]
      exact partition_horizontal_integral n (hz 0 (Nat.zero_le L))

/-- A chain of consecutive Ford arcs has the same integral as one horizontal period. -/
theorem partition_arc_chain (n L : ℕ) (z : ℕ → ℂ) (a c u v : ℕ → ℝ)
    (hc : ∀ i < L, 0 < c i)
    (hz : ∀ i ≤ L, 0 < (z i).im) (hclose : z L = z 0 + 1)
    (hleft : ∀ i < L, inverseFordArc (a i) (c i) (u i) = z i)
    (hright : ∀ i < L, inverseFordArc (a i) (c i) (v i) = z (i + 1)) :
    (∑ i ∈ Finset.range L, ∫ t in u i..v i,
      partitionContourIntegrand n (inverseFordArc (a i) (c i) t) *
        (1 / ((c i : ℂ) ^ 2 * laplaceLine t ^ 2))) = (Fintype.card (Nat.Partition n) : ℂ) := by
  rw [← partition_chord_chain n L z hz hclose]
  apply Finset.sum_congr rfl
  intro i hi
  have ht := Finset.mem_range.mp hi
  simpa only [hleft i ht, hright i ht] using
    inverseFordArc_integral_eq_chord (a i) (c i) (u i) (v i) (hc i ht)
      (partitionContourIntegrand n) (differentiableOn_partitionContourIntegrand n)

#print axioms partition_chord_chain
#print axioms partition_arc_chain

end ModeFivePartitions

end

section

open Set Filter
open scoped BigOperators

namespace ModeFivePartitions

/-- Growing neighboring denominators force the Ford-arc cutoffs to cover the real line. -/
theorem farey_cutoffs_exhaust (c : ℕ) (hc : 0 < c) (L R : ℕ → ℕ)
    (hL : ∀ᶠ N : ℕ in atTop, N < L N + c)
    (hR : ∀ᶠ N : ℕ in atTop, N < R N + c) (y : ℝ) :
    ∀ᶠ N : ℕ in atTop, y ∈ Icc (-(L N : ℝ) / c) ((R N : ℝ) / c) := by
  have hc' : 0 < (c : ℝ) := by exact_mod_cast hc
  obtain ⟨K, hK⟩ := exists_nat_gt (|y| * c)
  filter_upwards [eventually_ge_atTop (K + c), hL, hR] with N hN hNL hNR
  have hLK : K ≤ L N := by omega
  have hRK : K ≤ R N := by omega
  constructor
  · apply (div_le_iff₀ hc').mpr
    have hLK' : (K : ℝ) ≤ L N := by exact_mod_cast hLK
    have hm := mul_le_mul_of_nonneg_right (neg_abs_le y) hc'.le
    linarith only [hK, hLK', hm]
  · apply (le_div_iff₀ hc').mpr
    have hRK' : (K : ℝ) ≤ R N := by exact_mod_cast hRK
    have hm := mul_le_mul_of_nonneg_right (le_abs_self y) hc'.le
    linarith only [hK, hRK', hm]

/-- The Farey fractions of order N in [0,1], with both endpoints. -/
def fareyFractions (N : ℕ) : Finset ℚ :=
  (((Finset.range (N + 1)).product (Finset.range (N + 1))).filter
    (fun ac => 0 < ac.2 ∧ ac.1 ≤ ac.2 ∧ Nat.Coprime ac.1 ac.2)).image
      (fun ac => (ac.1 : ℚ) / ac.2)

private theorem rat_num_den_of_reduced {a c : ℕ} (hc : 0 < c) (h : Nat.Coprime a c) :
    ((a : ℚ) / c).num = a ∧ ((a : ℚ) / c).den = c := by
  have hc' : (0 : ℤ) < c := by exact_mod_cast hc
  have h' : Nat.Coprime (a : ℤ).natAbs (c : ℤ).natAbs := by simpa only [Int.natAbs_natCast] using h
  have hnum := Rat.num_div_eq_of_coprime hc' h'
  have hden := Rat.den_div_eq_of_coprime hc' h'
  exact ⟨by simpa only [Int.cast_natCast] using hnum,
    Int.ofNat_inj.mp (by simpa only [Int.cast_natCast] using hden)⟩

theorem mem_fareyFractions {N : ℕ} {q : ℚ} :
    q ∈ fareyFractions N ↔ q.den ≤ N ∧ 0 ≤ q ∧ q ≤ 1 := by
  constructor
  · intro hq
    obtain ⟨⟨a,c⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hm, hc, hac, hcop⟩ := Finset.mem_filter.mp hp
    have hcN : c ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hm).2)
    have hc' : 0 < (c : ℚ) := by exact_mod_cast hc
    change ((a : ℚ) / c).den ≤ N ∧ 0 ≤ (a : ℚ) / c ∧ (a : ℚ) / c ≤ 1
    exact ⟨by rw [(rat_num_den_of_reduced hc hcop).2]; exact hcN, by positivity,
      (div_le_one hc').mpr (by exact_mod_cast hac)⟩
  · rintro ⟨hN, hq0, hq1⟩
    have hcast : (q.num : ℚ) / (q.den : ℚ) = q := q.num_div_den
    have hp : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
    have hnum : 0 ≤ q.num := by
      have h' := (le_div_iff₀ hp).mp (by rwa [hcast] : 0 ≤ (q.num : ℚ) / q.den)
      exact_mod_cast (by simpa only [zero_mul] using h' : (0 : ℚ) ≤ q.num)
    have hqd : q.num.toNat ≤ q.den := by
      have h' := (div_le_one hp).mp (by rwa [hcast] : (q.num : ℚ) / q.den ≤ 1)
      exact_mod_cast (show (q.num.toNat : ℤ) ≤ q.den by
        rw [Int.toNat_of_nonneg hnum]
        exact_mod_cast h')
    have hcop : Nat.Coprime q.num.toNat q.den := by
      rw [← Int.natAbs_of_nonneg hnum]
      exact q.reduced
    refine Finset.mem_image.mpr ⟨(q.num.toNat, q.den), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (hqd.trans hN)),
        Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hN)⟩, q.den_pos, hqd, hcop⟩, ?_⟩
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum, hcast]

private theorem coprime_of_farey_det {a b c d : ℕ}
    (h : (b : ℤ) * c - (a : ℤ) * d = 1) : Nat.Coprime b d := by
  apply Nat.coprime_iff_gcd_eq_one.mpr
  apply Nat.dvd_one.mp
  have hb : ((b.gcd d : ℕ) : ℤ) ∣ (b : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_left b d
  have hd : ((b.gcd d : ℕ) : ℤ) ∣ (d : ℤ) := by
    exact_mod_cast Nat.gcd_dvd_right b d
  have h1 : ((b.gcd d : ℕ) : ℤ) ∣ (1 : ℤ) :=
    h ▸ dvd_sub (dvd_mul_of_dvd_left hb _) (dvd_mul_of_dvd_right hd _)
  exact_mod_cast h1

/-- A denominator-bounded reduced fraction has a unimodular successor in the ordered Farey set. -/
theorem fareyFractions_right_adjacent {N : ℕ} {q : ℚ} (hq : q ∈ fareyFractions N) (hq1 : q < 1) :
    ∃ r ∈ fareyFractions N, q < r ∧
      (∀ u ∈ fareyFractions N, q < u → r ≤ u) ∧
      N < q.den + r.den ∧ r.num * (q.den : ℤ) - q.num * (r.den : ℤ) = 1 := by
  obtain ⟨hN, hq0, _⟩ := mem_fareyFractions.mp hq
  have hp : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hnum : 0 ≤ q.num := by
    have h' := (le_div_iff₀ hp).mp (by rwa [q.num_div_den] : 0 ≤ (q.num : ℚ) / q.den)
    exact_mod_cast (by simpa only [zero_mul] using h' : (0 : ℚ) ≤ q.num)
  have haq : q.num.toNat < q.den := by
    have h' := (div_lt_one hp).mp (by rwa [q.num_div_den] : (q.num : ℚ) / q.den < 1)
    exact_mod_cast (show (q.num.toNat : ℤ) < q.den by
      rw [Int.toNat_of_nonneg hnum]
      exact_mod_cast h')
  have hg : Nat.Coprime q.num.toNat q.den := by
    rw [← Int.natAbs_of_nonneg hnum]
    exact q.reduced
  obtain ⟨b,d,hd,hdN,hcd,hbd,hdet⟩ := exists_right_farey_neighbor _ _ _ haq hN hg
  have hbdc := coprime_of_farey_det hdet
  let r : ℚ := (b : ℚ) / d
  have hp' : (0 : ℚ) < d := by exact_mod_cast hd
  have hr := rat_num_den_of_reduced hd hbdc
  rw [Int.toNat_of_nonneg hnum] at hdet
  have hcross : q.num * (d : ℤ) < (b : ℤ) * q.den := by omega
  have hlt : q < r := by
    rw [← q.num_div_den]
    change (q.num : ℚ) / q.den < (b : ℚ) / d
    exact (div_lt_div_iff₀ hp hp').mpr (by exact_mod_cast hcross)
  refine ⟨r, mem_fareyFractions.mpr ⟨hr.2 ▸ hdN, by dsimp [r]; positivity,
    (div_le_one hp').mpr (by exact_mod_cast hbd)⟩, hlt, ?_, by rw [show r.den = d from hr.2]; omega,
    by simpa only [show r.num = b from hr.1, show r.den = d from hr.2] using hdet⟩
  intro u hu hqu
  by_contra! hur
  have hup : 0 < (u.den : ℚ) := by exact_mod_cast u.den_pos
  have hqu' : (q.num : ℤ) * u.den < u.num * q.den := by
    rw [← q.num_div_den, ← u.num_div_den] at hqu
    exact_mod_cast (div_lt_div_iff₀ hp hup).mp hqu
  have hur' : u.num * (d : ℤ) < (b : ℤ) * u.den := by
    change u < (b : ℚ) / d at hur
    rw [← u.num_div_den] at hur
    exact_mod_cast (div_lt_div_iff₀ hup hp').mp hur
  have hdq : (0 : ℤ) < q.den := by exact_mod_cast q.den_pos
  have hdi : (0 : ℤ) < d := by exact_mod_cast hd
  have hsep := denominator_ge_of_unimodular_between hdq hdi hdet hqu' hur'
  have hsep' : q.den + d ≤ u.den := by exact_mod_cast hsep
  have huN := (mem_fareyFractions.mp hu).1
  omega

#print axioms farey_cutoffs_exhaust
#print axioms fareyFractions_right_adjacent

end ModeFivePartitions

end

section

open Set

namespace ModeFivePartitions

private theorem farey_zero_mem {N : ℕ} (hN : 1 ≤ N) : (0 : ℚ) ∈ fareyFractions N :=
  mem_fareyFractions.mpr (by simpa using hN)

private theorem farey_one_mem {N : ℕ} (hN : 1 ≤ N) : (1 : ℚ) ∈ fareyFractions N :=
  mem_fareyFractions.mpr (by simpa using hN)

noncomputable def orderedFarey (N : ℕ) : List ℚ := (fareyFractions N).sort

theorem orderedFarey_length {N : ℕ} (hN : 1 ≤ N) : 2 ≤ (orderedFarey N).length := by
  rw [orderedFarey, Finset.length_sort]
  exact Finset.one_lt_card.mpr ⟨0, farey_zero_mem hN, 1, farey_one_mem hN, by norm_num⟩

theorem orderedFarey_mem {N : ℕ} (i : Fin (orderedFarey N).length) :
    (orderedFarey N).get i ∈ fareyFractions N :=
  (Finset.mem_sort _).mp (List.get_mem (orderedFarey N) i)

theorem orderedFarey_strictMono (N : ℕ) : StrictMono (orderedFarey N).get :=
  (Finset.sortedLT_sort _).strictMono_get

theorem orderedFarey_first {N : ℕ} (hN : 1 ≤ N) :
    (orderedFarey N).get ⟨0, by have h := orderedFarey_length hN; omega⟩ = 0 := by
  let s := fareyFractions N
  have h0 := farey_zero_mem hN
  have hs : s.Nonempty := ⟨0,h0⟩
  have hlen : 0 < s.sort.length := ((orderedFarey_length hN).trans_lt' (by decide : 0 < 2))
  change s.sort.get ⟨0, hlen⟩ = 0
  rw [Finset.sorted_zero_eq_min'_aux s hlen hs]
  exact le_antisymm (s.min'_le _ h0) (Finset.le_min' _ _ _ fun _ hm => (mem_fareyFractions.mp hm).2.1)

theorem orderedFarey_last {N : ℕ} (hN : 1 ≤ N) :
    (orderedFarey N).get ⟨(orderedFarey N).length - 1,
      by have h := orderedFarey_length hN; omega⟩ = 1 := by
  let s := fareyFractions N
  have h1 := farey_one_mem hN
  have hs : s.Nonempty := ⟨1,h1⟩
  have hlen : s.sort.length - 1 < s.sort.length := by
    have hh : 2 ≤ s.sort.length := orderedFarey_length hN
    omega
  change s.sort[s.sort.length - 1]'hlen = 1
  rw [Finset.sorted_last_eq_max'_aux s hlen hs]
  exact le_antisymm (Finset.max'_le _ _ _ fun _ hm => (mem_fareyFractions.mp hm).2.2)
    (s.le_max' _ h1)

theorem orderedFarey_adjacent {N i : ℕ} (hi : i + 1 < (orderedFarey N).length) :
    let q := (orderedFarey N).get ⟨i, by omega⟩
    let r := (orderedFarey N).get ⟨i + 1, hi⟩
    N < q.den + r.den ∧ r.num * (q.den : ℤ) - q.num * (r.den : ℤ) = 1 := by
  dsimp only
  let l := orderedFarey N
  have hi' : i + 1 < l.length := hi
  let j : Fin l.length := ⟨i, by omega⟩
  let k : Fin l.length := ⟨i + 1, hi⟩
  have hjk : l.get j < l.get k := orderedFarey_strictMono N (by
    change i < i + 1
    omega)
  have hmemj := orderedFarey_mem j
  have hmemk := orderedFarey_mem k
  have hlt : l.get j < 1 := hjk.trans_le (mem_fareyFractions.mp hmemk).2.2
  obtain ⟨r, hr, hjr, hrmin, hsep, hdet⟩ := fareyFractions_right_adjacent hmemj hlt
  have hrl : r ∈ l := (Finset.mem_sort _).mpr hr
  obtain ⟨ridx, hir⟩ := List.mem_iff_get.mp hrl
  have hNidx : j < ridx := by
    by_contra! hn
    have hh := (orderedFarey_strictMono N).monotone hn
    rw [hir] at hh
    exact hjr.not_ge hh
  have hkidx : k ≤ ridx := by
    change i + 1 ≤ ridx.val
    exact hNidx
  have hkre : l.get k ≤ r := by
    rw [← hir]
    exact (orderedFarey_strictMono N).monotone hkidx
  have hkr : l.get k = r := le_antisymm hkre (hrmin _ hmemk hjk)
  change N < (l.get j).den + (l.get k).den ∧ _
  rw [hkr]
  exact ⟨hsep, hdet⟩

#print axioms orderedFarey_adjacent

end ModeFivePartitions

end

section

open Complex Set MeasureTheory
open scoped BigOperators

namespace ModeFivePartitions

private theorem inverseFordArc_tangency {a b c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hdet : b * c - a * d = 1) :
    inverseFordArc a c (d / c) = fordTangency a b c d ∧
    inverseFordArc b d (-(c / d)) = fordTangency a b c d := by
  let z := fordTangency a b c d
  have hz : 0 < z.im := by dsimp [z, fordTangency]; positivity
  obtain ⟨hA, hB⟩ := fordTangency_mem hc hd (by rw [hdet, one_pow])
  obtain ⟨hL, hR⟩ := fordTangency_inverse_endpoints hc hd hdet
  have hli := (fordArcCoordinate_inv hc hz hA).2
  have hri := (fordArcCoordinate_inv hd hz hB).2
  constructor
  · have hh : (z.re - a / c) / z.im = d / c :=
      hli.symm.trans (congrArg Complex.im hL)
    rw [← hh]
    exact inverseFordArc_recovers hc hz hA
  · have hh : (z.re - b / d) / z.im = -(c / d) :=
      hri.symm.trans (congrArg Complex.im hR)
    rw [← hh]
    exact inverseFordArc_recovers hd hz hB

noncomputable def fareyLast (N : ℕ) : ℕ := (orderedFarey N).length - 1

noncomputable def fareyAt (N i : ℕ) : ℚ :=
  if h : i < (orderedFarey N).length then (orderedFarey N).get ⟨i,h⟩ else 0

private theorem fareyAt_of_bound {N i : ℕ} (hi : i < (orderedFarey N).length) :
    fareyAt N i = (orderedFarey N).get ⟨i,hi⟩ := by simp only [fareyAt, dite_eq_left hi]

theorem fareyLast_lt {N : ℕ} (hN : 1 ≤ N) : fareyLast N < (orderedFarey N).length := by
  have h := orderedFarey_length hN
  unfold fareyLast
  omega

theorem fareyLast_pos {N : ℕ} (hN : 1 ≤ N) : 0 < fareyLast N := by
  have h := orderedFarey_length hN
  unfold fareyLast
  omega

private theorem fareyAt_first {N : ℕ} (hN : 1 ≤ N) : fareyAt N 0 = 0 := by
  rw [fareyAt_of_bound (by have h := orderedFarey_length hN; omega)]
  exact orderedFarey_first hN

theorem fareyAt_last {N : ℕ} (hN : 1 ≤ N) : fareyAt N (fareyLast N) = 1 := by
  rw [fareyAt_of_bound (fareyLast_lt hN)]
  exact orderedFarey_last hN

theorem fareyAt_mem {N i : ℕ} (hN : 1 ≤ N) (hi : i ≤ fareyLast N) :
    fareyAt N i ∈ fareyFractions N := by
  rw [fareyAt_of_bound (hi.trans_lt (fareyLast_lt hN))]
  exact orderedFarey_mem _

theorem fareyAt_strict {N i j : ℕ} (hN : 1 ≤ N) (hij : i < j) (hj : j ≤ fareyLast N) :
    fareyAt N i < fareyAt N j := by
  have hj' := hj.trans_lt (fareyLast_lt hN)
  rw [fareyAt_of_bound (hij.trans hj'), fareyAt_of_bound hj']
  exact orderedFarey_strictMono N hij

private theorem fareyAt_adjacent {N i : ℕ} (hN : 1 ≤ N) (hi : i < fareyLast N) :
    let q := fareyAt N i
    let r := fareyAt N (i + 1)
    N < q.den + r.den ∧ r.num * (q.den : ℤ) - q.num * (r.den : ℤ) = 1 := by
  have hj : i + 1 < (orderedFarey N).length := (Nat.succ_le_of_lt hi).trans_lt (fareyLast_lt hN)
  simpa only [fareyAt_of_bound (Nat.lt_of_succ_lt hj), fareyAt_of_bound hj] using
    orderedFarey_adjacent hj

noncomputable def fareyEdge (N i : ℕ) : ℂ :=
  let a := fareyAt N i
  let b := fareyAt N (i + 1)
  fordTangency a.num b.num a.den b.den

noncomputable def fareyLeftDen (N i : ℕ) : ℕ :=
  if i = 0 then (fareyAt N (fareyLast N - 1)).den else (fareyAt N (i - 1)).den

noncomputable def fareyRightDen (N i : ℕ) : ℕ := (fareyAt N (i + 1)).den

private noncomputable def fareyVertex (N i : ℕ) : ℂ :=
  if i = 0 then fareyEdge N (fareyLast N - 1) - 1 else fareyEdge N (i - 1)

private theorem fareyEdge_im_pos (N i : ℕ) : 0 < (fareyEdge N i).im := by
  unfold fareyEdge fordTangency
  have ha : 0 < ((fareyAt N i).den : ℝ) := by exact_mod_cast (fareyAt N i).den_pos
  positivity

theorem farey_den_growth {N i : ℕ} (hN : 1 ≤ N) (hi : i < fareyLast N) :
    N < fareyLeftDen N i + (fareyAt N i).den ∧
    N < fareyRightDen N i + (fareyAt N i).den := by
  have hr := (fareyAt_adjacent hN hi).1
  refine ⟨?_, by dsimp [fareyRightDen]; omega⟩
  by_cases h0 : i = 0
  · subst i
    have hL := fareyLast_pos hN
    have hj : fareyLast N - 1 < fareyLast N := by omega
    have he : fareyLast N - 1 + 1 = fareyLast N := by omega
    have h := (fareyAt_adjacent hN hj).1
    rw [he, fareyAt_last hN] at h
    change N < fareyLeftDen N 0 + (fareyAt N 0).den
    simpa only [fareyLeftDen, ite_true, fareyAt_first hN, Rat.den_zero, Rat.den_one] using h
  · have hj : i - 1 < fareyLast N := by omega
    have he : i - 1 + 1 = i := by omega
    simpa only [fareyLeftDen, ite_eq_right h0, he] using (fareyAt_adjacent hN hj).1

private theorem fareyEdge_parametrize {N i : ℕ} (hN : 1 ≤ N) (hi : i < fareyLast N) :
    let q := fareyAt N i
    let r := fareyAt N (i + 1)
    inverseFordArc q.num q.den ((r.den : ℝ) / q.den) = fareyEdge N i ∧
    inverseFordArc r.num r.den (-(q.den : ℝ) / r.den) = fareyEdge N i := by
  dsimp only
  have hdet := (fareyAt_adjacent hN hi).2
  have hc : 0 < ((fareyAt N i).den : ℝ) := by exact_mod_cast (fareyAt N i).den_pos
  have hd : 0 < ((fareyAt N (i + 1)).den : ℝ) := by exact_mod_cast (fareyAt N (i + 1)).den_pos
  simpa only [fareyEdge, neg_div] using
    inverseFordArc_tangency hc hd (by exact_mod_cast hdet)

private theorem inverseFordArc_one_translate (y : ℝ) :
    inverseFordArc 1 1 y = inverseFordArc 0 1 y + 1 := by
  unfold inverseFordArc
  simp only [Complex.ofReal_one, Complex.ofReal_zero, div_one, zero_add, one_pow]
  ring

set_option maxHeartbeats 800000 in
/-- The Farey intervals of any order form one full horizontal period of the partition contour. -/
theorem partition_ordered_farey_integral (n N : ℕ) (hN : 1 ≤ N) :
    (∑ i ∈ Finset.range (fareyLast N),
      let q := fareyAt N i
      ∫ y in Icc (-(fareyLeftDen N i : ℝ) / q.den) ((fareyRightDen N i : ℝ) / q.den),
        partitionContourIntegrand n (inverseFordArc q.num q.den y) *
        (1 / ((q.den : ℂ) ^ 2 * laplaceLine y ^ 2))) =
      (Fintype.card (Nat.Partition n) : ℂ) := by
  have hLp := fareyLast_pos hN
  have hLp' : fareyLast N - 1 < fareyLast N := by omega
  have hj : fareyLast N - 1 + 1 = fareyLast N := by omega
  rw [← partition_arc_chain n (fareyLast N) (fareyVertex N)
    (fun i => (fareyAt N i).num) (fun i => (fareyAt N i).den)
    (fun i => -(fareyLeftDen N i : ℝ) / (fareyAt N i).den)
    (fun i => (fareyRightDen N i : ℝ) / (fareyAt N i).den)]
  · apply Finset.sum_congr rfl
    intro i _
    dsimp only
    have hu : -(fareyLeftDen N i : ℝ) / (fareyAt N i).den ≤
        (fareyRightDen N i : ℝ) / (fareyAt N i).den :=
      (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity)).trans (by positivity)
    rw [intervalIntegral.integral_of_le hu, integral_Icc_eq_integral_Ioc]
    push_cast
    rfl
  · intro i _
    exact_mod_cast (fareyAt N i).den_pos
  · intro i _
    by_cases h0 : i = 0
    · subst i
      rw [fareyVertex, ite_eq_left (rfl : (0 : ℕ) = 0), Complex.sub_im, Complex.one_im, sub_zero]
      exact fareyEdge_im_pos _ _
    · simpa only [fareyVertex, ite_eq_right h0] using fareyEdge_im_pos N (i - 1)
  · simp only [fareyVertex, hLp.ne', ite_false, ite_true, sub_add_cancel]
  · intro i hi
    by_cases h0 : i = 0
    · subst i
      have he := (fareyEdge_parametrize hN hLp').2
      simp only [hj, fareyAt_last hN, Rat.num_one, Rat.den_one, Int.cast_one, Nat.cast_one,
        div_one, inverseFordArc_one_translate] at he
      simp only [fareyLeftDen, fareyAt_first hN, ite_true, Rat.num_zero, Rat.den_zero,
        Int.cast_zero, Nat.cast_one, div_one, fareyVertex, eq_sub_iff_add_eq]
      exact he
    · have hlt : i - 1 < fareyLast N := by omega
      have he : i - 1 + 1 = i := by omega
      simpa only [fareyLeftDen, ite_eq_right h0, fareyVertex, he] using
        (fareyEdge_parametrize hN hlt).2
  · intro i hi
    simpa only [fareyRightDen, fareyVertex, Nat.succ_ne_zero, ite_false,
      Nat.add_sub_cancel] using (fareyEdge_parametrize hN hi).1

#print axioms farey_den_growth
#print axioms partition_ordered_farey_integral

end ModeFivePartitions

end

section

open Complex MeasureTheory Set Filter
open scoped BigOperators

namespace ModeFivePartitions

noncomputable def cuspAt (k a : ℕ) : Option FordCusp :=
  if h : Nat.Coprime a (k + 1) then some (FordCusp.ofCoprime a (k + 1) (by omega) h)
  else none

@[simp] theorem cuspAt_zero_zero : cuspAt 0 0 = some FordCusp.zero := by
  have h : Nat.Coprime 0 (0 + 1) := by decide
  rw [cuspAt, dite_eq_left h]
  rfl

noncomputable def fareyIntegrand (n k a : ℕ) (y : ℝ) : ℂ :=
  (cuspAt k a).elim 0 (fun s => s.integrand n y)

noncomputable def fareyPhase (n k a : ℕ) : ℂ :=
  (cuspAt k a).elim 0 (fun s => s.phase n)

noncomputable def fareyCoefficient (n k : ℕ) : ℝ :=
  if k = 0 then 0 else (∑ a ∈ Finset.range k, fareyPhase n (k - 1) a).re

theorem fareyCoefficient_one (n : ℕ) : fareyCoefficient n 1 = 1 := by
  simp [fareyCoefficient, fareyPhase, FordCusp.phase_zero]

theorem abs_fareyCoefficient_le (n k : ℕ) : |fareyCoefficient n (k + 1)| ≤ (k : ℝ) + 1 := by
  simp only [fareyCoefficient, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
  calc
    _ ≤ ‖∑ a ∈ Finset.range (k + 1), fareyPhase n k a‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ a ∈ Finset.range (k + 1), ‖fareyPhase n k a‖ := norm_sum_le _ _
    _ ≤ ∑ _a ∈ Finset.range (k + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro a _
      by_cases ha : Nat.Coprime a (k + 1)
      · simp only [fareyPhase, cuspAt, dite_eq_left ha, Option.elim_some, FordCusp.norm_phase, le_refl]
      · simp only [fareyPhase, cuspAt, dite_eq_right ha, Option.elim_none, norm_zero, zero_le_one]
    _ = _ := by simp

noncomputable def fareyRademacherTerm (n k : ℕ) : ℝ :=
  let m : ℝ := (k : ℝ) + 1
  (1 / (4 * Real.sqrt 3 * ((n : ℝ) - 1 / 24))) *
    (fareyCoefficient n (k + 1) / Real.sqrt m) *
    rademacherKernel (partitionRate * Real.sqrt ((n : ℝ) - 1 / 24) / m)

private noncomputable def rademacherAmplitude (n k : ℕ) : ℝ :=
  let m : ℝ := (k : ℝ) + 1
  (1 / (4 * Real.sqrt 3 * ((n : ℝ) - 1 / 24))) * (1 / Real.sqrt m) *
    rademacherKernel (partitionRate * Real.sqrt ((n : ℝ) - 1 / 24) / m)

private theorem fareyIntegrand_full {n : ℕ} (hn : 1 ≤ n) (k a : ℕ) :
    (∫ y : ℝ, fareyIntegrand n k a y) = fareyPhase n k a * rademacherAmplitude n k := by
  by_cases ha : Nat.Coprime a (k + 1)
  · simpa only [fareyIntegrand, fareyPhase, cuspAt, dite_eq_left ha, Option.elim_some,
      rademacherAmplitude, FordCusp.ofCoprime, Nat.cast_add, Nat.cast_one] using
      (FordCusp.ofCoprime a (k + 1) (by omega) ha).integral_eq_main hn
  · simp [fareyIntegrand, fareyPhase, cuspAt, ha]

private theorem fareyIntegrand_continuous (n k a : ℕ) : Continuous (fareyIntegrand n k a) := by
  by_cases ha : Nat.Coprime a (k + 1)
  · have he : fareyIntegrand n k a = (FordCusp.ofCoprime a (k + 1) (by omega) ha).integrand n := by
      funext y
      simp only [fareyIntegrand, cuspAt, dite_eq_left ha, Option.elim_some]
    rw [he]
    exact FordCusp.continuous_integrand _ _
  · have he : fareyIntegrand n k a = fun _ : ℝ => (0 : ℂ) := by
      funext y
      simp only [fareyIntegrand, cuspAt, dite_eq_right ha, Option.elim_none]
    rw [he]
    exact continuous_const

private theorem fareyIntegrand_norm_le {n : ℕ} (hn : 1 ≤ n) (k a : ℕ) (y : ℝ) :
    ‖fareyIntegrand n k a y‖ ≤ ((k : ℝ) + 1) ^ (-(5 / 2 : ℝ)) * partitionCuspMajorant n y := by
  by_cases ha : Nat.Coprime a (k + 1)
  · simpa only [fareyIntegrand, cuspAt, dite_eq_left ha, Option.elim_some, FordCusp.ofCoprime,
      Nat.cast_add, Nat.cast_one] using (FordCusp.ofCoprime a (k + 1) (by omega) ha).integrand_norm_le hn y
  · simp only [fareyIntegrand, cuspAt, dite_eq_right ha, Option.elim_none, norm_zero]
    exact mul_nonneg (by positivity) (partitionCuspMajorant_nonneg n y)

/-- The exact partition series follows from the finite Farey-contour identity and expanding cutoffs. -/
theorem partition_hasSum_of_farey_contours {n : ℕ} (hn : 1 ≤ n)
    (left right : ℕ → ℕ → ℕ → ℝ)
    (hcover : ∀ k a y, ∀ᶠ N : ℕ in atTop, y ∈ Icc (left N k a) (right N k a))
    (hfinite : ∀ N : ℕ, 1 ≤ N →
      (∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1),
        ∫ y in Icc (left N k a) (right N k a), fareyIntegrand n k a y) =
        (Fintype.card (Nat.Partition n) : ℂ)) :
    HasSum (fareyRademacherTerm n) (Fintype.card (Nat.Partition n) : ℝ) := by
  have h := ford_cusp_hasSum_of_cutoffs (fareyIntegrand n) (partitionCuspMajorant n)
    (fun k => ((k : ℝ) + 1) ^ (-(5 / 2 : ℝ))) left right
    _ (fun k a => (fareyIntegrand_continuous n k a).aestronglyMeasurable)
    (partitionCuspMajorant_integrable n) (partitionCuspMajorant_nonneg n) (fun _ => by positivity)
    ford_cusp_weight_summable (fareyIntegrand_norm_le hn) hcover hfinite
  have hr := Complex.reCLM.hasSum h
  rw [Complex.reCLM_apply, Complex.natCast_re] at hr
  apply hr.congr_fun
  intro k
  symm
  change (∑ a ∈ Finset.range (k + 1), ∫ y, fareyIntegrand n k a y).re = _
  simp_rw [fareyIntegrand_full hn, ← Finset.sum_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]
  simp only [fareyRademacherTerm, fareyCoefficient, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel,
    rademacherAmplitude]
  ring

#print axioms fareyCoefficient_one
#print axioms abs_fareyCoefficient_le
#print axioms partition_hasSum_of_farey_contours

end ModeFivePartitions

end

section

open Complex MeasureTheory Set Filter
open scoped BigOperators

namespace ModeFivePartitions

noncomputable def fareyIndex (N : ℕ) (q : ℚ) : ℕ := (orderedFarey N).idxOf q

private theorem fareyIndex_lt_and_get {N : ℕ} (hN : 1 ≤ N) {q : ℚ}
    (hq : q ∈ fareyFractions N) (hq1 : q < 1) :
    fareyIndex N q < fareyLast N ∧ fareyAt N (fareyIndex N q) = q := by
  have hmem : q ∈ orderedFarey N := (Finset.mem_sort _).mpr hq
  have hlt : fareyIndex N q < (orderedFarey N).length := List.idxOf_lt_length_iff.mpr hmem
  have heq : fareyAt N (fareyIndex N q) = q := by
    simp only [fareyAt, dite_eq_left hlt]
    exact List.idxOf_get hlt
  refine ⟨?_, heq⟩
  by_contra! hn
  have he : fareyIndex N q = fareyLast N := by
    unfold fareyLast at *
    omega
  rw [he, fareyAt_last hN] at heq
  exact hq1.ne heq.symm

private theorem fareyRat_reduced {k a : ℕ} (ha : Nat.Coprime a (k + 1)) :
    ((a : ℚ) / (k + 1 : ℕ)).num = a ∧ ((a : ℚ) / (k + 1 : ℕ)).den = k + 1 := by
  have hc : (0 : ℤ) < (k + 1 : ℕ) := by positivity
  have h' : Nat.Coprime (a : ℤ).natAbs ((k + 1 : ℕ) : ℤ).natAbs := by
    simpa only [Int.natAbs_natCast] using ha
  exact ⟨by simpa only [Int.cast_natCast] using Rat.num_div_eq_of_coprime hc h',
    Int.ofNat_inj.mp (by simpa only [Int.cast_natCast] using Rat.den_div_eq_of_coprime hc h')⟩

private theorem fareyRat_lt_one {k a : ℕ} (h : a < k + 1) :
    (a : ℚ) / (k + 1 : ℕ) < 1 := by
  apply (div_lt_one (by positivity)).mpr
  exact_mod_cast h

private theorem fareyRat_mem {N k a : ℕ} (hk : k < N) (ha : a < k + 1)
    (hcop : Nat.Coprime a (k + 1)) : (a : ℚ) / (k + 1 : ℕ) ∈ fareyFractions N :=
  mem_fareyFractions.mpr ⟨by rw [(fareyRat_reduced hcop).2]; omega,
    by positivity, (fareyRat_lt_one ha).le⟩

private theorem fareyIndex_spec {N k a : ℕ} (hk : k < N) (ha : a < k + 1)
    (hcop : Nat.Coprime a (k + 1)) :
    let q : ℚ := (a : ℚ) / (k + 1 : ℕ)
    fareyIndex N q < fareyLast N ∧ fareyAt N (fareyIndex N q) = q :=
  fareyIndex_lt_and_get (by omega) (fareyRat_mem hk ha hcop) (fareyRat_lt_one ha)

noncomputable def partitionCutoffLeft (N k a : ℕ) : ℝ :=
  if k < N ∧ a < k + 1 ∧ Nat.Coprime a (k + 1) then
    -(fareyLeftDen N (fareyIndex N ((a : ℚ) / (k + 1 : ℕ))) : ℝ) / (k + 1 : ℕ)
  else -(N : ℝ)

noncomputable def partitionCutoffRight (N k a : ℕ) : ℝ :=
  if k < N ∧ a < k + 1 ∧ Nat.Coprime a (k + 1) then
    (fareyRightDen N (fareyIndex N ((a : ℚ) / (k + 1 : ℕ))) : ℝ) / (k + 1 : ℕ)
  else N

theorem partitionCutoff_cover (k a : ℕ) (y : ℝ) :
    ∀ᶠ N : ℕ in atTop, y ∈ Icc (partitionCutoffLeft N k a) (partitionCutoffRight N k a) := by
  let L := fun N => fareyLeftDen N (fareyIndex N ((a : ℚ) / (k + 1 : ℕ)))
  let R := fun N => fareyRightDen N (fareyIndex N ((a : ℚ) / (k + 1 : ℕ)))
  by_cases h : a < k + 1 ∧ Nat.Coprime a (k + 1)
  · have hbig : ∀ᶠ N : ℕ in atTop, N < L N + (k + 1) ∧ N < R N + (k + 1) := by
      filter_upwards [eventually_ge_atTop (k + 1)] with N hN
      have hk : k < N := hN
      have hs := fareyIndex_spec hk h.1 h.2
      have hg := farey_den_growth (by omega) hs.1
      simpa only [hs.2, (fareyRat_reduced h.2).2, L, R] using hg
    have hfull := farey_cutoffs_exhaust (k + 1) (by omega) L R
      (hbig.mono fun _ hh => hh.1) (hbig.mono fun _ hh => hh.2) y
    filter_upwards [hfull, eventually_ge_atTop (k + 1)] with N hC hN
    have hk : k < N := hN
    have hgood : k < N ∧ a < k + 1 ∧ Nat.Coprime a (k + 1) := ⟨hk,h⟩
    simpa only [partitionCutoffLeft, partitionCutoffRight, ite_eq_left hgood, L, R] using hC
  · obtain ⟨M,hM⟩ := exists_nat_gt |y|
    filter_upwards [eventually_ge_atTop M] with N hN
    have hN' : (M : ℝ) ≤ N := by exact_mod_cast hN
    have hbad : ¬ (k < N ∧ a < k + 1 ∧ Nat.Coprime a (k + 1)) := fun hh => h hh.2
    simp only [partitionCutoffLeft, partitionCutoffRight, ite_eq_right hbad, mem_Icc]
    exact ⟨by linarith only [hM, hN', neg_abs_le y], by linarith only [hM, hN', le_abs_self y]⟩

private theorem fareyAt_cusp_index {N i : ℕ} (hN : 1 ≤ N) (hi : i < fareyLast N) :
    ∃ k a : ℕ, ∃ _hk : k < N, ∃ _ha : a < k + 1, ∃ _hc : Nat.Coprime a (k + 1),
      fareyIndex N ((a : ℚ) / (k + 1 : ℕ)) = i := by
  let q := fareyAt N i
  have hq := mem_fareyFractions.mp (fareyAt_mem hN hi.le)
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq.2.1
  have hd : 0 < q.den := q.den_pos
  have hpos : (0 : ℚ) < q.den := by exact_mod_cast hd
  have hq1 : q < 1 := by
    simpa only [fareyAt_last hN] using fareyAt_strict hN hi le_rfl
  let k := q.den - 1
  let a := q.num.toNat
  have hc1 : k + 1 = q.den := by dsimp [k]; omega
  have eq1 : (a : ℤ) = q.num := Int.toNat_of_nonneg hnum
  have heq : (a : ℚ) / (k + 1 : ℕ) = q := by
    rw [hc1, ← Int.cast_natCast, eq1, q.num_div_den]
  have hden : q.den ≤ N := hq.1
  have hk : k < N := by omega
  have haq : a < k + 1 := by
    have h := (div_lt_one hpos).mp (by rwa [q.num_div_den] : (q.num : ℚ) / q.den < 1)
    rw [hc1]
    exact_mod_cast (show (a : ℤ) < q.den by rw [eq1]; exact_mod_cast h)
  have hc : Nat.Coprime a (k + 1) := by
    rw [hc1, show a = q.num.natAbs from Int.ofNat_inj.mp (eq1.trans (Int.natAbs_of_nonneg hnum).symm)]
    exact q.reduced
  refine ⟨k,a,hk,haq,hc,?_⟩
  have hs := fareyIndex_spec hk haq hc
  rw [heq] at hs ⊢
  by_contra! hh
  rcases lt_or_gt_of_ne hh with hlt | hgt
  · have hcontr := fareyAt_strict hN hlt hi.le
    rw [hs.2] at hcontr
    exact (lt_irrefl q) hcontr
  · have hcontr := fareyAt_strict hN hgt hs.1.le
    rw [hs.2] at hcontr
    exact (lt_irrefl q) hcontr

private noncomputable def truncatedCuspIntegral (n N k a : ℕ) : ℂ :=
  ∫ y in Icc (partitionCutoffLeft N k a) (partitionCutoffRight N k a), fareyIntegrand n k a y

private theorem truncatedCuspIntegral_eq (n : ℕ) {N k a : ℕ} (hk : k < N) (ha : a < k + 1)
    (hc : Nat.Coprime a (k + 1)) :
    let i := fareyIndex N ((a : ℚ) / (k + 1 : ℕ))
    let q := fareyAt N i
    truncatedCuspIntegral n N k a =
      ∫ y in Icc (-(fareyLeftDen N i : ℝ) / q.den) ((fareyRightDen N i : ℝ) / q.den),
        partitionContourIntegrand n (inverseFordArc q.num q.den y) *
          (1 / ((q.den : ℂ) ^ 2 * laplaceLine y ^ 2)) := by
  have hs := fareyIndex_spec hk ha hc
  have he := fareyRat_reduced hc
  dsimp only
  rw [hs.2, he.1, he.2]
  have hgood : k < N ∧ a < k + 1 ∧ Nat.Coprime a (k + 1) := ⟨hk,ha,hc⟩
  simp only [truncatedCuspIntegral, partitionCutoffLeft, partitionCutoffRight,
    ite_eq_left hgood, fareyIntegrand, cuspAt, dite_eq_left hc, Option.elim_some,
    FordCusp.integrand, FordCusp.point, FordCusp.ofCoprime, Int.cast_natCast]

set_option maxHeartbeats 800000 in
theorem partition_finite_farey_identity (n N : ℕ) (hN : 1 ≤ N) :
    (∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1),
      ∫ y in Icc (partitionCutoffLeft N k a) (partitionCutoffRight N k a), fareyIntegrand n k a y) =
      (Fintype.card (Nat.Partition n) : ℂ) := by
  classical
  change (∑ k ∈ Finset.range N, ∑ a ∈ Finset.range (k + 1), truncatedCuspIntegral n N k a) = _
  calc
    _ = ∑ k ∈ Finset.range N, ∑ a ∈ (Finset.range (k + 1)).filter (fun a => Nat.Coprime a (k + 1)),
        truncatedCuspIntegral n N k a := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro a _
      by_cases h : Nat.Coprime a (k + 1)
      · rw [ite_eq_left h]
      · simp [h, truncatedCuspIntegral, fareyIntegrand, cuspAt]
    _ = _ := by
      rw [Finset.sum_sigma', ← partition_ordered_farey_integral n N hN]
      apply Finset.sum_bij (fun ka _ => fareyIndex N ((ka.2 : ℚ) / (ka.1 + 1 : ℕ)))
      · intro ⟨k,a⟩ hm
        obtain ⟨hk,haa⟩ := Finset.mem_sigma.mp hm
        obtain ⟨ha,hc⟩ := Finset.mem_filter.mp haa
        exact Finset.mem_range.mpr
          (fareyIndex_spec (Finset.mem_range.mp hk) (Finset.mem_range.mp ha) hc).1
      · intro ⟨k,a⟩ hm ⟨j,b⟩ hm' he
        obtain ⟨hk,haa⟩ := Finset.mem_sigma.mp hm
        obtain ⟨ha,hc⟩ := Finset.mem_filter.mp haa
        obtain ⟨hj,hbb⟩ := Finset.mem_sigma.mp hm'
        obtain ⟨hb,hc'⟩ := Finset.mem_filter.mp hbb
        have h1 := (fareyIndex_spec (Finset.mem_range.mp hk) (Finset.mem_range.mp ha) hc).2
        have h2 := (fareyIndex_spec (Finset.mem_range.mp hj) (Finset.mem_range.mp hb) hc').2
        have eqrat := h1.symm.trans ((congrArg (fareyAt N) he).trans h2)
        have hd := congrArg Rat.den eqrat
        have hn := congrArg Rat.num eqrat
        rw [(fareyRat_reduced hc).2, (fareyRat_reduced hc').2] at hd
        rw [(fareyRat_reduced hc).1, (fareyRat_reduced hc').1] at hn
        change k + 1 = j + 1 at hd
        change (a : ℤ) = (b : ℤ) at hn
        have hekj : k = j := by omega
        have heab : a = b := by exact_mod_cast hn
        subst j
        subst b
        rfl
      · intro i hi
        obtain ⟨k,a,hk,ha,hc,he⟩ := fareyAt_cusp_index hN (Finset.mem_range.mp hi)
        exact ⟨⟨k,a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_range.mpr hk,
          Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ha,hc⟩⟩, he⟩
      · intro ⟨k,a⟩ hm
        obtain ⟨hk,haa⟩ := Finset.mem_sigma.mp hm
        obtain ⟨ha,hc⟩ := Finset.mem_filter.mp haa
        exact truncatedCuspIntegral_eq n (Finset.mem_range.mp hk) (Finset.mem_range.mp ha) hc

/-- The full Rademacher series for Mathlib's ordinary partition count. -/
theorem partition_exact_farey_rademacher_series {n : ℕ} (hn : 1 ≤ n) :
    HasSum (fareyRademacherTerm n) (Fintype.card (Nat.Partition n) : ℝ) :=
  partition_hasSum_of_farey_contours hn partitionCutoffLeft partitionCutoffRight
    partitionCutoff_cover (partition_finite_farey_identity n)

#print axioms partitionCutoff_cover
#print axioms partition_finite_farey_identity
#print axioms partition_exact_farey_rademacher_series

end ModeFivePartitions

end

namespace SharpBounds

theorem target_bound : HardyRamanujanPartitionErrorBound (71 / 1000) := by
  apply hardy_ramanujan_error_of_rademacher_series
  intro n hn
  refine ⟨ModeFivePartitions.fareyCoefficient n, ModeFivePartitions.fareyCoefficient_one n,
    ModeFivePartitions.abs_fareyCoefficient_le n, ?_⟩
  exact ModeFivePartitions.partition_exact_farey_rademacher_series (by omega)

end SharpBounds

#print axioms SharpBounds.target_bound

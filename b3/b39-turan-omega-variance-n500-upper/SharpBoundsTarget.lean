module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

namespace OmegaVariancePrefix

def f (i : ℕ) := (i+2).primeFactors.card
def g (i : ℕ) := f i ^ 2

set_option maxHeartbeats 400000 in
theorem checkf0 : (∑ i ∈ Finset.range 32, f (0+i)) = 47 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf32 : (∑ i ∈ Finset.range 32, f (32+i)) = 57 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf64 : (∑ i ∈ Finset.range 32, f (64+i)) = 61 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf96 : (∑ i ∈ Finset.range 32, f (96+i)) = 61 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf128 : (∑ i ∈ Finset.range 32, f (128+i)) = 65 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf160 : (∑ i ∈ Finset.range 32, f (160+i)) = 64 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf192 : (∑ i ∈ Finset.range 32, f (192+i)) = 67 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf224 : (∑ i ∈ Finset.range 32, f (224+i)) = 64 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf256 : (∑ i ∈ Finset.range 32, f (256+i)) = 68 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf288 : (∑ i ∈ Finset.range 32, f (288+i)) = 68 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf320 : (∑ i ∈ Finset.range 32, f (320+i)) = 67 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf352 : (∑ i ∈ Finset.range 32, f (352+i)) = 69 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf384 : (∑ i ∈ Finset.range 32, f (384+i)) = 69 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf416 : (∑ i ∈ Finset.range 32, f (416+i)) = 69 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf448 : (∑ i ∈ Finset.range 32, f (448+i)) = 71 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkf480 : (∑ i ∈ Finset.range 19, f (480+i)) = 41 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

theorem totalf : (∑ i ∈ Finset.range 499, f i) = 1008 := by
  rw [show 499 = 480+19 from rfl, Finset.sum_range_add, checkf480]
  rw [show 480 = 448+32 from rfl, Finset.sum_range_add, checkf448]
  rw [show 448 = 416+32 from rfl, Finset.sum_range_add, checkf416]
  rw [show 416 = 384+32 from rfl, Finset.sum_range_add, checkf384]
  rw [show 384 = 352+32 from rfl, Finset.sum_range_add, checkf352]
  rw [show 352 = 320+32 from rfl, Finset.sum_range_add, checkf320]
  rw [show 320 = 288+32 from rfl, Finset.sum_range_add, checkf288]
  rw [show 288 = 256+32 from rfl, Finset.sum_range_add, checkf256]
  rw [show 256 = 224+32 from rfl, Finset.sum_range_add, checkf224]
  rw [show 224 = 192+32 from rfl, Finset.sum_range_add, checkf192]
  rw [show 192 = 160+32 from rfl, Finset.sum_range_add, checkf160]
  rw [show 160 = 128+32 from rfl, Finset.sum_range_add, checkf128]
  rw [show 128 = 96+32 from rfl, Finset.sum_range_add, checkf96]
  rw [show 96 = 64+32 from rfl, Finset.sum_range_add, checkf64]
  rw [show 64 = 32+32 from rfl, Finset.sum_range_add, checkf32]
  rw [show (∑ i ∈ Finset.range 32, f i) = 47 by simpa only [Nat.zero_add] using checkf0]

set_option maxHeartbeats 400000 in
theorem checkg0 : (∑ i ∈ Finset.range 32, g (0+i)) = 79 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg32 : (∑ i ∈ Finset.range 32, g (32+i)) = 111 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg64 : (∑ i ∈ Finset.range 32, g (64+i)) = 129 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg96 : (∑ i ∈ Finset.range 32, g (96+i)) = 131 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg128 : (∑ i ∈ Finset.range 32, g (128+i)) = 145 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg160 : (∑ i ∈ Finset.range 32, g (160+i)) = 144 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg192 : (∑ i ∈ Finset.range 32, g (192+i)) = 153 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg224 : (∑ i ∈ Finset.range 32, g (224+i)) = 146 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg256 : (∑ i ∈ Finset.range 32, g (256+i)) = 162 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg288 : (∑ i ∈ Finset.range 32, g (288+i)) = 158 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg320 : (∑ i ∈ Finset.range 32, g (320+i)) = 157 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg352 : (∑ i ∈ Finset.range 32, g (352+i)) = 165 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg384 : (∑ i ∈ Finset.range 32, g (384+i)) = 163 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg416 : (∑ i ∈ Finset.range 32, g (416+i)) = 169 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg448 : (∑ i ∈ Finset.range 32, g (448+i)) = 175 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

set_option maxHeartbeats 400000 in
theorem checkg480 : (∑ i ∈ Finset.range 19, g (480+i)) = 97 := by
  norm_num [Finset.sum_range_succ, g, f, ← Nat.toFinset_factors, Nat.primeFactorsList_ofNat,
    List.toFinset_cons, List.toFinset_nil, Finset.card_insert_of_notMem, Finset.card_empty,
    Finset.mem_insert, Finset.notMem_empty]

theorem totalg : (∑ i ∈ Finset.range 499, g i) = 2284 := by
  rw [show 499 = 480+19 from rfl, Finset.sum_range_add, checkg480]
  rw [show 480 = 448+32 from rfl, Finset.sum_range_add, checkg448]
  rw [show 448 = 416+32 from rfl, Finset.sum_range_add, checkg416]
  rw [show 416 = 384+32 from rfl, Finset.sum_range_add, checkg384]
  rw [show 384 = 352+32 from rfl, Finset.sum_range_add, checkg352]
  rw [show 352 = 320+32 from rfl, Finset.sum_range_add, checkg320]
  rw [show 320 = 288+32 from rfl, Finset.sum_range_add, checkg288]
  rw [show 288 = 256+32 from rfl, Finset.sum_range_add, checkg256]
  rw [show 256 = 224+32 from rfl, Finset.sum_range_add, checkg224]
  rw [show 224 = 192+32 from rfl, Finset.sum_range_add, checkg192]
  rw [show 192 = 160+32 from rfl, Finset.sum_range_add, checkg160]
  rw [show 160 = 128+32 from rfl, Finset.sum_range_add, checkg128]
  rw [show 128 = 96+32 from rfl, Finset.sum_range_add, checkg96]
  rw [show 96 = 64+32 from rfl, Finset.sum_range_add, checkg64]
  rw [show 64 = 32+32 from rfl, Finset.sum_range_add, checkg32]
  rw [show (∑ i ∈ Finset.range 32, g i) = 79 by simpa only [Nat.zero_add] using checkg0]

end OmegaVariancePrefix

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/tu/b39-turan-omega-variance-n500-upper/ (exclude .lake/) -/


open Classical

namespace SharpBounds

/-- Normalized Turán Variance (1 / (500 log log 500)) ∑_{n=2}^{500} (ω(n) − log log 500)² ≤ C (`(sum_{n=2}^{500} (omega(n) - log(log 500))^2) / (500 * log(log 500)) <= C  (0.291656...)`). -/
def target_pred (C : ℝ) : Prop :=
  (((Finset.Icc 2 500).sum (fun n => ((((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)).card : ℝ) - Real.log (Real.log 500)) ^ 2))) ≤ C * (500 * Real.log (Real.log 500))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (58331149 / 200000000) := by
  unfold target_pred
  let E (n : ℕ) := ((Finset.Icc 2 n).filter (fun p => Nat.Prime p ∧ p ∣ n)).card
  let y := Real.log (Real.log 500)
  have heq (n : ℕ) (hn : 0 < n) : E n=n.primeFactors.card := by
    unfold E
    congr 1
    ext p
    simp only [Finset.mem_filter,Finset.mem_Icc,Nat.mem_primeFactors_of_ne_zero hn.ne']
    exact ⟨And.right, fun h => ⟨⟨h.1.two_le,Nat.le_of_dvd hn h.2⟩,h⟩⟩
  have hI : Finset.Icc (2:ℕ) 500 = Finset.Ico 2 501 := by
    ext n
    simp only [Finset.mem_Icc,Finset.mem_Ico]
    omega
  have hf : (∑ n ∈ Finset.Icc 2 500,E n) = 1008 := by
    rw [hI,Finset.sum_Ico_eq_sum_range]
    change ∑ n ∈ Finset.range 499,E (2+n) = _
    have h : ∀ n : ℕ, E (2+n) = OmegaVariancePrefix.f n := by
      intro n
      rw [heq _ (by omega),Nat.add_comm]
      rfl
    simpa only [h] using OmegaVariancePrefix.totalf
  have hg : (∑ n ∈ Finset.Icc 2 500,E n^2) = 2284 := by
    rw [hI,Finset.sum_Ico_eq_sum_range]
    change ∑ n ∈ Finset.range 499,E (2+n)^2 = _
    have h : ∀ n : ℕ, E (2+n)^2 = OmegaVariancePrefix.g n := by
      intro n
      rw [heq _ (by omega),Nat.add_comm]
      rfl
    simpa only [h] using OmegaVariancePrefix.totalg
  have hF : (∑ n ∈ Finset.Icc 2 500,(E n:ℝ)) = 1008 := by exact_mod_cast hf
  have hG : (∑ n ∈ Finset.Icc 2 500,(E n:ℝ)^2) = 2284 := by exact_mod_cast hg
  have hs : ∑ n ∈ Finset.Icc 2 500, ((E n:ℝ)-y)^2 = 2284-2*y*1008+499*y^2 := by
    calc
      _ = ∑ n ∈ Finset.Icc 2 500, ((E n:ℝ)^2-2*y*(E n:ℝ)+y^2) := by
        apply Finset.sum_congr rfl
        intro i _
        ring
      _ = _ := by
        simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,
          hF,hG,Finset.sum_const,Nat.card_Icc]
        norm_num [nsmul_eq_mul]
  have logTwolo := Real.sum_range_le_log_div (show (0:ℝ) ≤ (1/3:ℝ) by norm_num)
    (by norm_num : (1/3:ℝ)<1) 16
  have logTwohi := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (1/3:ℝ) by norm_num)
    (by norm_num : (1/3:ℝ)<1) 16
  rw [show ((1+(1/3:ℝ))/(1-(1/3:ℝ))) = (2:ℝ) by norm_num] at logTwolo logTwohi
  norm_num [Finset.sum_range_succ] at logTwolo logTwohi
  have log500 : Real.log (500:ℝ) = (8:ℝ)*Real.log 2+Real.log (125/64:ℝ) := by
    rw [show (500:ℝ) = (2:ℝ)^8*(125/64:ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have log500lo := Real.sum_range_le_log_div (show (0:ℝ) ≤ (61/189:ℝ) by norm_num)
    (by norm_num : (61/189:ℝ)<1) 16
  have log500hi := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (61/189:ℝ) by norm_num)
    (by norm_num : (61/189:ℝ)<1) 16
  rw [show ((1+(61/189:ℝ))/(1-(61/189:ℝ))) = (125/64:ℝ) by norm_num] at log500lo log500hi
  norm_num [Finset.sum_range_succ] at log500lo log500hi
  have logLo : Real.log (310730404921/50000000000:ℝ) = (2:ℝ)*Real.log 2+Real.log (310730404921/200000000000:ℝ) := by
    rw [show (310730404921/50000000000:ℝ) = (2:ℝ)^2*(310730404921/200000000000:ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have logLolo := Real.sum_range_le_log_div (show (0:ℝ) ≤ (110730404921/510730404921:ℝ) by norm_num)
    (by norm_num : (110730404921/510730404921:ℝ)<1) 16
  have logLohi := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (110730404921/510730404921:ℝ) by norm_num)
    (by norm_num : (110730404921/510730404921:ℝ)<1) 16
  rw [show ((1+(110730404921/510730404921:ℝ))/(1-(110730404921/510730404921:ℝ))) = (310730404921/200000000000:ℝ) by norm_num] at logLolo logLohi
  norm_num [Finset.sum_range_succ] at logLolo logLohi
  have logHi : Real.log (621460809843/100000000000:ℝ) = (2:ℝ)*Real.log 2+Real.log (621460809843/400000000000:ℝ) := by
    rw [show (621460809843/100000000000:ℝ) = (2:ℝ)^2*(621460809843/400000000000:ℝ) by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
    norm_num
  have logHilo := Real.sum_range_le_log_div (show (0:ℝ) ≤ (221460809843/1021460809843:ℝ) by norm_num)
    (by norm_num : (221460809843/1021460809843:ℝ)<1) 16
  have logHihi := Real.log_div_le_sum_range_add (show (0:ℝ) ≤ (221460809843/1021460809843:ℝ) by norm_num)
    (by norm_num : (221460809843/1021460809843:ℝ)<1) 16
  rw [show ((1+(221460809843/1021460809843:ℝ))/(1-(221460809843/1021460809843:ℝ))) = (621460809843/400000000000:ℝ) by norm_num] at logHilo logHihi
  norm_num [Finset.sum_range_succ] at logHilo logHihi
  have hlog500l : (310730404921/50000000000:ℝ) ≤ Real.log 500 := by linarith only [log500,log500lo,logTwolo]
  have hlog500h : Real.log 500 ≤ (621460809843/100000000000:ℝ) := by linarith only [log500,log500hi,logTwohi]
  have hyl : (365380533/200000000:ℝ) ≤ y := by
    have h := Real.log_le_log (by norm_num : (0:ℝ) < 310730404921/50000000000) hlog500l
    change Real.log (310730404921/50000000000:ℝ) ≤ y at h
    linarith only [h,logLo,logLolo,logTwolo]
  have hyu : y ≤ (1826902667/1000000000:ℝ) := by
    have hpos : 0 < Real.log 500 := Real.log_pos (by norm_num)
    have h := Real.log_le_log hpos hlog500h
    change y ≤ Real.log (621460809843/100000000000:ℝ) at h
    linarith only [h,logHi,logHihi,logTwohi]
  change (∑ n ∈ Finset.Icc 2 500, ((E n:ℝ)-y)^2) ≤ (58331149/200000000:ℝ)*(500*y)
  rw [hs]
  have hT : (y-(365380533/200000000:ℝ))*(499*(y+(365380533/200000000:ℝ))-2*1008-500*(58331149/200000000:ℝ)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith only [hyl]) (by linarith only [hyu])
  nlinarith only [hT]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

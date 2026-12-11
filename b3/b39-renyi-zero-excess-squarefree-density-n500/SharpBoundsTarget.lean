module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Simproc.Factors

@[expose] public section

namespace RenyiSquarefreeCertificate

def f (i : ℕ) : ℕ := if Squarefree (i+1) then 1 else 0

set_option maxHeartbeats 400000 in
theorem block0 : (∑ n ∈ Finset.range 25, f (0+n)) = 16 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block25 : (∑ n ∈ Finset.range 25, f (25+n)) = 15 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block50 : (∑ n ∈ Finset.range 25, f (50+n)) = 16 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block75 : (∑ n ∈ Finset.range 25, f (75+n)) = 14 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block100 : (∑ n ∈ Finset.range 25, f (100+n)) = 16 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block125 : (∑ n ∈ Finset.range 25, f (125+n)) = 15 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block150 : (∑ n ∈ Finset.range 25, f (150+n)) = 14 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block175 : (∑ n ∈ Finset.range 25, f (175+n)) = 16 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block200 : (∑ n ∈ Finset.range 25, f (200+n)) = 17 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block225 : (∑ n ∈ Finset.range 25, f (225+n)) = 14 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block250 : (∑ n ∈ Finset.range 25, f (250+n)) = 16 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block275 : (∑ n ∈ Finset.range 25, f (275+n)) = 14 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block300 : (∑ n ∈ Finset.range 25, f (300+n)) = 16 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block325 : (∑ n ∈ Finset.range 25, f (325+n)) = 14 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block350 : (∑ n ∈ Finset.range 25, f (350+n)) = 14 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block375 : (∑ n ∈ Finset.range 25, f (375+n)) = 16 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block400 : (∑ n ∈ Finset.range 25, f (400+n)) = 15 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block425 : (∑ n ∈ Finset.range 25, f (425+n)) = 17 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block450 : (∑ n ∈ Finset.range 25, f (450+n)) = 17 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

set_option maxHeartbeats 400000 in
theorem block475 : (∑ n ∈ Finset.range 25, f (475+n)) = 14 := by
  norm_num only [Finset.sum_range_succ,Finset.sum_range_zero,f,Nat.squarefree_iff_nodup_primeFactorsList,
    Nat.primeFactorsList_ofNat,List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil]
  norm_num

theorem complete : (∑ n ∈ Finset.range 500, f n) = 306 := by
  rw [show 500 = 475+25 from rfl, Finset.sum_range_add, block475]
  rw [show 475 = 450+25 from rfl, Finset.sum_range_add, block450]
  rw [show 450 = 425+25 from rfl, Finset.sum_range_add, block425]
  rw [show 425 = 400+25 from rfl, Finset.sum_range_add, block400]
  rw [show 400 = 375+25 from rfl, Finset.sum_range_add, block375]
  rw [show 375 = 350+25 from rfl, Finset.sum_range_add, block350]
  rw [show 350 = 325+25 from rfl, Finset.sum_range_add, block325]
  rw [show 325 = 300+25 from rfl, Finset.sum_range_add, block300]
  rw [show 300 = 275+25 from rfl, Finset.sum_range_add, block275]
  rw [show 275 = 250+25 from rfl, Finset.sum_range_add, block250]
  rw [show 250 = 225+25 from rfl, Finset.sum_range_add, block225]
  rw [show 225 = 200+25 from rfl, Finset.sum_range_add, block200]
  rw [show 200 = 175+25 from rfl, Finset.sum_range_add, block175]
  rw [show 175 = 150+25 from rfl, Finset.sum_range_add, block150]
  rw [show 150 = 125+25 from rfl, Finset.sum_range_add, block125]
  rw [show 125 = 100+25 from rfl, Finset.sum_range_add, block100]
  rw [show 100 = 75+25 from rfl, Finset.sum_range_add, block75]
  rw [show 75 = 50+25 from rfl, Finset.sum_range_add, block50]
  rw [show 50 = 25+25 from rfl, Finset.sum_range_add, block25]
  rw [show (∑ n ∈ Finset.range 25, f n) = 16 by simpa only [Nat.zero_add] using block0]

end RenyiSquarefreeCertificate

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/re/b39-renyi-zero-excess-squarefree-density-n500/ (exclude .lake/) -/


namespace SharpBounds

/-- Rényi Zero-Multiplicity-Excess Density #{1 ≤ n ≤ 500 : Ω(n) = ω(n)} / 500 ≥ C (`|{1 <= n <= 500 : Squarefree(n)}| / 500 >= C  (306 / 500 = 0.612 vs 6/pi^2 = 0.607927...)`). -/
def target_pred (C : ℝ) : Prop :=
  C * 500 ≤ ((((Finset.Icc 1 500).filter Squarefree).card : ℕ) : ℝ)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 400000 in
theorem target_bound : target_pred (153 / 250) := by
  unfold target_pred
  have hCard : ((Finset.Icc (1:ℕ) 500).filter Squarefree).card = 306 := by
    rw [Finset.card_filter, show Finset.Icc (1:ℕ) 500 = Finset.Ico 1 501 by
      ext n; simp only [Finset.mem_Icc,Finset.mem_Ico]; omega, Finset.sum_Ico_eq_sum_range]
    have H (n : ℕ) : (if Squarefree (1+n) then 1 else 0) = RenyiSquarefreeCertificate.f n := by
      rw [Nat.add_comm]
      rfl
    simpa only [H] using RenyiSquarefreeCertificate.complete
  rw [hCard]
  norm_num

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

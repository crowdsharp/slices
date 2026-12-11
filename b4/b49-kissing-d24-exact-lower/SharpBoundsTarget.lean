import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring.Basic
import Mathlib.Algebra.BigOperators.Fin

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ki/b49-kissing-d24-exact-lower/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for the kissing number `τ_24 ≥ C`:
    existence of `M` unit vectors in `ℝ^24` (`C ≤ M`) with pairwise inner products `≤ 1/2`
    (equivalently pairwise Euclidean distance `≥ 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∃ (M : ℕ) (v : Fin M → Fin 24 → ℝ),
    C ≤ (M : ℝ) ∧
    (∀ i : Fin M, (∑ k : Fin 24, (v i k) ^ 2) = 1) ∧
    (∀ i j : Fin M, i ≠ j → (∑ k : Fin 24, v i k * v j k) ≤ (1 : ℝ) / 2)

private theorem int_sq_ge_one {a : ℤ} (ha : a ≠ 0) : 1 ≤ a^2 := by
  rcases lt_or_gt_of_ne ha with h|h
  · nlinarith only [mul_nonneg (show 0 ≤ -a-1 by omega)
      (show 0 ≤ -a+1 by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ a-1 by omega) (show 0 ≤ a+1 by omega)]

private theorem int_sq_ge_four {a : ℤ} (he : a % 2 = 0) (ha : a ≠ 0) : 4 ≤ a^2 := by
  rcases lt_or_gt_of_ne ha with h|h
  · nlinarith only [mul_nonneg (show 0 ≤ -a-2 by omega) (show 0 ≤ -a+2 by omega)]
  · nlinarith only [mul_nonneg (show 0 ≤ a-2 by omega) (show 0 ≤ a+2 by omega)]

private theorem even_norm_lower {n : ℕ} (z : Fin n → ℤ)
    (hnz : z ≠ 0) (heven : ∀ i, (z i)%2=0) (hsum : (∑ i, z i)%4=0) :
    8 ≤ ∑ i, (z i)^2 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, z i ≠ 0 := by
    by_contra h
    apply hnz
    ext a
    by_contra ha
    exact h ⟨a,ha⟩
  by_cases hj : ∃ j, j≠i ∧ z j≠0
  · obtain ⟨j,hji,hj⟩ := hj
    have h0 := int_sq_ge_four (heven i) hi
    have h1 := int_sq_ge_four (heven j) hj
    have hh : ({i,j} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have ht := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (z i)^2) hh
      (fun a _ _ => sq_nonneg (z a))
    rw [Finset.sum_pair hji.symm] at ht
    omega
  · have hn : ∀ j, j≠i → z j=0 := fun j h => not_not.mp (fun hz => hj ⟨j,h,hz⟩)
    have hs : (∑ j, z j) = z i :=
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (fun j _ hj' => hn j hj')
    rw [hs] at hsum
    have h0 := Finset.single_le_sum (f := fun i => (z i)^2)
      (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)
    have h1 : 16 ≤ (z i)^2 := by
      rcases lt_or_gt_of_ne hi with h|h
      · nlinarith only [mul_nonneg (show 0 ≤ -z i-4 by omega) (show 0 ≤ -z i+4 by omega)]
      · nlinarith only [mul_nonneg (show 0 ≤ z i-4 by omega) (show 0 ≤ z i+4 by omega)]
    omega

private theorem normalized_kissing {M d : ℕ} (v : Fin M → Fin d → ℤ)
    (hn : ∀ i, ∑ k, (v i k)^2 = 32)
    (hd : ∀ i j, i≠j → 32 ≤ ∑ k, (v i k-v j k)^2) :
    ∃ w : Fin M → Fin d → ℝ,
      (∀ i, ∑ k, (w i k)^2 = 1) ∧
      (∀ i j, i≠j → (∑ k, w i k*w j k) ≤ 1/2) := by
  let w (i : Fin M) (k : Fin d) : ℝ := (v i k:ℝ)/Real.sqrt 32
  have hn32 : (Real.sqrt 32)^2=32 := Real.sq_sqrt (by norm_num)
  have hW (i : Fin M) : ∑ k, (w i k)^2=1 := by
    have hreal : (∑ k, (v i k:ℝ)^2)=32 := by
      have h := congrArg (fun n : ℤ => (n:ℝ)) (hn i)
      push_cast at h
      exact h
    unfold w
    simp_rw [div_pow,hn32,div_eq_mul_inv]
    rw [← Finset.sum_mul,hreal]
    norm_num
  refine ⟨w,hW,?_⟩
  intro i j hne
  have hr : (32:ℝ) ≤ ∑ k, ((v i k:ℝ)-(v j k:ℝ))^2 := by
    have h : ((32:ℤ):ℝ) ≤ ((∑ k, (v i k-v j k)^2 : ℤ):ℝ) := by
      exact_mod_cast hd i j hne
    push_cast at h
    exact h
  have hwDist : 1 ≤ ∑ k, (w i k-w j k)^2 := by
    unfold w
    simp_rw [← sub_div,div_pow,hn32,div_eq_mul_inv]
    rw [← Finset.sum_mul]
    linarith only [hr]
  have hs : (∑ k, (w i k-w j k)^2) =
      (∑ k, (w i k)^2)-2*(∑ k, w i k*w j k)+(∑ k, (w j k)^2) := by
    simp_rw [sub_sq,mul_assoc,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum]
  rw [hs,hW,hW] at hwDist
  linarith only [hwDist]
private def xorEncode : List ℕ → ℕ → ℕ
  | [], _ => 0
  | a::as, w => (if w.testBit 0 then a else 0) ^^^ xorEncode as (w >>> 1)

private theorem encode_xor (g : List ℕ) (a b : ℕ) :
    xorEncode g (a ^^^ b) = xorEncode g a ^^^ xorEncode g b := by
  induction g generalizing a b with
  | nil => simp only [xorEncode,Nat.zero_xor]
  | cons c cs ih =>
    have hshift : (a ^^^ b) >>> 1 = (a >>> 1) ^^^ (b >>> 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      simp only [Nat.testBit_xor,Nat.testBit_shiftRight]
    rw [xorEncode,xorEncode,xorEncode,hshift,ih,Nat.testBit_xor]
    cases ha : a.testBit 0 <;> cases hb : b.testBit 0 <;>
      simp only [Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,
        Bool.false_eq_true,ite_false,ite_true,Nat.zero_xor,Nat.xor_assoc]
    · rw [← Nat.xor_assoc (xorEncode cs (a >>> 1)) c,
        Nat.xor_comm (xorEncode cs (a >>> 1)) c, Nat.xor_assoc]
    · rw [← Nat.xor_assoc (xorEncode cs (a >>> 1)) c,
        Nat.xor_comm (xorEncode cs (a >>> 1)) c,
        Nat.xor_assoc c (xorEncode cs (a >>> 1)),
        ← Nat.xor_assoc c c, Nat.xor_self, Nat.zero_xor]

private def golay (w : ℕ) :=
  xorEncode [8391395,8394182,8399756,8410904,8433200,8477792,8566976,
    8745344,9102080,9815552,11242496,14096384] w

private def bit (w : ℕ) (i : Fin 24) : ℤ :=
  if (golay w).testBit i.val then 1 else 0

private def weight (w : ℕ) : ℤ := ∑ i, bit w i

private def leech (z : Fin 24 → ℤ) : Prop :=
  ∃ m : ℤ, (m=0 ∨ m=1) ∧ (∀ i, z i % 2=m) ∧ (∑ i, z i) % 8=4*m ∧
    ∃ w : Fin 4096, ∀ i, ((z i-m)/2)%2 = bit w.val i

private theorem golay_zero (i : Fin 24) : bit 0 i = 0 := by
  have h : golay 0=0 := by decide
  simp only [bit,h,Nat.zero_testBit,Bool.false_eq_true,ite_false]

private theorem golay_all (i : Fin 24) : bit 3189 i = 1 := by
  revert i
  decide +kernel

private theorem bit_bound (w : ℕ) (i : Fin 24) : bit w i = 0 ∨ bit w i = 1 := by
  unfold bit
  split <;> omega

private theorem bit_xor (a b : ℕ) (i : Fin 24) :
    bit (a ^^^ b) i = (bit a i + bit b i) % 2 := by
  have h : (golay (a ^^^ b)).testBit i.val =
      ((golay a).testBit i.val ^^ (golay b).testBit i.val) := by
    simp only [golay,encode_xor,Nat.testBit_xor]
  cases ha : (golay a).testBit i.val <;> cases hb : (golay b).testBit i.val <;>
    simp only [bit,h,ha,hb] <;> decide

set_option maxRecDepth 8192 in
private theorem verify_weights_0 (j : Fin 64) :
    weight (0*64+j.val) % 4=0 ∧ (0*64+j.val ≠ 0 → 8 ≤ weight (0*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_1 (j : Fin 64) :
    weight (1*64+j.val) % 4=0 ∧ (1*64+j.val ≠ 0 → 8 ≤ weight (1*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_2 (j : Fin 64) :
    weight (2*64+j.val) % 4=0 ∧ (2*64+j.val ≠ 0 → 8 ≤ weight (2*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_3 (j : Fin 64) :
    weight (3*64+j.val) % 4=0 ∧ (3*64+j.val ≠ 0 → 8 ≤ weight (3*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_4 (j : Fin 64) :
    weight (4*64+j.val) % 4=0 ∧ (4*64+j.val ≠ 0 → 8 ≤ weight (4*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_5 (j : Fin 64) :
    weight (5*64+j.val) % 4=0 ∧ (5*64+j.val ≠ 0 → 8 ≤ weight (5*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_6 (j : Fin 64) :
    weight (6*64+j.val) % 4=0 ∧ (6*64+j.val ≠ 0 → 8 ≤ weight (6*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_7 (j : Fin 64) :
    weight (7*64+j.val) % 4=0 ∧ (7*64+j.val ≠ 0 → 8 ≤ weight (7*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_8 (j : Fin 64) :
    weight (8*64+j.val) % 4=0 ∧ (8*64+j.val ≠ 0 → 8 ≤ weight (8*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_9 (j : Fin 64) :
    weight (9*64+j.val) % 4=0 ∧ (9*64+j.val ≠ 0 → 8 ≤ weight (9*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_10 (j : Fin 64) :
    weight (10*64+j.val) % 4=0 ∧ (10*64+j.val ≠ 0 → 8 ≤ weight (10*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_11 (j : Fin 64) :
    weight (11*64+j.val) % 4=0 ∧ (11*64+j.val ≠ 0 → 8 ≤ weight (11*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_12 (j : Fin 64) :
    weight (12*64+j.val) % 4=0 ∧ (12*64+j.val ≠ 0 → 8 ≤ weight (12*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_13 (j : Fin 64) :
    weight (13*64+j.val) % 4=0 ∧ (13*64+j.val ≠ 0 → 8 ≤ weight (13*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_14 (j : Fin 64) :
    weight (14*64+j.val) % 4=0 ∧ (14*64+j.val ≠ 0 → 8 ≤ weight (14*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_15 (j : Fin 64) :
    weight (15*64+j.val) % 4=0 ∧ (15*64+j.val ≠ 0 → 8 ≤ weight (15*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_16 (j : Fin 64) :
    weight (16*64+j.val) % 4=0 ∧ (16*64+j.val ≠ 0 → 8 ≤ weight (16*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_17 (j : Fin 64) :
    weight (17*64+j.val) % 4=0 ∧ (17*64+j.val ≠ 0 → 8 ≤ weight (17*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_18 (j : Fin 64) :
    weight (18*64+j.val) % 4=0 ∧ (18*64+j.val ≠ 0 → 8 ≤ weight (18*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_19 (j : Fin 64) :
    weight (19*64+j.val) % 4=0 ∧ (19*64+j.val ≠ 0 → 8 ≤ weight (19*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_20 (j : Fin 64) :
    weight (20*64+j.val) % 4=0 ∧ (20*64+j.val ≠ 0 → 8 ≤ weight (20*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_21 (j : Fin 64) :
    weight (21*64+j.val) % 4=0 ∧ (21*64+j.val ≠ 0 → 8 ≤ weight (21*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_22 (j : Fin 64) :
    weight (22*64+j.val) % 4=0 ∧ (22*64+j.val ≠ 0 → 8 ≤ weight (22*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_23 (j : Fin 64) :
    weight (23*64+j.val) % 4=0 ∧ (23*64+j.val ≠ 0 → 8 ≤ weight (23*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_24 (j : Fin 64) :
    weight (24*64+j.val) % 4=0 ∧ (24*64+j.val ≠ 0 → 8 ≤ weight (24*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_25 (j : Fin 64) :
    weight (25*64+j.val) % 4=0 ∧ (25*64+j.val ≠ 0 → 8 ≤ weight (25*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_26 (j : Fin 64) :
    weight (26*64+j.val) % 4=0 ∧ (26*64+j.val ≠ 0 → 8 ≤ weight (26*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_27 (j : Fin 64) :
    weight (27*64+j.val) % 4=0 ∧ (27*64+j.val ≠ 0 → 8 ≤ weight (27*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_28 (j : Fin 64) :
    weight (28*64+j.val) % 4=0 ∧ (28*64+j.val ≠ 0 → 8 ≤ weight (28*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_29 (j : Fin 64) :
    weight (29*64+j.val) % 4=0 ∧ (29*64+j.val ≠ 0 → 8 ≤ weight (29*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_30 (j : Fin 64) :
    weight (30*64+j.val) % 4=0 ∧ (30*64+j.val ≠ 0 → 8 ≤ weight (30*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_31 (j : Fin 64) :
    weight (31*64+j.val) % 4=0 ∧ (31*64+j.val ≠ 0 → 8 ≤ weight (31*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_32 (j : Fin 64) :
    weight (32*64+j.val) % 4=0 ∧ (32*64+j.val ≠ 0 → 8 ≤ weight (32*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_33 (j : Fin 64) :
    weight (33*64+j.val) % 4=0 ∧ (33*64+j.val ≠ 0 → 8 ≤ weight (33*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_34 (j : Fin 64) :
    weight (34*64+j.val) % 4=0 ∧ (34*64+j.val ≠ 0 → 8 ≤ weight (34*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_35 (j : Fin 64) :
    weight (35*64+j.val) % 4=0 ∧ (35*64+j.val ≠ 0 → 8 ≤ weight (35*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_36 (j : Fin 64) :
    weight (36*64+j.val) % 4=0 ∧ (36*64+j.val ≠ 0 → 8 ≤ weight (36*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_37 (j : Fin 64) :
    weight (37*64+j.val) % 4=0 ∧ (37*64+j.val ≠ 0 → 8 ≤ weight (37*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_38 (j : Fin 64) :
    weight (38*64+j.val) % 4=0 ∧ (38*64+j.val ≠ 0 → 8 ≤ weight (38*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_39 (j : Fin 64) :
    weight (39*64+j.val) % 4=0 ∧ (39*64+j.val ≠ 0 → 8 ≤ weight (39*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_40 (j : Fin 64) :
    weight (40*64+j.val) % 4=0 ∧ (40*64+j.val ≠ 0 → 8 ≤ weight (40*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_41 (j : Fin 64) :
    weight (41*64+j.val) % 4=0 ∧ (41*64+j.val ≠ 0 → 8 ≤ weight (41*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_42 (j : Fin 64) :
    weight (42*64+j.val) % 4=0 ∧ (42*64+j.val ≠ 0 → 8 ≤ weight (42*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_43 (j : Fin 64) :
    weight (43*64+j.val) % 4=0 ∧ (43*64+j.val ≠ 0 → 8 ≤ weight (43*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_44 (j : Fin 64) :
    weight (44*64+j.val) % 4=0 ∧ (44*64+j.val ≠ 0 → 8 ≤ weight (44*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_45 (j : Fin 64) :
    weight (45*64+j.val) % 4=0 ∧ (45*64+j.val ≠ 0 → 8 ≤ weight (45*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_46 (j : Fin 64) :
    weight (46*64+j.val) % 4=0 ∧ (46*64+j.val ≠ 0 → 8 ≤ weight (46*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_47 (j : Fin 64) :
    weight (47*64+j.val) % 4=0 ∧ (47*64+j.val ≠ 0 → 8 ≤ weight (47*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_48 (j : Fin 64) :
    weight (48*64+j.val) % 4=0 ∧ (48*64+j.val ≠ 0 → 8 ≤ weight (48*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_49 (j : Fin 64) :
    weight (49*64+j.val) % 4=0 ∧ (49*64+j.val ≠ 0 → 8 ≤ weight (49*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_50 (j : Fin 64) :
    weight (50*64+j.val) % 4=0 ∧ (50*64+j.val ≠ 0 → 8 ≤ weight (50*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_51 (j : Fin 64) :
    weight (51*64+j.val) % 4=0 ∧ (51*64+j.val ≠ 0 → 8 ≤ weight (51*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_52 (j : Fin 64) :
    weight (52*64+j.val) % 4=0 ∧ (52*64+j.val ≠ 0 → 8 ≤ weight (52*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_53 (j : Fin 64) :
    weight (53*64+j.val) % 4=0 ∧ (53*64+j.val ≠ 0 → 8 ≤ weight (53*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_54 (j : Fin 64) :
    weight (54*64+j.val) % 4=0 ∧ (54*64+j.val ≠ 0 → 8 ≤ weight (54*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_55 (j : Fin 64) :
    weight (55*64+j.val) % 4=0 ∧ (55*64+j.val ≠ 0 → 8 ≤ weight (55*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_56 (j : Fin 64) :
    weight (56*64+j.val) % 4=0 ∧ (56*64+j.val ≠ 0 → 8 ≤ weight (56*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_57 (j : Fin 64) :
    weight (57*64+j.val) % 4=0 ∧ (57*64+j.val ≠ 0 → 8 ≤ weight (57*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_58 (j : Fin 64) :
    weight (58*64+j.val) % 4=0 ∧ (58*64+j.val ≠ 0 → 8 ≤ weight (58*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_59 (j : Fin 64) :
    weight (59*64+j.val) % 4=0 ∧ (59*64+j.val ≠ 0 → 8 ≤ weight (59*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_60 (j : Fin 64) :
    weight (60*64+j.val) % 4=0 ∧ (60*64+j.val ≠ 0 → 8 ≤ weight (60*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_61 (j : Fin 64) :
    weight (61*64+j.val) % 4=0 ∧ (61*64+j.val ≠ 0 → 8 ≤ weight (61*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_62 (j : Fin 64) :
    weight (62*64+j.val) % 4=0 ∧ (62*64+j.val ≠ 0 → 8 ≤ weight (62*64+j.val)) := by
  revert j
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_weights_63 (j : Fin 64) :
    weight (63*64+j.val) % 4=0 ∧ (63*64+j.val ≠ 0 → 8 ≤ weight (63*64+j.val)) := by
  revert j
  decide +kernel

private theorem verify_weights (i j : Fin 64) :
    weight (i.val*64+j.val) % 4=0 ∧
      (i.val*64+j.val ≠ 0 → 8 ≤ weight (i.val*64+j.val)) := by
  fin_cases i
  · exact verify_weights_0 j
  · exact verify_weights_1 j
  · exact verify_weights_2 j
  · exact verify_weights_3 j
  · exact verify_weights_4 j
  · exact verify_weights_5 j
  · exact verify_weights_6 j
  · exact verify_weights_7 j
  · exact verify_weights_8 j
  · exact verify_weights_9 j
  · exact verify_weights_10 j
  · exact verify_weights_11 j
  · exact verify_weights_12 j
  · exact verify_weights_13 j
  · exact verify_weights_14 j
  · exact verify_weights_15 j
  · exact verify_weights_16 j
  · exact verify_weights_17 j
  · exact verify_weights_18 j
  · exact verify_weights_19 j
  · exact verify_weights_20 j
  · exact verify_weights_21 j
  · exact verify_weights_22 j
  · exact verify_weights_23 j
  · exact verify_weights_24 j
  · exact verify_weights_25 j
  · exact verify_weights_26 j
  · exact verify_weights_27 j
  · exact verify_weights_28 j
  · exact verify_weights_29 j
  · exact verify_weights_30 j
  · exact verify_weights_31 j
  · exact verify_weights_32 j
  · exact verify_weights_33 j
  · exact verify_weights_34 j
  · exact verify_weights_35 j
  · exact verify_weights_36 j
  · exact verify_weights_37 j
  · exact verify_weights_38 j
  · exact verify_weights_39 j
  · exact verify_weights_40 j
  · exact verify_weights_41 j
  · exact verify_weights_42 j
  · exact verify_weights_43 j
  · exact verify_weights_44 j
  · exact verify_weights_45 j
  · exact verify_weights_46 j
  · exact verify_weights_47 j
  · exact verify_weights_48 j
  · exact verify_weights_49 j
  · exact verify_weights_50 j
  · exact verify_weights_51 j
  · exact verify_weights_52 j
  · exact verify_weights_53 j
  · exact verify_weights_54 j
  · exact verify_weights_55 j
  · exact verify_weights_56 j
  · exact verify_weights_57 j
  · exact verify_weights_58 j
  · exact verify_weights_59 j
  · exact verify_weights_60 j
  · exact verify_weights_61 j
  · exact verify_weights_62 j
  · exact verify_weights_63 j
private theorem weight_cases (w : Fin 4096) :
    weight w.val % 4 = 0 ∧ (w.val ≠ 0 → 8 ≤ weight w.val) := by
  have h := verify_weights ⟨w.val/64,by omega⟩ ⟨w.val%64,by omega⟩
  have he : w.val/64*64+w.val%64=w.val := by omega
  rwa [he] at h

private theorem bits_injective {a b : Fin 4096} (h : ∀ i, bit a.val i = bit b.val i) : a=b := by
  let c : Fin 4096 := ⟨a.val ^^^ b.val, Nat.xor_lt_two_pow (n:=12) a.isLt b.isLt⟩
  have he (i : Fin 24) : bit c.val i=0 := by rw [show c.val = _ from rfl,bit_xor,h]; omega
  have hz : weight c.val=0 := by unfold weight; simp only [he,Finset.sum_const_zero]
  have hc : c.val=0 := by
    by_contra hn
    have hb := (weight_cases c).2 hn
    omega
  have hcc : a.val ^^^ b.val = 0 := hc
  apply Fin.ext
  have hh := congrArg (fun x => x ^^^ b.val) hcc
  simpa only [Nat.xor_assoc,Nat.xor_self,Nat.xor_zero,Nat.zero_xor] using hh

private theorem leech_sub {x y : Fin 24 → ℤ} (hx : leech x) (hy : leech y) :
    leech (fun i => x i-y i) := by
  obtain ⟨m,hm,hxm,hxs,a,hxa⟩ := hx
  obtain ⟨n,hn,hyn,hys,b,hyb⟩ := hy
  let k := (m-n)%2
  let d := (m-n)/2
  let c : Fin 4096 := ⟨a.val ^^^ b.val,Nat.xor_lt_two_pow (n:=12) a.isLt b.isLt⟩
  let e : Fin 4096 := if d%2=0 then c else
    ⟨c.val ^^^ 3189,Nat.xor_lt_two_pow (n:=12) c.isLt (by decide)⟩
  refine ⟨k,by dsimp [k]; omega,fun i => ?_,?_,e,fun i => ?_⟩
  · have hx := hxm i
    have hy := hyn i
    dsimp [k]
    omega
  · rw [Finset.sum_sub_distrib]
    dsimp [k]
    omega
  · have h := bit_xor a.val b.val i
    change bit c.val i = _ at h
    have hc : bit e.val i = (bit a.val i + bit b.val i + d) % 2 := by
      by_cases hd : d%2=0
      · simp only [e,hd,ite_true,h]
        omega
      · simp only [e,hd,ite_false,bit_xor (c.val) 3189 i,golay_all,h]
        omega
    rw [hc]
    have hquot : (x i-y i-k)/2=(x i-m)/2-(y i-n)/2+d := by
      have hx := hxm i
      have hy := hyn i
      dsimp [k,d]
      omega
    rw [hquot]
    have ha := hxa i
    have hb := hyb i
    omega

private theorem leech_min {z : Fin 24 → ℤ} (hz : leech z) (hz0 : z ≠ fun _ => 0) :
    32 ≤ ∑ i, (z i)^2 := by
  obtain ⟨_,rfl|rfl,hpar,hs,w,hcode⟩ := hz
  · let u (i : Fin 24) := z i / 2
    have hu (i : Fin 24) : z i = 2*u i := by
      have hp := hpar i
      dsimp [u]
      omega
    have hnorm : (∑ i, (z i)^2) = 4*(∑ i, (u i)^2) := by
      simp_rw [hu,mul_pow,← Finset.mul_sum]
      norm_num
    rw [hnorm]
    have hbits (i : Fin 24) : u i % 2 = bit w.val i := by simpa only [sub_zero] using hcode i
    by_cases hw : w.val=0
    · change (4*8:ℤ) ≤ 4*(∑ i, (u i)^2)
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply even_norm_lower
      · intro h
        apply hz0
        funext i
        rw [hu,show u i=0 from congrFun h i,mul_zero]
      · intro i
        rw [hbits,hw,golay_zero]
      · have ht : (∑ i, z i) = 2*(∑ i, u i) := by simp_rw [hu,← Finset.mul_sum]
        rw [ht] at hs
        omega
    · have hsum : weight w.val ≤ ∑ i, (u i)^2 := by
        apply Finset.sum_le_sum
        intro i _
        rcases bit_bound w.val i with he|he
        · rw [he]
          exact sq_nonneg _
        · rw [he]
          apply int_sq_ge_one
          intro hz
          have hh := hbits i
          rw [hz,he] at hh
          omega
      have hw8 := (weight_cases w).2 hw
      omega
  · have hnon (i : Fin 24) : z i ≠ 0 := by
      have hp := hpar i
      omega
    have hsq (i : Fin 24) : 1 ≤ (z i)^2 := int_sq_ge_one (hnon i)
    by_cases hbig : ∃ i, z i ≠ 1 ∧ z i ≠ -1
    · obtain ⟨i,hi,hj⟩ := hbig
      have h9 : 9 ≤ (z i)^2 := by
        have hp := hpar i
        rcases lt_or_ge (z i) 0 with hn|hn
        · nlinarith only [mul_nonneg (show 0 ≤ -z i-3 by omega) (show 0 ≤ -z i+3 by omega)]
        · nlinarith only [mul_nonneg (show 0 ≤ z i-3 by omega) (show 0 ≤ z i+3 by omega)]
      have he := Finset.single_le_sum (f := fun j => (z j)^2-1)
        (fun j _ => sub_nonneg.mpr (hsq j)) (Finset.mem_univ i)
      rw [Finset.sum_sub_distrib] at he
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at he
      omega
    · have hp (i : Fin 24) : z i=1-2*bit w.val i := by
        have hb := hcode i
        have he : z i=1 ∨ z i = -1 := by
          by_contra hn
          push Not at hn
          exact hbig ⟨i,hn⟩
        rcases he with h|h <;> omega
      have ht : (∑ i, z i) = 24 - 2*weight w.val := by
        simp only [hp,weight,Finset.sum_sub_distrib,← Finset.mul_sum,Finset.sum_const,
          Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
        rfl
      rw [ht] at hs
      have hw := (weight_cases w).1
      omega
private def octs0 : Array ℕ := #[1,2,3,4,5,6,7,8,10,11,12,14,15,16,17,19,20,22,23,24,27,28,29,30,31,32,33,34,35,38,39,40,41,43,44,45,46,48,54,56,58,60,61,62,63,64,65,66]

private def octs1 : Array ℕ := #[68,70,71,76,78,80,81,82,83,86,87,88,89,90,92,93,95,96,103,108,111,112,113,116,120,122,123,124,126,127,128,130,132,135,136,140,142,143,147,152,153,156,159,160,161,162,163,164]

private def octs2 : Array ℕ := #[165,166,167,169,172,174,175,176,177,178,180,184,186,190,191,192,206,216,221,222,223,224,226,227,231,232,240,243,244,246,248,252,254,255,256,260,264,270,271,272,275,280,281,283,284,286,287,291]

private def octs3 : Array ℕ := #[294,304,306,312,318,320,321,322,323,324,326,328,329,330,332,334,335,338,343,344,345,348,349,350,351,352,353,354,355,356,359,360,367,368,372,380,382,383,384,407,412,417,432,442,444,446,447,448]

private def octs4 : Array ℕ := #[449,452,454,462,464,480,483,486,487,488,492,493,495,496,504,507,508,510,512,520,528,539,540,542,543,544,545,547,550,560,562,566,567,568,572,573,574,582,588,608,609,612,615,623,624,636,640,642]

private def octs5 : Array ℕ := #[643,644,646,647,648,652,655,656,657,658,659,660,663,664,665,667,668,670,671,673,676,686,687,688,690,696,697,698,700,702,703,704,705,706,707,708,710,712,718,720,725,734,735,736,739,744,751,760]

private def octs6 : Array ℕ := #[764,766,768,814,824,834,863,864,879,884,888,892,894,895,896,898,903,904,908,924,927,928,929,960,966,972,974,976,977,984,986,987,989,990,991,992,999,1008,1011,1014,1016,1020,1024,1040,1055,1056,1078,1080]

private def octs7 : Array ℕ := #[1084,1085,1086,1088,1090,1094,1095,1100,1105,1120,1121,1124,1127,1131,1132,1134,1135,1136,1144,1146,1148,1151,1164,1176,1183,1216,1218,1224,1230,1246,1247,1248,1251,1272,1280,1283,1284,1286,1288,1292,1294,1295,1296,1304,1307,1310,1311,1312]

private def octs8 : Array ℕ := #[1313,1314,1315,1316,1317,1318,1319,1320,1325,1326,1327,1328,1330,1331,1334,1336,1337,1340,1342,1346,1352,1369,1372,1374,1375,1376,1377,1379,1380,1391,1392,1394,1396,1399,1400,1404,1406,1407,1408,1409,1410,1411,1412,1414,1415,1416,1420,1424]

private def octs9 : Array ℕ := #[1431,1436,1439,1440,1441,1450,1455,1468,1470,1472,1478,1488,1489,1499,1502,1520,1528,1532,1536,1625,1628,1648,1668,1711,1726,1728,1758,1763,1768,1776,1784,1788,1790,1791,1792,1796,1806,1808,1811,1816,1823,1848,1854,1856,1858,1919,1920,1932]

private def octs10 : Array ℕ := #[1943,1944,1948,1949,1951,1952,1953,1954,1959,1968,1969,1972,1974,1978,1980,1982,1983,1984,1998,2016,2019,2022,2023,2028,2032,2040,2048,2080,2110,2112,2129,2151,2156,2160,2168,2170,2172,2175,2176,2180,2188,2190,2191,2200,2207,2210,2215,2240]

private def octs11 : Array ℕ := #[2242,2248,2254,2259,2262,2264,2265,2268,2269,2270,2271,2272,2275,2288,2292,2296,2302,2303,2328,2352,2366,2403,2432,2433,2436,2448,2455,2460,2463,2492,2494,2496,2502,2544,2560,2563,2566,2568,2572,2576,2583,2584,2587,2588,2589,2590,2591,2592]

private def octs12 : Array ℕ := #[2593,2608,2614,2620,2622,2624,2625,2626,2628,2630,2631,2632,2634,2636,2637,2638,2639,2640,2641,2649,2650,2651,2652,2654,2655,2656,2657,2659,2660,2662,2663,2668,2671,2672,2674,2679,2680,2684,2692,2704,2719,2735,2738,2744,2745,2748,2750,2752]

private def octs13 : Array ℕ := #[2754,2755,2758,2760,2782,2784,2785,2787,2788,2792,2795,2798,2799,2800,2808,2812,2814,2815,2816,2818,2819,2820,2822,2823,2824,2828,2830,2832,2835,2840,2847,2848,2853,2862,2863,2872,2878,2880,2882,2897,2900,2910,2911,2936,2940,2943,2944,2956]

private def octs14 : Array ℕ := #[2975,2976,2977,2978,2983,2998,3004,3040,3056,3064,3072,3231,3250,3256,3296,3336,3422,3423,3452,3456,3489,3516,3526,3536,3552,3567,3568,3576,3579,3580,3582,3584,3592,3612,3616,3617,3619,3622,3632,3646,3687,3696,3708,3712,3716,3727,3838,3840]

private def octs15 : Array ℕ := #[3859,3864,3886,3888,3896,3898,3902,3903,3904,3905,3906,3908,3918,3935,3936,3938,3939,3943,3944,3945,3948,3951,3956,3960,3964,3966,3967,3968,3996,3999,4032,4038,4044,4046,4056,4061,4064,4071,4080]

private def octAt (i : ℕ) : ℕ :=
  (match i/48 with
  | 0 => octs0
  | 1 => octs1
  | 2 => octs2
  | 3 => octs3
  | 4 => octs4
  | 5 => octs5
  | 6 => octs6
  | 7 => octs7
  | 8 => octs8
  | 9 => octs9
  | 10 => octs10
  | 11 => octs11
  | 12 => octs12
  | 13 => octs13
  | 14 => octs14
  | 15 => octs15
  | _ => #[]).getD (i%48) 0

private def octWord (i : Fin 759) : ℕ := octAt i.val
private def octFacts (i : ℕ) : Prop :=
  octAt i < 4096 ∧ weight (octAt i)=8 ∧ (i+1<759 → octAt i < octAt (i+1))

set_option maxRecDepth 8192 in
private theorem verify_octs_0 (j : Fin 48) : 0*48+j.val < 759 → octFacts (0*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_1 (j : Fin 48) : 1*48+j.val < 759 → octFacts (1*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_2 (j : Fin 48) : 2*48+j.val < 759 → octFacts (2*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_3 (j : Fin 48) : 3*48+j.val < 759 → octFacts (3*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_4 (j : Fin 48) : 4*48+j.val < 759 → octFacts (4*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_5 (j : Fin 48) : 5*48+j.val < 759 → octFacts (5*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_6 (j : Fin 48) : 6*48+j.val < 759 → octFacts (6*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_7 (j : Fin 48) : 7*48+j.val < 759 → octFacts (7*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_8 (j : Fin 48) : 8*48+j.val < 759 → octFacts (8*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_9 (j : Fin 48) : 9*48+j.val < 759 → octFacts (9*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_10 (j : Fin 48) : 10*48+j.val < 759 → octFacts (10*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_11 (j : Fin 48) : 11*48+j.val < 759 → octFacts (11*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_12 (j : Fin 48) : 12*48+j.val < 759 → octFacts (12*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_13 (j : Fin 48) : 13*48+j.val < 759 → octFacts (13*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_14 (j : Fin 48) : 14*48+j.val < 759 → octFacts (14*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

set_option maxRecDepth 8192 in
private theorem verify_octs_15 (j : Fin 48) : 15*48+j.val < 759 → octFacts (15*48+j.val) := by
  revert j
  unfold octFacts
  decide +kernel

private theorem verify_octs (i : Fin 16) (j : Fin 48) :
    i.val*48+j.val < 759 → octFacts (i.val*48+j.val) := by
  fin_cases i
  · exact verify_octs_0 j
  · exact verify_octs_1 j
  · exact verify_octs_2 j
  · exact verify_octs_3 j
  · exact verify_octs_4 j
  · exact verify_octs_5 j
  · exact verify_octs_6 j
  · exact verify_octs_7 j
  · exact verify_octs_8 j
  · exact verify_octs_9 j
  · exact verify_octs_10 j
  · exact verify_octs_11 j
  · exact verify_octs_12 j
  · exact verify_octs_13 j
  · exact verify_octs_14 j
  · exact verify_octs_15 j
private theorem octValid (i : Fin 759) :
    octWord i < 4096 ∧ weight (octWord i)=8 ∧ (i.val+1<759 → octWord i < octAt (i.val+1)) := by
  have h := verify_octs ⟨i.val/48,by omega⟩ ⟨i.val%48,by omega⟩
  have he : i.val/48*48+i.val%48=i.val := by omega
  rw [he] at h
  exact h i.isLt
private noncomputable def extend {n : ℕ} (f : Fin n ↪ Fin 24) (g : Fin n → ℤ) (k : Fin 24) : ℤ :=
  if h : k ∈ Set.range f then g (Classical.choose h) else 0

private theorem extend_at {n : ℕ} (f : Fin n ↪ Fin 24) (g : Fin n → ℤ) (i : Fin n) :
    extend f g (f i) = g i := by
  unfold extend
  have h : f i ∈ Set.range f := ⟨i,rfl⟩
  rw [dite_eq_left h]
  exact congrArg g (f.injective (Classical.choose_spec h))

private theorem extend_out {n : ℕ} (f : Fin n ↪ Fin 24) (g : Fin n → ℤ)
    {i : Fin 24} (h : i ∉ Set.range f) : extend f g i = 0 := by
  rw [extend,dite_eq_right h]

private theorem sum_extend {n : ℕ} (f : Fin n ↪ Fin 24) (g : Fin n → ℤ)
    (F : ℤ → ℤ) (hF : F 0=0) : (∑ i, F (extend f g i)) = ∑ i, F (g i) := by
  have he : ∑ i ∈ Finset.univ.map f, F (extend f g i) = ∑ i, F (g i) := by
    rw [Finset.sum_map]
    simp only [extend_at]
  rw [← he]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi
  have hn : i ∉ Set.range f := by
    rintro ⟨j,rfl⟩
    exact hi (Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩)
  rw [extend_out _ _ hn,hF]

private theorem extend_support {n : ℕ} (f : Fin n ↪ Fin 24) (g : Fin n → ℤ)
    (hg : ∀ i, g i ≠ 0) (i : Fin 24) : extend f g i ≠ 0 ↔ i ∈ Set.range f := by
  constructor
  · intro hn
    by_contra h
    exact hn (extend_out f g h)
  · rintro ⟨j,rfl⟩
    rw [extend_at]
    exact hg j

private def sign (b : Bool) : ℤ := if b then -1 else 1

private theorem sign_cases (b : Bool) : sign b = 1 ∨ sign b = -1 := by
  cases b <;> decide

private theorem sign_inj : Function.Injective sign := by
  intro a b h
  cases a <;> cases b <;> first | rfl | contradiction

private abbrev Pairs := {p : Fin 24 × Fin 24 // p.1 < p.2}
private abbrev TwoSigns := Fin 2 → Bool
private abbrev OctSigns := Fin 7 → Bool

private theorem pairs_card : Fintype.card Pairs = 276 := by
  let S := (Finset.univ : Finset (Fin 24 × Fin 24)).filter (fun p => p.1 < p.2)
  let e : Pairs ≃ S :=
    { toFun := fun p => ⟨p.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,p.property⟩⟩
      invFun := fun p => ⟨p.val,(Finset.mem_filter.mp p.property).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_coe]
  change _ = 276
  rw [Fintype.card_product_filter_lt,Fintype.card_fin]
  decide

private def octSign (s : OctSigns) : Fin 8 → Bool :=
  Fin.cons (decide (((∑ i, sign (s i))+1)%4 ≠ 0)) s

private theorem octSign_sum (s : OctSigns) : (∑ i, sign (octSign s i))%4=0 := by
  let t := ∑ i, sign (s i)
  have h (i : Fin 7) : sign (s i) = 1-2*(if s i then 1 else 0) := by
    cases s i <;> decide
  have ht : t = 7-2*(∑ i : Fin 7, if s i then (1:ℤ) else 0) := by
    dsimp [t]
    simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
      nsmul_eq_mul,mul_one,← Finset.mul_sum]
    rfl
  rw [Fin.sum_univ_succ]
  simp only [octSign,Fin.cons_zero,Fin.cons_succ]
  change (sign (decide ((t+1)%4 ≠ 0))+t)%4=0
  by_cases hh : (t+1)%4=0
  · rw [decide_eq_false (fun h => h hh)]
    change (1+t)%4=0
    omega
  · rw [decide_eq_true hh]
    change (-1+t)%4=0
    omega

private def pairFun (p : Pairs) (i : Fin 2) : Fin 24 :=
  if i=0 then p.val.1 else p.val.2

private theorem pairFun_strict (p : Pairs) : StrictMono (pairFun p) := by
  intro i j h
  fin_cases i <;> fin_cases j <;> first | (exfalso; exact (by decide : ¬ (_ < _)) h) | exact p.property

private def pairEmb (p : Pairs) : Fin 2 ↪ Fin 24 := ⟨pairFun p,(pairFun_strict p).injective⟩

private noncomputable def rootA (x : Pairs × TwoSigns) : Fin 24 → ℤ :=
  extend (pairEmb x.1) (fun i => 4*sign (x.2 i))

private theorem normA (x : Pairs × TwoSigns) : (∑ i, (rootA x i)^2)=32 := by
  unfold rootA
  rw [sum_extend _ _ (fun a => a^2) (by decide)]
  have hx (i : Fin 2) : (4*sign (x.2 i))^2= (16:ℤ) := by rcases sign_cases (x.2 i) with h|h <;> rw [h] <;> decide
  simp only [hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  decide

private theorem leechA (x : Pairs × TwoSigns) : leech (rootA x) := by
  have hcoord (j : Fin 24) : rootA x j = 0 ∨ rootA x j = 4 ∨ rootA x j = -4 := by
    unfold rootA
    by_cases hj : j ∈ Set.range (pairEmb x.1)
    · obtain ⟨i,rfl⟩ := hj
      rw [extend_at]
      rcases sign_cases (x.2 i) with h|h <;> rw [h] <;> decide
    · exact Or.inl (extend_out _ _ hj)
  refine ⟨0,Or.inl rfl,fun j => ?_,?_,0,fun j => ?_⟩
  · rcases hcoord j with h|h|h <;> rw [h] <;> decide
  · unfold rootA
    have hs := sum_extend (pairEmb x.1) (fun i => 4*sign (x.2 i)) id rfl
    simp only [id_eq] at hs
    rw [hs]
    change (∑ i : Fin 2, 4*sign (x.2 i)) % 8 = 0
    rw [Fin.sum_univ_two]
    rcases sign_cases (x.2 0) with h|h <;> rcases sign_cases (x.2 1) with h'|h' <;>
      rw [h,h'] <;> decide
  · change ((rootA x j-0)/2)%2 = bit 0 j
    rw [golay_zero]
    rcases hcoord j with h|h|h <;> rw [h] <;> decide

private def octSet (w : ℕ) : Finset (Fin 24) :=
  Finset.univ.filter (fun j => bit w j = 1)

private theorem octSet_weight (w : ℕ) : ((octSet w).card : ℤ) = weight w := by
  unfold weight octSet
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro j _
  rcases bit_bound w j with h|h <;> rw [h] <;> decide

private noncomputable def octEmb (w : Fin 759) : Fin 8 ↪ Fin 24 :=
  ((octSet (octWord w)).orderEmbOfFin (by
    exact_mod_cast (octSet_weight (octWord w)).trans (octValid w).2.1)).toEmbedding

private theorem octEmb_range (w : Fin 759) (i : Fin 24) :
    i ∈ Set.range (octEmb w) ↔ bit (octWord w) i=1 := by
  change i ∈ Set.range ((octSet (octWord w)).orderEmbOfFin _) ↔ _
  rw [Finset.range_orderEmbOfFin]
  change i ∈ octSet (octWord w) ↔ _
  simp only [octSet,Finset.mem_filter,Finset.mem_univ,true_and]

private noncomputable def rootB (x : Fin 759 × OctSigns) : Fin 24 → ℤ :=
  extend (octEmb x.1) (fun i => 2*sign (octSign x.2 i))

private theorem normB (x : Fin 759 × OctSigns) : (∑ i, (rootB x i)^2)=32 := by
  unfold rootB
  rw [sum_extend _ _ (fun a => a^2) (by decide)]
  have hx (i : Fin 8) : (2*sign (octSign x.2 i))^2= (4:ℤ) := by
    rcases sign_cases (octSign x.2 i) with h|h <;> rw [h] <;> decide
  simp only [hx,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  decide

private theorem leechB (x : Fin 759 × OctSigns) : leech (rootB x) := by
  refine ⟨0,Or.inl rfl,fun j => ?_,?_,⟨octWord x.1,(octValid x.1).1⟩,fun j => ?_⟩
  · unfold rootB
    by_cases hj : j ∈ Set.range (octEmb x.1)
    · obtain ⟨i,rfl⟩ := hj
      rw [extend_at]
      rcases sign_cases (octSign x.2 i) with h|h <;> rw [h] <;> decide
    · rw [extend_out _ _ hj]
      decide
  · unfold rootB
    have hs := sum_extend (octEmb x.1) (fun i => 2*sign (octSign x.2 i)) id rfl
    simp only [id_eq] at hs
    rw [hs]
    change (∑ i : Fin 8, 2*sign (octSign x.2 i)) % 8=0
    rw [← Finset.mul_sum]
    have h := octSign_sum x.2
    omega
  · unfold rootB
    by_cases hj : j ∈ Set.range (octEmb x.1)
    · have hb := (octEmb_range _ _).mp hj
      obtain ⟨i,rfl⟩ := hj
      change ((extend (octEmb x.1) _ (octEmb x.1 i)-0)/2)%2 = _
      rw [extend_at,show bit (octWord x.1) (octEmb x.1 i)=1 from hb]
      rcases sign_cases (octSign x.2 i) with h|h <;> rw [h] <;> decide
    · have hb : bit (octWord x.1) j=0 := by
        rcases bit_bound (octWord x.1) j with h|h
        · exact h
        · exact False.elim (hj ((octEmb_range _ _).mpr h))
      rw [extend_out _ _ hj,show bit (octWord x.1) j = 0 from hb]
      decide

private def rootC (x : Fin 24 × Fin 4096) (j : Fin 24) : ℤ :=
  (if j=x.1 then -3 else 1) * (1-2*bit x.2.val j)

private theorem rootC_parity (x : Fin 24 × Fin 4096) (j : Fin 24) :
    rootC x j % 2=1 ∧ ((rootC x j-1)/2)%2=bit x.2.val j := by
  unfold rootC
  split <;> rcases bit_bound x.2.val j with h|h <;> rw [h] <;> decide

private theorem normC (x : Fin 24 × Fin 4096) : (∑ i, (rootC x i)^2)=32 := by
  have h (i : Fin 24) : (rootC x i)^2 = 1+ (if i=x.1 then 8 else 0) := by
    unfold rootC
    split <;> rcases bit_bound x.2.val i with he|he <;> rw [he] <;> decide
  simp only [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  decide

private theorem leechC (x : Fin 24 × Fin 4096) : leech (rootC x) := by
  refine ⟨1,Or.inr rfl,fun j => (rootC_parity x j).1,?_,x.2,fun j => (rootC_parity x j).2⟩
  have h (j : Fin 24) : rootC x j = (1-2*bit x.2.val j) -
      (if j=x.1 then 4*(1-2*bit x.2.val j) else 0) := by
    unfold rootC
    split <;> ring
  simp only [h,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,Finset.sum_ite_eq',Finset.mem_univ,ite_true,← Finset.mul_sum]
  change (24 - 2*weight x.2.val - 4*(1-2*bit x.2.val x.1))%8=4*1
  have hw := (weight_cases x.2).1
  omega

private theorem rootA_support (x : Pairs × TwoSigns) (i : Fin 24) :
    rootA x i ≠ 0 ↔ i ∈ Set.range (pairEmb x.1) := by
  apply extend_support
  intro j
  rcases sign_cases (x.2 j) with h|h <;> rw [h] <;> decide

private theorem rootB_support (x : Fin 759 × OctSigns) (i : Fin 24) :
    rootB x i ≠ 0 ↔ i ∈ Set.range (octEmb x.1) := by
  apply extend_support
  intro j
  rcases sign_cases (octSign x.2 j) with h|h <;> rw [h] <;> decide

private theorem pair_range (p : Pairs) (i : Fin 24) :
    i ∈ Set.range (pairEmb p) ↔ i=p.val.1 ∨ i=p.val.2 := by
  constructor
  · rintro ⟨j,rfl⟩
    fin_cases j
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

private theorem injA : Function.Injective rootA := by
  rintro ⟨p,s⟩ ⟨q,t⟩ he
  have hr (i : Fin 24) := (pair_range p i).symm.trans
    ((rootA_support (p,s) i).symm.trans
      ((by rw [he] : (rootA (p,s) i ≠ 0) ↔ rootA (q,t) i ≠ 0).trans
        ((rootA_support (q,t) i).trans (pair_range q i))))
  have hp : p=q := by
    have ha := (hr p.val.1).mp (Or.inl rfl)
    have hb := (hr p.val.2).mp (Or.inr rfl)
    have hpl := p.property
    have hql := q.property
    apply Subtype.ext
    apply Prod.ext
    · rcases ha with h|h
      · exact h
      · rcases hb with h'|h' <;> omega
    · rcases hb with h|h
      · rcases ha with h'|h' <;> omega
      · exact h
  subst q
  congr 1
  funext i
  apply sign_inj
  have h := congrFun he (pairEmb p i)
  change extend (pairEmb p) (fun j => 4*sign (s j)) (pairEmb p i) =
         extend (pairEmb p) (fun j => 4*sign (t j)) (pairEmb p i) at h
  rw [extend_at,extend_at] at h
  omega

private theorem oct_injective : Function.Injective octWord := by
  have h : StrictMono octWord := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    exact (octValid i.castSucc).2.2 i.succ.isLt
  exact h.injective

private theorem injB : Function.Injective rootB := by
  rintro ⟨w,s⟩ ⟨v,t⟩ he
  have hw : w=v := by
    apply oct_injective
    have heq : (⟨octWord w,(octValid w).1⟩ : Fin 4096) = ⟨octWord v,(octValid v).1⟩ := by
      apply bits_injective
      intro i
      change bit (octWord w) i = bit (octWord v) i
      have hh : bit (octWord w) i = 1 ↔ bit (octWord v) i = 1 := by
        rw [← octEmb_range,← octEmb_range,← rootB_support (w,s),← rootB_support (v,t),he]
      rcases bit_bound (octWord w) i with h|h <;>
        rcases bit_bound (octWord v) i with h'|h' <;> omega
    exact congrArg Fin.val heq
  subst v
  congr 1
  funext i
  apply sign_inj
  have h := congrFun he (octEmb w i.succ)
  change extend (octEmb w) (fun j => 2*sign (octSign s j)) (octEmb w i.succ) =
         extend (octEmb w) (fun j => 2*sign (octSign t j)) (octEmb w i.succ) at h
  rw [extend_at,extend_at] at h
  simp only [octSign,Fin.cons_succ] at h
  omega

private theorem injC : Function.Injective rootC := by
  rintro ⟨i,w⟩ ⟨j,v⟩ he
  apply Prod.ext
  · change i=j
    by_contra hn
    have h := congrFun he i
    change rootC (i,w) i=rootC (j,v) i at h
    simp only [rootC,ite_true,ite_eq_right hn] at h
    rcases bit_bound w.val i with hw|hw <;> rcases bit_bound v.val i with hv|hv <;> omega
  · apply bits_injective
    intro k
    rw [← (rootC_parity (i,w) k).2, ← (rootC_parity (j,v) k).2,he]

private theorem disjointAB (x : Pairs × TwoSigns) (y : Fin 759 × OctSigns) :
    rootA x ≠ rootB y := by
  intro h
  let i := octEmb y.1 0
  have hy : rootB y i = 2*sign (octSign y.2 0) := extend_at _ _ _
  have hx := congrFun h i
  by_cases hi : i ∈ Set.range (pairEmb x.1)
  · obtain ⟨j,hj⟩ := hi
    have hsur : rootA x i=4*sign (x.2 j) := by rw [← hj]; exact extend_at _ _ _
    rw [hy,hsur] at hx
    rcases sign_cases (x.2 j) with ha|ha <;> rcases sign_cases (octSign y.2 0) with hb|hb <;> omega
  · have hz : rootA x i=0 := extend_out _ _ hi
    rw [hy,hz] at hx
    rcases sign_cases (octSign y.2 0) with hb|hb <;> omega

private theorem even_extend {n : ℕ} (f : Fin n ↪ Fin 24) (g : Fin n → ℤ)
    (h : ∀ i, g i % 2=0) (j : Fin 24) : extend f g j % 2=0 := by
  by_cases hj : j ∈ Set.range f
  · obtain ⟨i,rfl⟩ := hj
    rw [extend_at,h]
  · rw [extend_out _ _ hj]
    decide

private theorem disjointAC (x : Pairs × TwoSigns) (y : Fin 24 × Fin 4096) :
    rootA x ≠ rootC y := by
  intro h
  have h0 : rootA x 0 % 2=0 := by
    apply even_extend
    intro j
    rcases sign_cases (x.2 j) with ha|ha <;> rw [ha] <;> decide
  rw [h,(rootC_parity y 0).1] at h0
  omega

private theorem disjointBC (x : Fin 759 × OctSigns) (y : Fin 24 × Fin 4096) :
    rootB x ≠ rootC y := by
  intro h
  have h0 : rootB x 0 % 2=0 := by
    apply even_extend
    intro j
    rcases sign_cases (octSign x.2 j) with ha|ha <;> rw [ha] <;> decide
  rw [h,(rootC_parity y 0).1] at h0
  omega

private abbrev RootIndex := (Pairs × TwoSigns) ⊕ ((Fin 759 × OctSigns) ⊕ (Fin 24 × Fin 4096))

private theorem root_card : Fintype.card RootIndex = 196560 := by
  simp only [RootIndex,Fintype.card_sum,Fintype.card_prod,pairs_card,
    TwoSigns,OctSigns,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  decide

private noncomputable def roots : RootIndex → Fin 24 → ℤ
  | .inl a => rootA a
  | .inr (.inl b) => rootB b
  | .inr (.inr c) => rootC c

private theorem roots_inj : Function.Injective roots := by
  rintro (a|(b|c)) (a'|(b'|c')) h
  · exact congrArg Sum.inl (injA h)
  · exact False.elim (disjointAB a b' h)
  · exact False.elim (disjointAC a c' h)
  · exact False.elim (disjointAB a' b h.symm)
  · exact congrArg (fun x => Sum.inr (Sum.inl x)) (injB h)
  · exact False.elim (disjointBC b c' h)
  · exact False.elim (disjointAC a' c h.symm)
  · exact False.elim (disjointBC b' c h.symm)
  · exact congrArg (fun x => Sum.inr (Sum.inr x)) (injC h)

private theorem leech_kissing : target_pred (196560 : ℝ) := by
  let e := Fintype.equivFinOfCardEq root_card
  let v (i : Fin 196560) := roots (e.symm i)
  have hnorm (r : RootIndex) : ∑ i, (roots r i)^2=32 := by
    rcases r with a|(b|c)
    · exact normA a
    · exact normB b
    · exact normC c
  have hmem (r : RootIndex) : leech (roots r) := by
    rcases r with a|(b|c)
    · exact leechA a
    · exact leechB b
    · exact leechC c
  have hdist (i j : Fin 196560) (hne : i ≠ j) : 32 ≤ ∑ k, (v i k-v j k)^2 := by
    apply leech_min (leech_sub (hmem (e.symm i)) (hmem (e.symm j)))
    intro he
    apply hne
    apply e.symm.injective
    apply roots_inj
    funext k
    exact sub_eq_zero.mp (congrFun he k)
  obtain ⟨w,hn,hd⟩ := normalized_kissing v (fun i => hnorm _) hdist
  exact ⟨196560,w,le_rfl,hn,hd⟩

theorem target_bound : target_pred (196560) := by
  exact leech_kissing

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

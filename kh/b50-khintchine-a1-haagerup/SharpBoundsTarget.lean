import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under kh/b50-khintchine-a1-haagerup/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Haagerup–Szarek Khintchine `L^1` constant `A_1`:
    `C · √(∑ a_i²) ≤ 2^(-n) ∑_{ε : Fin n → Bool} |∑_i (if ε i then 1 else -1) * a_i|` (sharp `1/√2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (a : Fin n → ℝ),
    C * Real.sqrt (∑ i : Fin n, (a i) ^ 2) ≤
      (1 / (2 : ℝ) ^ n) *
        ∑ ε : Fin n → Bool, |∑ i : Fin n, (if ε i then (1 : ℝ) else -1) * a i|

/- The even-cube Poincare argument follows De, Diakonikolas and Servedio,
   A Robust Khintchine Inequality, and Algorithms for Approximating
   BKS Constants and Tomaszewski's Constant, section 3.1:
   https://www.cs.columbia.edu/~rocco/Public/dds-khintchine-journal.pdf -/
private def bitSign (b : Bool) : ℝ := if b then -1 else 1

private def walsh {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, bitSign (x i)

private theorem walshOrthogonal {n : ℕ} (x y : Fin n → Bool) :
    (∑ S : Finset (Fin n), walsh S x * walsh S y) = if y = x then (2 : ℝ) ^ n else 0 := by
  classical
  let p (i : Fin n) := bitSign (x i) * bitSign (y i)
  let F (S : Finset (Fin n)) := ∏ i ∈ S, p i
  have hF (S : Finset (Fin n)) : walsh S x * walsh S y = F S := by
    simp only [walsh, F, p, Finset.prod_mul_distrib]
  simp only [hF]
  by_cases hxy : y = x
  · subst y
    rw [ite_eq_left rfl]
    have hOne (S : Finset (Fin n)) : F S = 1 := by
      apply Finset.prod_eq_one
      intro i _
      change bitSign (x i) * bitSign (x i) = 1
      cases x i <;> norm_num [bitSign]
    simp only [hOne, Finset.sum_const, Finset.card_univ, Fintype.card_finset,
      Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [ite_eq_right hxy]
  have hi : ∃ i : Fin n, x i ≠ y i := by
    by_contra h
    apply hxy
    funext i
    by_contra hi
    exact h ⟨i, Ne.symm hi⟩
  obtain ⟨i, hi⟩ := hi
  have hsign : p i = -1 := by
    dsimp [p]
    cases hx : x i <;> cases hy : y i <;> simp_all [bitSign]
  let flip (S : Finset (Fin n)) := if i ∈ S then S.erase i else insert i S
  have hinv : Function.Involutive flip := by
    intro S
    by_cases h : i ∈ S
    · simp only [flip, ite_eq_left h, ite_eq_right (Finset.notMem_erase i S), Finset.insert_erase h]
    · simp only [flip, ite_eq_right h, ite_eq_left (Finset.mem_insert_self i S), Finset.erase_insert h]
  let e : Finset (Fin n) ≃ Finset (Fin n) := ⟨flip, flip, hinv, hinv⟩
  have hflip (S : Finset (Fin n)) : F (flip S) = - F S := by
    by_cases h : i ∈ S
    · have hp := Finset.mul_prod_erase S p h
      rw [hsign, neg_one_mul] at hp
      change -(F (S.erase i)) = F S at hp
      rw [show flip S = S.erase i from ite_eq_left h, ← hp, neg_neg]
    · simp only [flip, ite_eq_right h, F, Finset.prod_insert h, hsign, neg_one_mul]
  have hs := Equiv.sum_comp e F
  change (∑ S : Finset (Fin n), F (flip S)) = ∑ S : Finset (Fin n), F S at hs
  simp only [hflip, Finset.sum_neg_distrib] at hs
  linarith only [hs]

private theorem walshParseval (n : ℕ) (f : (Fin n → Bool) → ℝ) :
    (∑ S : Finset (Fin n), (((1 : ℝ) / (2 : ℝ) ^ n) *
      ∑ x : (Fin n → Bool), f x * walsh S x) ^ 2) =
      ((1 : ℝ) / (2 : ℝ) ^ n) * ∑ x : (Fin n → Bool), f x ^ 2 := by
  classical
  let c : ℝ := 2 ^ n
  let F (S : Finset (Fin n)) := ∑ x : (Fin n → Bool), f x * walsh S x
  have hraw : (∑ S : Finset (Fin n), F S ^ 2) = c * ∑ x : (Fin n → Bool), f x ^ 2 := calc
    _ = ∑ S : Finset (Fin n), ∑ x : (Fin n → Bool), ∑ y : (Fin n → Bool),
        (f x * f y) * (walsh S x * walsh S y) := by
      apply Finset.sum_congr rfl
      intro S _
      rw [pow_two]
      simp only [F, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun y _ => by ring)
    _ = ∑ x : (Fin n → Bool), ∑ y : (Fin n → Bool), ∑ S : Finset (Fin n),
        (f x * f y) * (walsh S x * walsh S y) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun x _ => Finset.sum_comm)
    _ = ∑ x : (Fin n → Bool), ∑ y : (Fin n → Bool), if y = x then c * f x ^ 2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.mul_sum, walshOrthogonal]
      by_cases h : y = x
      · subst y
        simp only [ite_true, c]
        ring
      · simp only [ite_eq_right h, mul_zero]
    _ = _ := by simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.mul_sum]
  change (∑ S : Finset (Fin n), ((1 / c) * F S) ^ 2) = (1 / c) * _
  simp only [mul_pow, ← Finset.mul_sum, hraw]
  have hc : c ≠ 0 := by dsimp [c]; positivity
  field_simp [hc] <;> ring

private def cubeFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) (j : Fin n) : Bool :=
  if j = i then !(x j) else x j

private theorem cubeFlip_involution {n : ℕ} (i : Fin n) : Function.Involutive (cubeFlip i) := by
  intro x
  funext j
  by_cases h : j = i <;> simp [cubeFlip, h]

private theorem walshFlip {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (x : Fin n → Bool) :
    walsh S (cubeFlip i x) = if i ∈ S then -walsh S x else walsh S x := by
  classical
  have hSame (U : Finset (Fin n)) (hU : i ∉ U) :
      walsh U (cubeFlip i x) = walsh U x := by
    unfold walsh
    apply Finset.prod_congr rfl
    intro j hj
    have hn : j ≠ i := fun h => hU (h ▸ hj)
    simp only [cubeFlip, ite_eq_right hn]
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi]
    have hFlip := Finset.prod_erase_mul S (fun j => bitSign (cubeFlip i x j)) hi
    have hOrig := Finset.prod_erase_mul S (fun j => bitSign (x j)) hi
    change walsh (S.erase i) (cubeFlip i x) * bitSign (cubeFlip i x i) = walsh S (cubeFlip i x) at hFlip
    change walsh (S.erase i) x * bitSign (x i) = walsh S x at hOrig
    rw [← hFlip, ← hOrig, hSame (S.erase i) (Finset.notMem_erase i S)]
    simp only [cubeFlip, ite_true, bitSign]
    cases x i <;> simp
  · exact (hSame S hi).trans (ite_eq_right hi).symm
private def signedTotal {n : ℕ} (a : Fin n → ℝ) (e : Fin n → Bool) : ℝ :=
  ∑ i : Fin n, if e i then a i else -(a i)

private noncomputable def signMoment {n : ℕ} (a : Fin n → ℝ) (k : ℕ) : ℝ :=
  (1 / (2 : ℝ)^n) * ∑ e : Fin n → Bool, (signedTotal a e)^k

private def tailWeights {n : ℕ} (a : Fin (n+1) → ℝ) : Fin n → ℝ := fun i => a i.succ

private theorem splitMoment {n : ℕ} (a : Fin (n+1) → ℝ) (k : ℕ) :
    signMoment a k = (1/(2:ℝ)^n) * ∑ e : Fin n → Bool,
      ((a 0 + signedTotal (tailWeights a) e)^k +
        (-(a 0) + signedTotal (tailWeights a) e)^k) / 2 := by
  unfold signMoment
  have hp : (∑ e : Fin (n+1) → Bool, (signedTotal a e)^k) =
      ∑ p : Bool × (Fin n → Bool),
        ((if p.1 then a 0 else -(a 0)) + signedTotal (tailWeights a) p.2)^k := by
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm _ _ ?_
    intro e
    simp only [signedTotal, Fin.sum_univ_succ, tailWeights, Fin.consEquiv]
    rfl
  rw [hp, Fintype.sum_prod_type_right]
  simp only [Fintype.sum_bool, Bool.false_eq_true, ite_true, ite_false,
    div_eq_mul_inv, ← Finset.sum_mul, pow_succ]
  ring

private theorem sumConstCube {n : ℕ} (x : ℝ) :
    (∑ _ : Fin n → Bool, x) = (2:ℝ)^n * x := by
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_bool,
    Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]

private theorem momentTwoStep {n : ℕ} (a : Fin (n+1) → ℝ) :
    signMoment a 2 = signMoment (tailWeights a) 2 + (a 0)^2 := by
  rw [splitMoment]
  have poly (x y : ℝ) : ((x+y)^2+(-x+y)^2)/2 = y^2 + x^2 := by ring
  simp only [poly,Finset.sum_add_distrib,sumConstCube,signMoment]
  field_simp

private theorem momentTwo {n : ℕ} (a : Fin n → ℝ) :
    signMoment a 2 = ∑ i : Fin n, (a i)^2 := by
  induction n with
  | zero => simp only [signMoment,signedTotal,Fin.sum_univ_zero,zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero,mul_zero]
  | succ n ih => rw [momentTwoStep,ih,Fin.sum_univ_succ,add_comm]; rfl

private theorem signedTerm (a : ℝ) (b : Bool) :
    (if b then (1:ℝ) else -1)*a = if b then a else -a := by
  cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true,one_mul,neg_one_mul]

private theorem evenCubePoincare (n : ℕ) (f : (Fin n → Bool) → ℝ)
    (heven : ∀ x, f (fun i => !(x i)) = f x) :
    let m := (1 / (2 : ℝ)^n) * ∑ x : (Fin n → Bool), f x
    ((1 / (2 : ℝ)^n) * ∑ x : (Fin n → Bool), (f x - m)^2) ≤
      (1/2:ℝ) * ∑ i : Fin n, ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) *
        ∑ x : (Fin n → Bool), (f x - f (cubeFlip i x))^2 := by
  classical
  let c : ℝ := (2 : ℝ) ^ n
  let m : ℝ := (1 / c) * ∑ x : (Fin n → Bool), f x
  let coeff (g : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) :=
    (1 / c) * ∑ x : (Fin n → Bool), g x * walsh S x
  let F := coeff f
  have hc : c ≠ 0 := by dsimp [c]; positivity
  have hcubes : (Fintype.card (Fin n → Bool) : ℝ) = c := by
    dsimp only [c]
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hF0 : F ∅ = m := by
    simp only [F, coeff, m, walsh, Finset.prod_empty, mul_one]
  have hp : (∑ S : Finset (Fin n), (F S) ^ 2) = (1 / c) * ∑ x : (Fin n → Bool), f x ^ 2 :=
    walshParseval n f
  have hexpand : (∑ x : (Fin n → Bool), (f x - m) ^ 2) =
      (∑ x : (Fin n → Bool), f x ^ 2) - 2 * m * (∑ x : (Fin n → Bool), f x) + c * m ^ 2 := by
    calc
      _ = ∑ x : (Fin n → Bool), (f x ^ 2 - 2 * m * f x + m ^ 2) :=
        Finset.sum_congr rfl (fun x _ => by ring)
      _ = _ := by simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, Finset.card_univ, hcubes]
  have hvar : (1 / c) * (∑ x : (Fin n → Bool), (f x - m) ^ 2) =
      (∑ S : Finset (Fin n), (F S) ^ 2) - m ^ 2 := by
    rw [hexpand, hp]
    dsimp only [m]
    field_simp [hc] <;> ring
  have hvar' : (1 / c) * (∑ x : (Fin n → Bool), (f x - m) ^ 2) =
      ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin n)), (F S) ^ 2 := by
    have hs := Finset.sum_erase_add Finset.univ (fun S : Finset (Fin n) => F S ^ 2)
      (Finset.mem_univ ∅)
    rw [hF0] at hs
    linarith only [hvar, hs]
  have hcoeff (i : Fin n) (S : Finset (Fin n)) :
      coeff (fun x => f x - f (cubeFlip i x)) S = if i ∈ S then 2 * F S else 0 := by
    let e : (Fin n → Bool) ≃ (Fin n → Bool) :=
      ⟨cubeFlip i, cubeFlip i, cubeFlip_involution i, cubeFlip_involution i⟩
    have hperm : (∑ x : (Fin n → Bool), f (cubeFlip i x) * walsh S x) =
        ∑ x : (Fin n → Bool), f x * walsh S (cubeFlip i x) := by
      have h := Equiv.sum_comp e (fun x => f x * walsh S (cubeFlip i x))
      change (∑ x : (Fin n → Bool), f (cubeFlip i x) * walsh S (cubeFlip i (cubeFlip i x))) = _ at h
      have hh (x : Fin n → Bool) : cubeFlip i (cubeFlip i x) = x := cubeFlip_involution i x
      simpa only [hh] using h
    simp only [coeff, sub_mul, Finset.sum_sub_distrib, hperm, walshFlip]
    by_cases h : i ∈ S
    · simp only [ite_eq_left h, F, coeff, mul_neg, Finset.sum_neg_distrib]
      ring
    · simp only [ite_eq_right h, sub_self, mul_zero]
  have hEnergy (i : Fin n) :
      ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) * (∑ x : (Fin n → Bool), (f x - f (cubeFlip i x)) ^ 2) =
        ∑ S : Finset (Fin n), (if i ∈ S then F S ^ 2 else 0) := by
    have hp' : (∑ S : Finset (Fin n), (coeff (fun x => f x - f (cubeFlip i x)) S) ^ 2) =
        (1 / c) * ∑ x : (Fin n → Bool), (f x - f (cubeFlip i x)) ^ 2 :=
      walshParseval n (fun x => f x - f (cubeFlip i x))
    calc
      _ = (1 / 4 : ℝ) * (∑ S : Finset (Fin n), (coeff (fun x => f x - f (cubeFlip i x)) S) ^ 2) := by
        rw [hp']
        simp only [pow_add, c]
        field_simp
        ring
      _ = _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro S _
        rw [hcoeff]
        by_cases h : i ∈ S
        · simp only [ite_eq_left h]
          ring
        · simp only [ite_eq_right h, zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero]
  have hTotal :
      (∑ i : Fin n, ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) *
        ∑ x : (Fin n → Bool), (f x - f (cubeFlip i x)) ^ 2) =
        ∑ S : Finset (Fin n), (S.card : ℝ) * F S ^ 2 := by
    simp only [hEnergy]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro S _
    have hs : Finset.univ.filter (fun i : Fin n => i ∈ S) = S := by ext i; simp
    rw [← Finset.sum_filter, hs, Finset.sum_const, nsmul_eq_mul]

  have hSingle (i : Fin n) : F {i} = 0 := by
    let flip (x : Fin n → Bool) (j : Fin n) := !(x j)
    have hinv : Function.Involutive flip := by intro x; funext j; simp only [flip,Bool.not_not]
    let e : (Fin n → Bool) ≃ (Fin n → Bool) := ⟨flip, flip, hinv, hinv⟩
    have hsign (x : Fin n → Bool) : walsh {i} (flip x) = -walsh {i} x := by
      have hbit (b : Bool) : bitSign (!b) = -bitSign b := by
        cases b <;> norm_num [bitSign]
      simpa only [walsh,Finset.prod_singleton,flip] using hbit (x i)
    have h := Equiv.sum_comp e (fun x => f x * walsh {i} x)
    change (∑ x, f (flip x) * walsh {i} (flip x)) = (∑ x, f x * walsh {i} x) at h
    have hf (y) : f (flip y) = f y := heven y
    simp only [hf,hsign,mul_neg,Finset.sum_neg_distrib] at h
    have hz : (∑ x, f x * walsh {i} x) = 0 := by linarith only [h]
    simp only [F,coeff,hz,mul_zero]
  change (1/c) * (∑ x, (f x - m)^2) ≤ (1/2:ℝ) *
    ∑ i : Fin n, ((1 : ℝ) / (2 : ℝ) ^ (n + 2)) * ∑ x, (f x - f (cubeFlip i x))^2
  rw [hTotal,hvar',Finset.mul_sum]
  calc
    _ ≤ ∑ S ∈ Finset.univ.erase ∅, (1/2:ℝ) * ((S.card:ℝ) * F S^2) := by
      apply Finset.sum_le_sum
      intro S hS
      have hpos : 0 < S.card := Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1)
      by_cases hcard : 2 ≤ S.card
      · have hcast : (2:ℝ) ≤ S.card := by exact_mod_cast hcard
        nlinarith only [mul_nonneg (sub_nonneg.mpr hcast) (sq_nonneg (F S))]
      · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
        rw [hSingle,zero_pow (by decide : 2 ≠ 0),mul_zero,mul_zero]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
      (fun S _ _ => mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)))

private theorem signedTotalComplement {n : ℕ} (a : Fin n → ℝ) (e : Fin n → Bool) :
    signedTotal a (fun i => !(e i)) = -signedTotal a e := by
  simp only [signedTotal, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have hsign (z : ℝ) (b : Bool) : (if !b then z else -z) = -(if b then z else -z) := by
    cases b <;> simp
  exact hsign (a i) (e i)

private theorem flipDistanceSq {n : ℕ} (a : Fin n → ℝ) (e : Fin n → Bool) (i : Fin n) :
    (|signedTotal a e| - |signedTotal a (cubeFlip i e)|)^2 ≤ 4*(a i)^2 := by
  let g (b : Bool) := if b then a i else -(a i)
  have hd : signedTotal a e - signedTotal a (cubeFlip i e) = 2*g (e i) := by
    simp only [signedTotal, ← Finset.sum_sub_distrib]
    have ht (j : Fin n) :
        (if e j then a j else -(a j)) -
          (if cubeFlip i e j then a j else -(a j)) =
            if j=i then 2*g (e i) else 0 := by
      by_cases h : j=i
      · subst j
        simp only [ite_true,cubeFlip,g]
        cases e i <;> simp <;> ring
      · simp only [cubeFlip,ite_eq_right h,sub_self]
    simp only [ht,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  have h := sq_le_sq.mpr (abs_abs_sub_abs_le_abs_sub (signedTotal a e) (signedTotal a (cubeFlip i e)))
  rw [hd] at h
  have hg : (g (e i))^2 = (a i)^2 := by
    cases he : e i <;> simp [g,he]
  simpa only [mul_pow,show (2:ℝ)^2=4 by norm_num,hg] using h

private theorem absMomentSqLower {n : ℕ} (a : Fin n → ℝ) :
    (∑ i : Fin n, (a i)^2) ≤
      2 * ((1 / (2:ℝ)^n) * ∑ e : Fin n → Bool, |signedTotal a e|)^2 := by
  let c : ℝ := 2^n
  let f (e : Fin n → Bool) := |signedTotal a e|
  let m := (1/c) * ∑ e, f e
  let S := ∑ i : Fin n, (a i)^2
  have hc : 0 < c := by dsimp only [c]; positivity
  have hcubes : (Fintype.card (Fin n → Bool):ℝ) = c := by
    simp only [c,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  have hm2 : (1/c) * (∑ e, (f e)^2) = S := by
    simpa only [signMoment,f,c,S,sq_abs] using momentTwo a
  have hm2' : (∑ e, (f e)^2) = c*S := by
    field_simp [hc.ne'] at hm2
    linarith only [hm2]
  have hvar : (1/c)*(∑ e, (f e-m)^2) = S-m^2 := by
    have hexpand : (∑ e, (f e-m)^2) = (∑ e, (f e)^2) - 2*m*(∑ e, f e) + c*m^2 := by
      calc
        _ = ∑ e, ((f e)^2-2*m*f e+m^2) := Finset.sum_congr rfl (fun e _ => by ring)
        _ = _ := by simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hcubes]
    rw [hexpand,hm2']
    dsimp only [m]
    field_simp [hc.ne']
    ring
  have heven : ∀ e, f (fun i => !(e i)) = f e := by
    intro e
    simp only [f,signedTotalComplement,abs_neg]
  have hp := evenCubePoincare n f heven
  change (1/c)*(∑ e, (f e-m)^2) ≤
    (1/2:ℝ) * ∑ i : Fin n, ((1:ℝ)/(2:ℝ)^(n+2)) * ∑ e, (f e-f (cubeFlip i e))^2 at hp
  rw [hvar] at hp
  have hs (i : Fin n) :
      ((1:ℝ)/(2:ℝ)^(n+2))*(∑ e, (f e-f (cubeFlip i e))^2) ≤ (a i)^2 := by
    calc
      _ ≤ ((1:ℝ)/(2:ℝ)^(n+2))*(∑ _ : Fin n → Bool, 4*(a i)^2) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun e _ => flipDistanceSq a e i) (by positivity)
      _ = _ := by
        simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,hcubes,pow_add]
        dsimp only [c]
        field_simp
        <;> ring
  have hsum : (∑ i : Fin n, ((1:ℝ)/(2:ℝ)^(n+2)) * ∑ e, (f e-f (cubeFlip i e))^2) ≤ S :=
    Finset.sum_le_sum fun i _ => hs i
  show S ≤ 2*m^2
  linarith only [hp,hsum]

theorem target_bound : target_pred (0.707106) := by
  intro n a
  let m := (1 / (2:ℝ)^n) * ∑ e : Fin n → Bool, |signedTotal a e|
  let S := ∑ i : Fin n, (a i)^2
  have hs : 0 ≤ S := Finset.sum_nonneg fun i _ => sq_nonneg _
  have hm : 0 ≤ m := mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => abs_nonneg _)
  have h := absMomentSqLower a
  change S ≤ 2*m^2 at h
  have hsq := Real.sq_sqrt hs
  have hh : (0.707106:ℝ)*Real.sqrt S ≤ m := by
    apply (sq_le_sq₀ (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hm).1
    rw [mul_pow,hsq]
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ (0.707106:ℝ)^2 by positivity)
    nlinarith only [h',sq_nonneg m]
  simpa only [m,S,signedTotal,signedTerm] using hh

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

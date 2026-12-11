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
import Mathlib.Analysis.MeanInequalities

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under li/b50-littlewood-43-const/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Littlewood's `4/3` Inequality:
    `(∑ i, ∑ j, |A_{ij}|^(4/3))^(3/4) ≤ C · M` whenever `|∑ A_{ij} x_i y_j| ≤ M` on `{±1}^n` (sharp `C = √2`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n : ℕ) (A : Fin n → Fin n → ℝ) (M : ℝ),
    0 ≤ M →
    (∀ x y : Fin n → Bool,
      |∑ i : Fin n, ∑ j : Fin n, A i j * (if x i then (1 : ℝ) else -1) * (if y j then (1 : ℝ) else -1)| ≤ M) →
    (∑ i : Fin n, ∑ j : Fin n, |A i j| ^ ((4 : ℝ) / 3)) ^ ((3 : ℝ) / 4) ≤ C * M

/- The sharp Rademacher estimate uses the even-cube Poincare proof in
De, Diakonikolas and Servedio, A Robust Khintchine Inequality, section 3.1:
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

private theorem rowL2Bound {n : ℕ} (A : Fin n → Fin n → ℝ) (M : ℝ)
    (hM : ∀ x y : Fin n → Bool,
      |∑ i : Fin n, ∑ j : Fin n,
        A i j * (if x i then (1:ℝ) else -1) * (if y j then (1:ℝ) else -1)| ≤ M) :
    (∑ i : Fin n, Real.sqrt (∑ j : Fin n, (A i j)^2)) ≤ (1.414214:ℝ)*M := by
  let c : ℝ := 2^n
  have hc : 0 < c := by dsimp [c]; positivity
  have hcubes : (Fintype.card (Fin n → Bool):ℝ) = c := by
    simp only [c,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin,Nat.cast_pow,Nat.cast_ofNat]
  have hpoint (y : Fin n → Bool) : (∑ i : Fin n, |signedTotal (A i) y|) ≤ M := by
    let x (i : Fin n) : Bool := decide (0 ≤ signedTotal (A i) y)
    have he (i : Fin n) :
        (∑ j : Fin n, A i j * (if x i then (1:ℝ) else -1) * (if y j then (1:ℝ) else -1)) =
        |signedTotal (A i) y| := by
      calc
        _ = (if x i then (1:ℝ) else -1) * signedTotal (A i) y := by
          rw [signedTotal,Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          rw [← signedTerm (A i j) (y j)]
          ring
        _ = _ := by
          by_cases hi : 0 ≤ signedTotal (A i) y
          · simp only [x,decide_eq_true hi,ite_true,one_mul,abs_of_nonneg hi]
          · simp only [x,decide_eq_false hi,ite_false, Bool.false_eq_true,
              neg_one_mul,abs_of_neg (lt_of_not_ge hi)]
    have h := hM x y
    simp only [he,abs_of_nonneg (Finset.sum_nonneg fun i _ => abs_nonneg (signedTotal (A i) y))] at h
    exact h
  have hrow (i : Fin n) :
      Real.sqrt (∑ j : Fin n, (A i j)^2) ≤ (1.414214:ℝ) *
        ((1/c)*∑ y : Fin n → Bool, |signedTotal (A i) y|) := by
    let m := (1/c) * ∑ y : Fin n → Bool, |signedTotal (A i) y|
    let S := ∑ j : Fin n, (A i j)^2
    have hm : 0 ≤ m := mul_nonneg (by positivity) (Finset.sum_nonneg fun y _ => abs_nonneg _)
    have hs : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg _
    change Real.sqrt S ≤ (1.414214:ℝ)*m
    have h := absMomentSqLower (A i)
    change S ≤ 2*m^2 at h
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (mul_nonneg (by norm_num) hm)).1
    rw [Real.sq_sqrt hs,mul_pow]
    exact h.trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _))
  calc
    _ ≤ ∑ i : Fin n, (1.414214:ℝ) * ((1/c) * ∑ y : Fin n → Bool, |signedTotal (A i) y|) :=
      Finset.sum_le_sum fun i _ => hrow i
    _ = (1.414214:ℝ) * ((1/c) * ∑ y : Fin n → Bool, ∑ i : Fin n, |signedTotal (A i) y|) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (1.414214:ℝ)*((1/c)* ∑ _ : Fin n → Bool, M) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun y _ => hpoint y) (by positivity))
        (by norm_num)
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hcubes,← mul_assoc,
        one_div,inv_mul_cancel₀ hc.ne',mul_one]

private theorem mixedL2Bound {n : ℕ} (A : Fin n → Fin n → ℝ) :
    (∑ i : Fin n, ∑ j : Fin n, |A i j|^((4:ℝ)/3))^((3:ℝ)/4) ≤
      Real.sqrt ((∑ i : Fin n, Real.sqrt (∑ j : Fin n, (A i j)^2)) *
        (∑ j : Fin n, Real.sqrt (∑ i : Fin n, (A i j)^2))) := by
  let r (i : Fin n) := Real.sqrt (∑ j : Fin n, (A i j)^2)
  let t (j : Fin n) := Real.sqrt (∑ i : Fin n, (A i j)^2)
  let R := ∑ i, r i
  let T := ∑ j, t j
  let K := R*T
  let Z := ∑ i : Fin n, ∑ j : Fin n, |A i j|^((4:ℝ)/3)
  have hr (i) : 0 ≤ r i := Real.sqrt_nonneg _
  have ht (j) : 0 ≤ t j := Real.sqrt_nonneg _
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => hr i
  have hT : 0 ≤ T := Finset.sum_nonneg fun j _ => ht j
  have hZ : 0 ≤ Z := Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Real.rpow_nonneg (abs_nonneg _) _
  have hr2 (i) : (r i)^2 = ∑ j, (A i j)^2 := Real.sq_sqrt (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have ht2 (j) : (t j)^2 = ∑ i, (A i j)^2 := Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)
  have hArow (i j) (h : r i = 0) : A i j = 0 := by
    have hs : (A i j)^2 ≤ ∑ j, (A i j)^2 := Finset.single_le_sum
      (fun k _ => sq_nonneg (A i k)) (Finset.mem_univ j)
    rw [← hr2,h] at hs
    nlinarith only [hs]
  have hAcol (i j) (h : t j = 0) : A i j = 0 := by
    have hs : (A i j)^2 ≤ ∑ i, (A i j)^2 := Finset.single_le_sum
      (fun k _ => sq_nonneg (A k j)) (Finset.mem_univ i)
    rw [← ht2,h] at hs
    nlinarith only [hs]
  change Z^((3:ℝ)/4) ≤ Real.sqrt K
  obtain hK | hK := (mul_nonneg hR hT).eq_or_lt'
  · change K = 0 at hK
    have hzero (i j) : A i j = 0 := by
      rcases mul_eq_zero.mp hK with h | h
      · exact hArow i j ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => hr k).mp h i (Finset.mem_univ _))
      · exact hAcol i j ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => ht k).mp h j (Finset.mem_univ _))
    have hZ0 : Z = 0 := by
      simp only [Z,hzero,abs_zero,Real.zero_rpow (by norm_num : (4:ℝ)/3 ≠ 0),
        Finset.sum_const_zero]
    rw [hZ0,hK, Real.zero_rpow (by norm_num),Real.sqrt_zero]
  · change 0 < K at hK
    let X (i j : Fin n) := (A i j)^2 / r i * T
    let Y (i j : Fin n) := (A i j)^2 / t j * R
    let W (i j : Fin n) := r i*t j
    have hX : (∑ i, ∑ j, X i j) = K := by
      have hrow (i : Fin n) : (∑ j, X i j) = r i*T := by
        have hh : (r i)^2/r i = r i := by
          by_cases hz : r i = 0
          · simp only [hz,zero_pow (by decide : 2 ≠ 0),zero_div]
          · rw [pow_two,mul_div_cancel_right₀ _ hz]
        simp only [X,div_eq_mul_inv,← Finset.sum_mul,← hr2]
        rw [← div_eq_mul_inv,hh]
      simp only [hrow,← Finset.sum_mul,R,K]
    have hY : (∑ i, ∑ j, Y i j) = K := by
      rw [Finset.sum_comm]
      have hcol (j : Fin n) : (∑ i, Y i j) = t j*R := by
        have hh : (t j)^2/t j = t j := by
          by_cases hz : t j = 0
          · simp only [hz,zero_pow (by decide : 2 ≠ 0),zero_div]
          · rw [pow_two,mul_div_cancel_right₀ _ hz]
        simp only [Y,div_eq_mul_inv,← Finset.sum_mul,← ht2]
        rw [← div_eq_mul_inv,hh]
      simp only [hcol,← Finset.sum_mul,T,K,mul_comm]
    have hW : (∑ i, ∑ j, W i j) = K := by
      simp only [W,← Finset.mul_sum,← Finset.sum_mul,T,R,K]
    have hpiece (i j : Fin n) :
        K^((1:ℝ)/3) * |A i j|^((4:ℝ)/3) ≤ (X i j+Y i j+W i j)/3 := by
      have hX0 : 0 ≤ X i j := mul_nonneg (div_nonneg (sq_nonneg _) (hr i)) hT
      have hY0 : 0 ≤ Y i j := mul_nonneg (div_nonneg (sq_nonneg _) (ht j)) hR
      have hW0 : 0 ≤ W i j := mul_nonneg (hr i) (ht j)
      have hm : X i j*Y i j*W i j = K * |A i j|^4 := by
        by_cases hri : r i = 0
        · simp only [hArow i j hri,X,Y,W,zero_pow (by decide : 2 ≠ 0),zero_div,
            zero_mul,abs_zero,zero_pow (by decide : 4 ≠ 0),mul_zero]
        · by_cases htj : t j = 0
          · simp only [hAcol i j htj,X,Y,W,zero_pow (by decide : 2 ≠ 0),zero_div,
              zero_mul,abs_zero,zero_pow (by decide : 4 ≠ 0),mul_zero]
          · have he : |A i j|^4 = (A i j)^4 := by
              rw [show 4 = 2*2 by decide, pow_mul,sq_abs,← pow_mul]
            rw [he]
            dsimp only [X,Y,W,K]
            field_simp [hri,htj]
      have ham := Real.geom_mean_le_arith_mean3_weighted
        (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 1/3) (by norm_num : (0:ℝ) ≤ 1/3)
        hX0 hY0 hW0 (by norm_num)
      rw [← Real.mul_rpow hX0 hY0,← Real.mul_rpow (mul_nonneg hX0 hY0) hW0, hm,
        Real.mul_rpow hK.le (pow_nonneg (abs_nonneg _) 4),
        ← Real.rpow_natCast_mul (abs_nonneg _) 4,
        show (↑(4:ℕ):ℝ)*(1/3) = 4/3 by norm_num] at ham
      linarith only [ham]
    have hsum : K^((1:ℝ)/3)*Z ≤ K := by
      have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun i _ =>
        Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n))) (fun j _ => hpiece i j))
      simp only [← Finset.mul_sum,div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,hX,hY,hW] at h
      linarith only [h]
    have hz : Z ≤ K^((2:ℝ)/3) := by
      refine le_of_mul_le_mul_left ?_ (Real.rpow_pos_of_pos hK (1/3:ℝ))
      rw [← Real.rpow_add hK,show (1:ℝ)/3+2/3=1 by norm_num,Real.rpow_one]
      exact hsum
    have h := Real.rpow_le_rpow hZ hz (by norm_num : (0:ℝ) ≤ 3/4)
    rw [← Real.rpow_mul hK.le,show (2:ℝ)/3*(3/4)=1/2 by norm_num,← Real.sqrt_eq_rpow] at h
    exact h

theorem target_bound : target_pred (1.414214) := by
  intro n A M hM h
  let R := ∑ i : Fin n, Real.sqrt (∑ j : Fin n, (A i j)^2)
  let T := ∑ j : Fin n, Real.sqrt (∑ i : Fin n, (A i j)^2)
  have hR : R ≤ (1.414214:ℝ)*M := rowL2Bound A M h
  have hT : T ≤ (1.414214:ℝ)*M := by
    refine rowL2Bound (fun j i => A i j) M (fun x y => ?_)
    rw [Finset.sum_comm]
    simpa only [mul_right_comm] using h y x
  have hnonR : 0 ≤ R := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  have hnonT : 0 ≤ T := Finset.sum_nonneg fun i _ => Real.sqrt_nonneg _
  refine (mixedL2Bound A).trans ?_
  have hpos : 0 ≤ (1.414214:ℝ)*M := mul_nonneg (by norm_num) hM
  apply (sq_le_sq₀ (Real.sqrt_nonneg _) hpos).1
  rw [Real.sq_sqrt (mul_nonneg hnonR hnonT),pow_two]
  exact mul_le_mul hR hT hnonT hpos

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

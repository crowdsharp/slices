/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `noncomputable section

namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-efron-stein-jackknife-variance`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-efron-stein-jackknife-variance/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped Classical

noncomputable section

namespace SharpBounds

/-- Grand Problem Specification — Efron–Stein Product-Cube Variance Subadditivity & Bounded-Difference Variance Bound (`summit-efron-stein-jackknife-variance`):
    For any function f : {0, 1}^n → ℝ on independent fair bits, Var(f) ≤ (1/2) ∑_{i=1}^n 𝔼[(f(x) − f(x^{⊕i}))²] ≤ (1/4) ∑_{i=1}^n c_i² when |f(x) − f(x^{⊕i})| ≤ c_i.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-efron-stein-jackknife-variance/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ),
    (∀ i : Fin n, 0 ≤ c i) →
    (∀ (x : Fin n → Bool) (i : Fin n),
      |f x - f (Function.update x i (!x i))| ≤ c i) →
    (((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ x : Fin n → Bool, (f x) ^ 2) -
      ((((1 : ℝ) / ((2 : ℝ) ^ n)) * ∑ x : Fin n → Bool, f x) ^ 2) ≤
      (1 / 4 : ℝ) * ∑ i : Fin n, (c i) ^ 2

private def walshCoeff {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (1 / (2 ^ n : ℝ)) * Finset.univ.sum (fun r : Fin n → Bool =>
    g r * (if ((Finset.univ.filter (fun i : Fin n => x i && r i)).card % 2 = 1) then (-1 : ℝ) else 1))

private noncomputable def walshSign (a b : Bool) : ℝ :=
  if a && b then -1 else 1

private noncomputable def walshCharacter {n : ℕ} (x r : Fin n → Bool) : ℝ :=
  ∏ i, walshSign (x i) (r i)

private theorem walsh_character_parity {n : ℕ} (x r : Fin n → Bool) :
    walshCharacter x r =
      if ((Finset.univ.filter (fun i : Fin n => x i && r i)).card % 2 = 1) then -1 else 1 := by
  unfold walshCharacter walshSign
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const, neg_one_pow_eq_pow_mod_two]
  let k := (Finset.univ.filter (fun i : Fin n => x i && r i)).card
  change (-1 : ℝ) ^ (k % 2) = if k % 2 = 1 then -1 else 1
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h]

private theorem walsh_orthogonal {n : ℕ} (r s : Fin n → Bool) :
    (∑ x : Fin n → Bool, walshCharacter x r * walshCharacter x s) =
      if r = s then (2 : ℝ)^n else 0 := by
  classical
  simp only [walshCharacter, ← Finset.prod_mul_distrib]
  have h := Finset.sum_prod_piFinset (ι := Fin n) (Finset.univ : Finset Bool)
    (fun i b => walshSign b (r i) * walshSign b (s i))
  simp only [Fintype.piFinset_univ] at h
  rw [h]
  have hbit (i : Fin n) : (∑ b : Bool, walshSign b (r i) * walshSign b (s i)) =
      if r i = s i then 2 else 0 := by
    rw [Fintype.univ_bool]
    cases hr : r i <;> cases hs : s i <;> norm_num [hr, hs, walshSign]
  simp_rw [hbit]
  by_cases hrs : r = s
  · subst s
    simp
  · rw [ite_eq_right hrs]
    have hr : ∃ i, r i ≠ s i := by
      by_contra! he
      exact hrs (funext he)
    obtain ⟨i,hi⟩ := hr
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private theorem walsh_energy {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    (∑ x, (walshCoeff g x)^2) = (1 / (2 ^ n : ℝ)) * ∑ r, (g r)^2 := by
  classical
  let K : ℝ := 2^n
  have hK : K ≠ 0 := by dsimp [K]; positivity
  have hcoef (x : Fin n → Bool) : walshCoeff g x =
      (1/K) * ∑ r, g r * walshCharacter x r := by
    simp only [walshCoeff, walsh_character_parity, K]
  have hpair (x : Fin n → Bool) : (∑ r, g r * walshCharacter x r)^2 =
      ∑ r, ∑ s, (g r * g s) * (walshCharacter x r * walshCharacter x s) := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    ring
  have hreorder : (∑ x : Fin n → Bool, ∑ r, ∑ s,
      (g r * g s) * (walshCharacter x r * walshCharacter x s)) =
      ∑ r, ∑ s, (g r * g s) * (∑ x, walshCharacter x r * walshCharacter x s) := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_comm]
    simp only [Finset.mul_sum]
  have hdiag (r : Fin n → Bool) : (∑ s, (g r*g s) * (if r=s then K else 0)) = (g r)^2*K := by
    classical
    rw [Finset.sum_eq_single_of_mem r (Finset.mem_univ _)]
    · simp [pow_two]
    · intro s _ hs
      simp [hs.symm]
  calc
    _ = (1/K)^2 * (∑ x : Fin n → Bool, ∑ r, ∑ s,
        (g r * g s) * (walshCharacter x r * walshCharacter x s)) := by
      simp_rw [hcoef, mul_pow, hpair]
      rw [Finset.mul_sum]
    _ = (1/K)^2 * (∑ r, (g r)^2*K) := by
      rw [hreorder]
      simp only [walsh_orthogonal, ← show K = (2:ℝ)^n from rfl, hdiag]
    _ = _ := by
      change (1/K)^2 * (∑ r, (g r)^2*K) = (1/K)*(∑ r, (g r)^2)
      rw [← Finset.sum_mul]
      field_simp

private def subsetsOfBits (n : ℕ) : (Fin n → Bool) ≃ Finset (Fin n) where
  toFun x := Finset.univ.filter fun i => x i
  invFun S := fun i => decide (i ∈ S)
  left_inv x := by
    funext i
    cases h : x i <;> simp [h]
  right_inv S := by ext i; simp

private noncomputable def cubeCharacter {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) : ℝ :=
  ∏ i ∈ S, (if x i then -1 else 1)

private noncomputable def cubeCoeff {n : ℕ} (f : (Fin n → Bool) → ℝ) (S : Finset (Fin n)) : ℝ :=
  (1 / (2:ℝ)^n) * ∑ x, f x * cubeCharacter S x

private theorem cube_walsh {n : ℕ} (S : Finset (Fin n)) (x : Fin n → Bool) :
    cubeCharacter S x = walshCharacter ((subsetsOfBits n).symm S) x := by
  classical
  have hbit (i : Fin n) :
      walshSign ((subsetsOfBits n).symm S i) (x i) =
        if i ∈ S then (if x i then -1 else 1) else 1 := by
    by_cases hi : i ∈ S <;> simp [subsetsOfBits, walshSign, hi]
  unfold walshCharacter cubeCharacter
  simp_rw [hbit]
  have hs : (Finset.univ.filter (fun i => i ∈ S)) = S := by ext i; simp
  conv_rhs => rw [Finset.prod_ite, Finset.prod_const_one, mul_one, hs]

private theorem cube_parseval {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (∑ S : Finset (Fin n), (cubeCoeff f S)^2) =
      (1 / (2:ℝ)^n) * ∑ x, (f x)^2 := by
  have h (x : Fin n → Bool) : cubeCoeff f (subsetsOfBits n x) = walshCoeff f x := by
    simp only [cubeCoeff, cube_walsh, Equiv.symm_apply_apply, walshCoeff, walsh_character_parity]
  rw [← walsh_energy f]
  exact (Fintype.sum_equiv (subsetsOfBits n)
    (fun x => (walshCoeff f x)^2) (fun S => (cubeCoeff f S)^2) (fun x => by rw [h])).symm

private def flipBit {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j=i then !(x j) else x j

private theorem flip_involutive {n : ℕ} (i : Fin n) : Function.Involutive (flipBit i) := by
  intro x
  funext j
  by_cases h : j=i <;> simp [flipBit,h]

private theorem char_flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) (S : Finset (Fin n)) :
    cubeCharacter S (flipBit i x) = if i ∈ S then -cubeCharacter S x else cubeCharacter S x := by
  classical
  unfold cubeCharacter
  by_cases h : i ∈ S
  · rw [ite_eq_left h]
    rw [← Finset.prod_erase_mul _ _ h, ← Finset.prod_erase_mul _ _ h]
    have he : (∏ j ∈ S.erase i, (if flipBit i x j then (-1:ℝ) else 1)) =
        ∏ j ∈ S.erase i, (if x j then (-1:ℝ) else 1) := by
      apply Finset.prod_congr rfl
      intro j hj
      simp [flipBit,(Finset.mem_erase.mp hj).1]
    rw [he]
    cases hi : x i <;> simp [flipBit,hi]
  · rw [ite_eq_right h]
    apply Finset.prod_congr rfl
    intro j hj
    have hj' : j ≠ i := fun e => h (e ▸ hj)
    simp [flipBit,hj']

private theorem diff_coefficient {n : ℕ} (f : (Fin n → Bool) → ℝ) (i : Fin n) (S : Finset (Fin n)) :
    cubeCoeff (fun x => f x-f (flipBit i x)) S =
      if i ∈ S then 2*cubeCoeff f S else 0 := by
  classical
  let e : Equiv.Perm (Fin n → Bool) := ⟨flipBit i,flipBit i,flip_involutive i,flip_involutive i⟩
  have he : (∑ x, f (flipBit i x)*cubeCharacter S x) =
      ∑ x, f x*cubeCharacter S (flipBit i x) :=
    Fintype.sum_equiv e _ _ (fun x => by
      change f (flipBit i x)*cubeCharacter S x =
        f (flipBit i x)*cubeCharacter S (flipBit i (flipBit i x))
      rw [flip_involutive i x])
  unfold cubeCoeff
  simp only [sub_mul, Finset.sum_sub_distrib]
  rw [he]
  by_cases hi : i ∈ S
  · simp only [char_flip,hi,ite_true,mul_neg,Finset.sum_neg_distrib]
    ring
  · simp only [char_flip,hi,ite_false,sub_self,mul_zero]

private theorem cube_influence {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (∑ i : Fin n, (1/(2:ℝ)^(n+2)) * ∑ x, (f x-f (flipBit i x))^2) =
      ∑ S : Finset (Fin n), (S.card:ℝ)*(cubeCoeff f S)^2 := by
  classical
  have hscale (i : Fin n) : (1/(2:ℝ)^(n+2)) * (∑ x, (f x-f (flipBit i x))^2) =
      ∑ S : Finset (Fin n), if i ∈ S then (cubeCoeff f S)^2 else 0 := by
    have hp := cube_parseval (fun x => f x-f (flipBit i x))
    have he : (1/(2:ℝ)^(n+2)) = (1/4)*(1/(2:ℝ)^n) := by
      rw [pow_add, show (2:ℝ)^2=4 by norm_num]
      have hD : (2:ℝ)^n ≠ 0 := by positivity
      field_simp
    rw [he,mul_assoc,← hp, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S _
    rw [diff_coefficient]
    by_cases hi : i ∈ S <;> simp [hi,mul_pow]; ring
  simp_rw [hscale]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_filter]
  simp [nsmul_eq_mul]

private theorem cube_empty {n : ℕ} (f : (Fin n → Bool) → ℝ) : cubeCoeff f ∅ =
    (1 / (2:ℝ)^n) * ∑ x, f x := by simp [cubeCoeff, cubeCharacter]

private theorem cube_variance {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    (1/(2:ℝ)^n) * (∑ x, (f x - (1/(2:ℝ)^n)*(∑ y, f y))^2) =
      ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅, (cubeCoeff f S)^2 := by
  classical
  let D : ℝ := 2^n
  let μ := (1/D) * ∑ y, f y
  have hD : D ≠ 0 := by dsimp [D]; positivity
  change (1/D)*(∑ x, (f x-μ)^2) = _
  have hsum : (∑ x, (f x-μ)^2) = (∑ x, (f x)^2) - 2*μ*(∑ x, f x) + D*μ^2 := by
    simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have he : (∑ x, 2*f x*μ) = 2*μ*(∑ x, f x) := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [he]
    simp [Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,D]
  have hrew : (1/D)*((∑ x, (f x)^2)-2*μ*(∑ x, f x)+D*μ^2) =
      (1/D)*(∑ x, (f x)^2)-μ^2 := by
    dsimp [μ]
    field_simp
    ring
  rw [hsum,hrew]
  rw [show μ = cubeCoeff f ∅ from (cube_empty f).symm]
  change (1/(2:ℝ)^n)*(∑ x, (f x)^2) - (cubeCoeff f ∅)^2 = _
  rw [← cube_parseval, ← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
  ring

theorem target_theorem : target_conjecture := by
  intro n f c hc hdiff
  classical
  let mean := (1/(2:ℝ)^n) * ∑ x, f x
  have hscale : (1/(2:ℝ)^(n+2)) * ((2:ℝ)^n) = 1/4 := by
    rw [pow_add, show (2:ℝ)^2 = 4 by norm_num]
    have h : (2:ℝ)^n ≠ 0 := by positivity
    field_simp
  have hflip (i : Fin n) (x : Fin n → Bool) :
      flipBit i x = Function.update x i (!x i) := by
    funext j
    by_cases h : j = i <;> simp [flipBit, h]
  have hweight (i : Fin n) :
      (1/(2:ℝ)^(n+2)) * (∑ x, (f x-f (flipBit i x))^2) ≤ (1/4)*(c i)^2 := by
    have hs : (∑ x, (f x-f (flipBit i x))^2) ≤ (2:ℝ)^n * (c i)^2 := by
      calc
        _ ≤ ∑ _x : Fin n → Bool, (c i)^2 := by
          apply Finset.sum_le_sum
          intro x _
          have h := hdiff x i
          rw [← hflip] at h
          have hp := mul_le_mul h h (abs_nonneg _) (hc i)
          simpa only [← pow_two, sq_abs] using hp
        _ = _ := by simp [Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow]
    calc
      _ ≤ (1/(2:ℝ)^(n+2)) * ((2:ℝ)^n * (c i)^2) :=
        mul_le_mul_of_nonneg_left hs (by positivity)
      _ = _ := by rw [← mul_assoc,hscale]
  have hp : (1/(2:ℝ)^n) * (∑ x, (f x - mean)^2) ≤
      ∑ i : Fin n, (1/(2:ℝ)^(n+2)) * ∑ x, (f x - f (flipBit i x))^2 := by
    rw [cube_variance,cube_influence]
    apply le_trans (b := ∑ S ∈ (Finset.univ : Finset (Finset (Fin n))).erase ∅,
      (S.card:ℝ)*(cubeCoeff f S)^2)
    · apply Finset.sum_le_sum
      intro S hS
      have hc' : (1:ℝ) ≤ S.card := by
        exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hS).1))
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hc' (sq_nonneg (cubeCoeff f S))
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
  have he : (1/(2:ℝ)^n) * (∑ x, (f x)^2) - mean^2 =
      (1/(2:ℝ)^n) * (∑ x, (f x - mean)^2) := by
    rw [cube_variance, show mean = cubeCoeff f ∅ from (cube_empty f).symm, ← cube_parseval,
      ← Finset.sum_erase_add _ _ (Finset.mem_univ (∅ : Finset (Fin n)))]
    ring
  change (1/(2:ℝ)^n) * (∑ x, (f x)^2) - mean^2 ≤ _
  rw [he]
  conv_rhs => rw [Finset.mul_sum]
  exact hp.trans (Finset.sum_le_sum (fun i _ => hweight i))

#print axioms target_theorem

end SharpBounds

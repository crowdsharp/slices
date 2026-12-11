/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.GoldreichLevinListSizePrefactorBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : GoldreichLevinListSizePrefactorBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/go/goldreich-levin-list-size-prefactor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.Commute
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Goldreich–Levin Hadamard List-Decoding Size Constant (#{x : |ĝ(x)| ≥ 2ε} ≤ C / ε², Sharp C = 1/4) (`goldreich-levin-list-size-prefactor`):
    Smallest universal constant C > 0 such that #{x ∈ {0,1}ⁿ : |ĝ(x)| ≥ 2ε} ≤ C / ε² for every |g| ≤ 1 and ε > 0. -/
def GoldreichLevinListSizePrefactorBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n : ℕ) (g : (Fin n → Bool) → ℝ) (ε : ℝ),
    0 < ε →
    (∀ r : Fin n → Bool, |g r| ≤ 1) →
    ((Finset.univ.filter (fun x : Fin n → Bool =>
      2 * ε ≤ |(1 / (2 ^ n : ℝ)) * Finset.univ.sum (fun r : Fin n → Bool =>
        g r * (if ((Finset.univ.filter (fun i : Fin n => x i && r i)).card % 2 = 1)
               then (-1 : ℝ) else 1))|)).card : ℝ) ≤ C / (ε ^ 2)

private noncomputable def sign (b : Bool) : ℝ := if b then -1 else 1

private theorem sign_prod {ι : Type} (s : Finset ι) (p : ι → Bool) :
    (∏ i ∈ s, sign (p i)) = if ((s.filter fun i => p i).card % 2 = 1) then -1 else 1 := by
  classical
  unfold sign
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  rw [neg_one_pow_eq_pow_mod_two]
  rcases (show (s.filter fun i => p i).card % 2 = 0 ∨
      (s.filter fun i => p i).card % 2 = 1 by omega) with h|h <;> simp [h]

private theorem sum_bool_pair (f : Bool → ℝ) : ∑ i : Bool, f i = f true+f false := by
  rw [Fintype.univ_bool,Finset.sum_insert (by decide),Finset.sum_singleton]

private theorem local_sum (a b : Bool) :
    (∑ r : Bool, sign ((a != b) && r)) = if a=b then 2 else 0 := by
  rw [sum_bool_pair]
  cases a <;> cases b <;> norm_num [sign]

private theorem sign_ortho {n : ℕ} (x y : Fin n → Bool) :
    (∑ r : Fin n → Bool, ∏ i : Fin n, sign ((x i != y i) && r i)) =
      if x = y then (2:ℝ)^n else 0 := by
  rw [← Fintype.prod_sum (fun (i : Fin n) (t : Bool) => sign ((x i != y i) && t))]
  simp only [local_sum]
  by_cases h : x=y
  · subst y
    simp [Fintype.card_fin]
  · rw [ite_eq_right h]
    have hd : ∃ i, x i ≠ y i := by
      by_contra! hc
      exact h (funext hc)
    obtain ⟨i,hi⟩ := hd
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

private noncomputable def char {n : ℕ} (x r : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, sign (x i && r i)

private theorem char_card {n : ℕ} (x r : Fin n → Bool) :
    char x r = if ((Finset.univ.filter fun i : Fin n => x i && r i).card % 2 = 1)
      then -1 else 1 := sign_prod _ _

private theorem char_ortho {n : ℕ} (r s : Fin n → Bool) :
    (∑ x : Fin n → Bool, char x r*char x s) = if r=s then (2:ℝ)^n else 0 := by
  calc
    _ = ∑ x : Fin n → Bool, ∏ i : Fin n, sign ((r i != s i) && x i) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [char,char,← Finset.prod_mul_distrib]
      apply Finset.prod_congr rfl
      intro i _
      cases hx : x i <;> cases hr : r i <;> cases hs : s i <;> norm_num [sign,hx,hr,hs]
    _ = _ := sign_ortho r s

private noncomputable def coeffW {n : ℕ} (g : (Fin n → Bool) → ℝ) (x : Fin n → Bool) : ℝ :=
  (1/(2:ℝ)^n) * ∑ r : Fin n → Bool, g r * char x r

private theorem parsevalW {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    (∑ x : Fin n → Bool, (coeffW g x)^2) = (1/(2:ℝ)^n) * ∑ r : Fin n → Bool, (g r)^2 := by
  let D : ℝ := 2^n
  let A (x r s : Fin n → Bool) := (g r*g s)*(char x r*char x s)
  have hs (x : Fin n → Bool) : (coeffW g x)^2 =
      (1/D)^2 * ∑ r : Fin n → Bool, ∑ s : Fin n → Bool, A x r s := by
    unfold coeffW
    rw [mul_pow,show (∑ r : Fin n → Bool, g r*char x r)^2 =
      (∑ r : Fin n → Bool, g r*char x r)*(∑ r : Fin n → Bool, g r*char x r) from pow_two _,
      Finset.sum_mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro s _
    unfold A
    ring
  have swap : (∑ x : Fin n → Bool, ∑ r : Fin n → Bool, ∑ s : Fin n → Bool, A x r s) =
      ∑ r : Fin n → Bool, ∑ s : Fin n → Bool, ∑ x : Fin n → Bool, A x r s := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun r _ => Finset.sum_comm)
  have hin (r : Fin n → Bool) :
      (∑ s : Fin n → Bool, ∑ x : Fin n → Bool, A x r s) = (g r)^2 * D := by
    classical
    simp only [A,← Finset.mul_sum,char_ortho]
    rw [Finset.sum_eq_single r]
    · simp [pow_two,D]
    · intro s _ hsr
      simp [Ne.symm hsr]
    · simp
  rw [Finset.sum_congr rfl (fun x _ => hs x),← Finset.mul_sum,swap,
    Finset.sum_congr rfl (fun r _ => hin r),← Finset.sum_mul]
  change (1/D)^2 * ((∑ r : Fin n → Bool, (g r)^2)*D) = (1/D)*_
  field_simp [show D ≠ 0 by dsimp [D]; positivity]

theorem target_bound : GoldreichLevinListSizePrefactorBound (1/4) := by
  refine ⟨by norm_num,?_⟩
  intro n g ε hε hg
  let S := Finset.univ.filter (fun x : Fin n → Bool => 2*ε ≤ |coeffW g x|)
  simp_rw [← char_card]
  change (S.card:ℝ) ≤ (1/4)/ε^2
  have hs : (S.card:ℝ)*(2*ε)^2 ≤ ∑ x : Fin n → Bool, (coeffW g x)^2 := by
    calc
      _ = ∑ _x ∈ S, (2*ε)^2 := by simp [nsmul_eq_mul]
      _ ≤ ∑ x ∈ S, (coeffW g x)^2 := by
        apply Finset.sum_le_sum
        intro x hx
        have hh := (Finset.mem_filter.mp hx).2
        have he : 0 ≤ 2*ε := by positivity
        simpa [sq_abs] using pow_le_pow_left₀ he hh 2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => sq_nonneg _)
  have he : (∑ r : Fin n → Bool, (g r)^2) ≤ (2:ℝ)^n := by
    calc
      _ ≤ ∑ _r : Fin n → Bool, (1:ℝ) := by
        apply Finset.sum_le_sum
        intro r _
        simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (g r)) (hg r) 2
      _ = _ := by simp [Finset.sum_const,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow]
  rw [parsevalW] at hs
  have hb := mul_le_mul_of_nonneg_left he (show 0≤1/(2:ℝ)^n by positivity)
  rw [one_div_mul_cancel (by positivity : (2:ℝ)^n ≠ 0)] at hb
  have hh := hs.trans hb
  apply (le_div_iff₀ (sq_pos_of_pos hε)).2
  nlinarith only [hh]

theorem coefficient_floor (C : ℝ) (h : GoldreichLevinListSizePrefactorBound C) : 1/4 ≤ C := by
  let z : Fin 0 → Bool := fun _ => false
  have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {z} := by
    ext x
    have hx : x=z := funext (fun i => i.elim0)
    simpa only [Finset.mem_univ,Finset.mem_singleton,true_iff] using hx
  have hf : (Finset.univ : Finset (Fin 0)) = ∅ := by ext i; exact i.elim0
  have hc := h.2 0 (fun _ => 1) (1/2) (by norm_num) (by norm_num)
  rw [hu] at hc
  simp at hc
  linarith only [hc]

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds

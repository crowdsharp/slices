/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.BentFunction2BitFlatFourierBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : BentFunction2BitFlatFourierBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/be/bent-function-2bit-flat-fourier-min/ (exclude .lake/) -/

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

/-- Modular Non-Mathlib Component Constant — 2-Bit Bent Function Maximum-Flatness Walsh Amplitude (min_{x ∈ {0,1}²} |ĝ(x)| = 1/2) (`bent-function-2bit-flat-fourier-min`):
    Largest C ≤ 1/2 realized as min_x |ĝ(x)| by a {±1}-valued function on {0, 1}². -/
def BentFunction2BitFlatFourierBound (C : ℝ) : Prop :=
  0 < C ∧
  ∃ g : (Fin 2 → Bool) → ℝ,
    (∀ r : Fin 2 → Bool, g r = 1 ∨ g r = -1) ∧
    (∀ x : Fin 2 → Bool,
      C ≤ |(1 / 4 : ℝ) * Finset.univ.sum (fun r : Fin 2 → Bool =>
        g r * (if ((Finset.univ.filter (fun i : Fin 2 => x i && r i)).card % 2 = 1)
               then (-1 : ℝ) else 1))|)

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

private def pairBits (a b : Bool) : Fin 2 → Bool := Fin.cases a (fun _ => b)

private theorem pairBits_eta (x : Fin 2 → Bool) : pairBits (x 0) (x 1) = x := by
  funext i
  exact Fin.cases (by rfl) (fun j => by have : j=0 := Subsingleton.elim _ _; subst j; rfl) i

private noncomputable def bent (r : Fin 2 → Bool) : ℝ := sign (r 0 && r 1)

private theorem bent_value (x : Fin 2 → Bool) : |coeffW bent x| = 1/2 := by
  let e : (Fin 2 → Bool) ≃ Bool × Bool :=
    ⟨fun b => (b 0,b 1), fun p => pairBits p.1 p.2,pairBits_eta,fun _ => rfl⟩
  have he := Fintype.sum_equiv e (fun r => bent r*char x r)
    (fun p => bent (pairBits p.1 p.2)*char x (pairBits p.1 p.2))
    (fun r => by change _ = bent (pairBits (r 0) (r 1))*char x (pairBits (r 0) (r 1)); rw [pairBits_eta])
  unfold coeffW
  rw [he,Fintype.sum_prod_type]
  simp only [sum_bool_pair,char,Fin.prod_univ_two,bent,
    show ∀ a b, pairBits a b 0=a from fun _ _ => rfl,
    show ∀ a b, pairBits a b 1=b from fun _ _ => rfl]
  cases hx : x 0 <;> cases hy : x 1 <;> norm_num [sign,hx,hy]

theorem target_bound : BentFunction2BitFlatFourierBound (1/2) := by
  refine ⟨by norm_num,bent,?_ ,?_⟩
  · intro r
    unfold bent sign
    split <;> simp
  · intro x
    simp_rw [← char_card]
    simpa only [coeffW,show (2:ℝ)^2=4 by norm_num] using (bent_value x).ge

theorem coefficient_ceiling (C : ℝ) (h : BentFunction2BitFlatFourierBound C) : C ≤ 1/2 := by
  obtain ⟨hp,g,hg,hc⟩ := h
  simp_rw [← char_card] at hc
  have he : (∑ r : Fin 2 → Bool, (g r)^2) = 4 := by
    have hh (r : Fin 2 → Bool) : (g r)^2=(1:ℝ) := by rcases hg r with hr|hr <;> norm_num [hr]
    simp [hh,Finset.sum_const,Fintype.card_bool,nsmul_eq_mul]
  have hsq : (4:ℝ)*C^2 ≤ ∑ x : Fin 2 → Bool, (coeffW g x)^2 := by
    calc
      _ = ∑ _x : Fin 2 → Bool, C^2 := by
        simp [Finset.sum_const,Fintype.card_bool,nsmul_eq_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro x _
        have hh : C ≤ |coeffW g x| := by
          simpa only [coeffW,show (2:ℝ)^2=4 by norm_num] using hc x
        simpa [sq_abs] using pow_le_pow_left₀ hp.le hh 2
  rw [parsevalW,he] at hsq
  norm_num at hsq
  by_contra! hC
  nlinarith only [hsq,mul_pos (sub_pos.mpr hC) (show 0 < C+(1/2:ℝ) by linarith)]

#print axioms coefficient_ceiling

#print axioms target_bound

end SharpBounds

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-efron-stein-jackknife-variance`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-efron-stein-jackknife-variance/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring.RingNF

open scoped Classical

/- Variance induction reused from CrowdSharp record #30182 by ChubbyChaCha. -/
private noncomputable def avg {n : ℕ} (f : (Fin n → Bool) → ℝ) : ℝ := (1/(2:ℝ)^n)*∑ x,f x
private theorem split {n : ℕ} (f : (Fin (n+1) → Bool) → ℝ) :
    avg f = avg (fun x : Fin n → Bool => (f (Fin.cons true x)+f (Fin.cons false x))/2) := by
  have he := (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).sum_comp f
  rw [Fintype.sum_prod_type,Fintype.sum_bool] at he
  simp only [Fin.consEquiv_apply] at he
  unfold avg
  rw [← he]
  simp_rw [div_eq_mul_inv,← Finset.sum_mul,Finset.sum_add_distrib,pow_succ]
  ring
private theorem avg_le {n : ℕ} (f g : (Fin n → Bool) → ℝ) (h : ∀ x,f x≤g x) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun x _ => h x)) (by positivity)
private theorem cube {n : ℕ} (f : (Fin n → Bool) → ℝ) (c : Fin n → ℝ)
    (hc : ∀ i,0≤c i) (hf : ∀ x i,|f x-f (Function.update x i (!x i))|≤c i) :
    avg (fun x => (f x)^2) - (avg f)^2 ≤ (1/4)*∑ i,(c i)^2 := by
  induction n with
  | zero => simp [avg]
  | succ n ih =>
    let u (x : Fin n → Bool) := f (Fin.cons true x)
    let v (x : Fin n → Bool) := f (Fin.cons false x)
    let g (x : Fin n → Bool) := (u x+v x)/2
    have adj (b : Bool) (x : Fin n → Bool) (i : Fin n) :
        |f (Fin.cons b x)-f (Fin.cons b (Function.update x i (!x i)))| ≤ c i.succ := by
      simpa [Fin.cons_update] using hf (Fin.cons b x) i.succ
    have hg (x : Fin n → Bool) (i : Fin n) : |g x-g (Function.update x i (!x i))|≤ c i.succ := by
      obtain ⟨a,b⟩ := abs_le.mp (adj true x i)
      obtain ⟨e,k⟩ := abs_le.mp (adj false x i)
      apply abs_le.mpr
      dsimp [g,u,v]
      constructor <;> linarith
    have hi := ih g (fun i => c i.succ) (fun i => hc i.succ) hg
    have pair (x : Fin n → Bool) : |u x-v x|≤c 0 := by
      simpa [u,v,Fin.update_cons_zero] using hf (Fin.cons true x) 0
    have he := avg_le (fun x => ((u x)^2+(v x)^2)/2) (fun x => (g x)^2+(c 0)^2/4) (fun x => by
      have hs := pow_le_pow_left₀ (abs_nonneg _) (pair x) 2
      rw [sq_abs] at hs
      dsimp [g]
      nlinarith only [hs])
    have hcst : avg (fun x => (g x)^2+(c 0)^2/4) = avg (fun x => (g x)^2)+(c 0)^2/4 := by
      simp only [avg,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_pi_const,Fintype.card_bool,nsmul_eq_mul,Nat.cast_pow,Nat.cast_ofNat]
      field_simp
      <;> ring
    rw [hcst] at he
    rw [split (fun x => (f x)^2), split f, Fin.sum_univ_succ]
    change avg (fun x => ((u x)^2+(v x)^2)/2)-(avg g)^2 ≤ _
    linarith

open scoped Classical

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

theorem target_theorem : target_conjecture := by
  intro n f c hc hf
  exact cube f c hc hf

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem

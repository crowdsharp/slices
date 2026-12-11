import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq
import Mathlib.Tactic.Linarith.Frontend

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.KissingNumberDim5DelsarteUpperCapBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : KissingNumberDim5DelsarteUpperCapBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ki/kissing-number-dim5-delsarte-upper-cap/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Five-Dimensional Kissing Number Upper Bound (τ₅ ≤ C: Delsarte LP 46 → Bachoc–Vallentin 45 → Mittelmann–Vallentin 44 → Open 40!) (`kissing-number-dim5-delsarte-upper-cap`):
    Certified upper bound C on the 5-dimensional Euclidean kissing number tau_5. -/
def KissingNumberDim5DelsarteUpperCapBound (C : ℝ) : Prop :=
  40 ≤ C ∧
  ∀ (N : ℕ) (u : Fin N → Fin 5 → ℝ),
    (∀ i : Fin N, (∑ a : Fin 5, ((u i a) ^ 2)) = 1) →
    (∀ i j : Fin N, i ≠ j → (∑ a : Fin 5, u i a * u j a) ≤ (1 / 2 : ℝ)) →
    (N : ℝ) ≤ C

private def ksDot (x y : Fin 5 → ℝ) : ℝ := ∑ a, x a * y a

private def ksPositive {n : ℕ} (K : Fin n → Fin n → ℝ) : Prop :=
  ∀ w : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, w i * w j * K i j

private theorem ksRearrange {α : Type*} [Fintype α] {n : ℕ}
    (g : Fin n → Fin n → α → ℝ) :
    (∑ i, ∑ j, ∑ a, g i j a) = ∑ a, ∑ i, ∑ j, g i j a := by
  calc
    _ = ∑ i, ∑ a, ∑ j, g i j a :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

private theorem ksGram {α : Type*} [Fintype α] {n : ℕ} (F : Fin n → α → ℝ) :
    ksPositive (fun i j => ∑ a, F i a * F j a) := by
  intro w
  change 0 ≤ ∑ i, ∑ j, (w i*w j*(∑ a, F i a*F j a))
  calc
    0 ≤ ∑ a : α, (∑ i, w i*F i a)^2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    _ = ∑ a : α, ∑ i, ∑ j, (w i*F i a)*(w j*F j a) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [pow_two, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ => Finset.mul_sum ..
    _ = ∑ i, ∑ j, ∑ a : α, (w i*F i a)*(w j*F j a) := (ksRearrange _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring

private theorem ksDot_mul {n : ℕ} (u : Fin n → Fin 5 → ℝ)
    (K : Fin n → Fin n → ℝ) (hK : ksPositive K) :
    ksPositive (fun i j => ksDot (u i) (u j)*K i j) := by
  intro w
  change 0 ≤ ∑ i, ∑ j, (w i*w j*((∑ a, u i a*u j a)*K i j))
  calc
    0 ≤ ∑ a : Fin 5, ∑ i, ∑ j, ((w i*u i a)*(w j*u j a)*K i j) :=
      Finset.sum_nonneg fun a _ => hK (fun t => w t*u t a)
    _ = _ := by
      rw [← ksRearrange]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun a _ => by ring

private def ksDelta (a b : Fin 5) : ℝ := if a.val=b.val then 1 else 0

private noncomputable def ksQuad (x : Fin 5 → ℝ) (p : Fin 5 × Fin 5) : ℝ :=
  x p.1 * x p.2 - ksDelta p.1 p.2 / 5

private noncomputable def ksCubic (x : Fin 5 → ℝ) (p : Fin 5 × Fin 5 × Fin 5) : ℝ :=
  let (a,b,c) := p
  x a * x b * x c - (ksDelta a b*x c + ksDelta a c*x b + ksDelta b c*x a)/7

set_option maxRecDepth 2048 in
private theorem ksQuadGram (x y : Fin 5 → ℝ)
    (hx : ksDot x x = 1) (hy : ksDot y y = 1) :
    (∑ p : Fin 5 × Fin 5, ksQuad x p * ksQuad y p) = ksDot x y ^ 2 - 1/5 := by
  have h :
      (∑ p : Fin 5 × Fin 5, ksQuad x p * ksQuad y p) =
      ksDot x y ^ 2 - (ksDot x x + ksDot y y)/5 + 1/5 := by
    simp only [Fintype.sum_prod_type, ksDot, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [ksQuad, ksDelta, Fin.val_succ]
    ring
  rw [h, hx, hy]
  ring

set_option maxRecDepth 2048 in
private theorem ksCubicGram (x y : Fin 5 → ℝ)
    (hx : ksDot x x = 1) (hy : ksDot y y = 1) :
    (∑ p : Fin 5 × Fin 5 × Fin 5, ksCubic x p * ksCubic y p) = ksDot x y ^ 3 - 3/7 * ksDot x y := by
  have h :
      (∑ p : Fin 5 × Fin 5 × Fin 5, ksCubic x p * ksCubic y p) =
      ksDot x y ^ 3 - 3/7*(ksDot x x+ksDot y y)*ksDot x y + 3/7*ksDot x y := by
    simp only [Fintype.sum_prod_type, ksDot, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
    norm_num [ksCubic, ksDelta, Fin.val_succ]
    ring
  rw [h, hx, hy]
  ring

private noncomputable def ksPoly (t : ℝ) : ℝ := (t-1/2)*(t^2+99/100*t+4/25)^2

private theorem ksPoly_expand (t : ℝ) :
    ksPoly t = 6637/140000 + (1/10000)*t + (8429/28000)*(t^2-1/5) +
      (3101/10000)*(t^3-3/7*t) + (37/25)*(t*(t^3-3/7*t)) + t^5 := by
  unfold ksPoly
  ring

theorem target_bound : KissingNumberDim5DelsarteUpperCapBound (48) := by
  refine ⟨by norm_num, ?_⟩
  intro N u hunit hpair
  let t (i j : Fin N) := ksDot (u i) (u j)
  have hdiag (i : Fin N) : t i i = 1 := by
    simpa only [t, ksDot, pow_two] using hunit i
  have hOne : ksPositive t := ksGram u
  have hTwo : ksPositive (fun i j => (t i j)^2 - 1/5) := by
    have h := ksGram fun i : Fin N => ksQuad (u i)
    unfold ksPositive at h ⊢
    simpa only [ksQuadGram (u _) (u _) (hdiag _) (hdiag _), t] using h
  have hThree : ksPositive (fun i j => (t i j)^3 - 3/7*t i j) := by
    have h := ksGram fun i : Fin N => ksCubic (u i)
    unfold ksPositive at h ⊢
    simpa only [ksCubicGram (u _) (u _) (hdiag _) (hdiag _), t] using h
  have hFour : ksPositive (fun i j => t i j *((t i j)^3 - 3/7*t i j)) :=
    ksDot_mul u _ hThree
  have hFive : ksPositive (fun i j => (t i j)^5) := by
    have h := ksDot_mul u _ (ksDot_mul u _ (ksDot_mul u _ (ksDot_mul u _ hOne)))
    simpa only [t, pow_succ, pow_zero, one_mul, mul_assoc, ← mul_assoc] using h
  let w : Fin N → ℝ := fun _ => 1
  have s1 := hOne w
  have s2 := hTwo w
  have s3 := hThree w
  have s4 := hFour w
  have s5 := hFive w
  simp only [w, one_mul] at s1 s2 s3 s4 s5
  have lower : (6637/140000:ℝ)*(N:ℝ)^2 ≤ ∑ i, ∑ j, ksPoly (t i j) := by
    simp only [ksPoly_expand, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith only [s1,s2,s3,s4,s5]
  have upperRow (i : Fin N) : ∑ j, ksPoly (t i j) ≤ 1849/800 := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), hdiag]
    have hn : ∑ j ∈ Finset.univ.erase i, ksPoly (t i j) ≤ 0 := by
      apply Finset.sum_nonpos
      intro j hj
      have h : t i j ≤ 1/2 := hpair i j (Ne.symm (Finset.ne_of_mem_erase hj))
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _)
    have hf : ksPoly 1 = 1849/800 := by norm_num [ksPoly]
    rw [hf]
    linarith
  have upper : (∑ i, ∑ j, ksPoly (t i j)) ≤ (N:ℝ)*(1849/800) := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N))) (fun i _ => upperRow i)
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  by_contra! h
  have hN : 49 ≤ N := by exact_mod_cast h
  have hN' : (49:ℝ) ≤ N := by exact_mod_cast hN
  have hpos : 0 < (N:ℝ) := by linarith
  have hb := lower.trans upper
  have hcancel : (6637/140000:ℝ)*N ≤ 1849/800 := by
    apply le_of_mul_le_mul_right _ hpos
    nlinarith only [hb]
  linarith only [hN',hcancel]

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

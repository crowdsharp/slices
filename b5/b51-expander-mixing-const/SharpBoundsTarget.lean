/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/ex/b51-expander-mixing-const/ (exclude .lake/) -/

import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Classical

namespace SharpBounds

/-- Airtight Mathlib-bound spec for the Expander Mixing Lemma:
    for any `d`-regular `n`-vertex graph with nontrivial eigenvalues in `[-λ, λ]`,
    `|e(S, T) - (d/n)|S||T|| ≤ C · λ √(|S||T|)` (sharp `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (n d : ℕ) (adj : Fin n → Fin n → Bool) (lam : ℝ) (S T : Finset (Fin n)),
    1 ≤ n → 0 ≤ lam →
    (∀ u, adj u u = false) → (∀ u v, adj u v = adj v u) →
    (∀ u, (Finset.univ.filter (fun v : Fin n => adj u v = true)).card = d) →
    (∀ x : Fin n → ℝ, (∑ u : Fin n, x u) = 0 →
      |∑ u : Fin n, ∑ v : Fin n, if adj u v = true then x u * x v else 0| ≤ lam * ∑ u : Fin n, (x u) ^ 2) →
    |((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ S ∧ p.2 ∈ T ∧ adj p.1 p.2 = true)).card : ℝ) -
      ((d : ℝ) / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ)| ≤
      C * lam * Real.sqrt ((S.card : ℝ) * (T.card : ℝ))

private def squareNorm {n : ℕ} (x : Fin n → ℝ) : ℝ := ∑ u, x u ^ 2

private theorem squareNorm_nonneg {n : ℕ} (x : Fin n → ℝ) : 0 ≤ squareNorm x :=
  Finset.sum_nonneg fun u _ => sq_nonneg (x u)

private theorem squareNorm_zero {n : ℕ} {x : Fin n → ℝ} (hx : squareNorm x = 0) : x = 0 := by
  funext u
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (Fin n)))
    (f := fun v => x v ^ 2) (fun v _ => sq_nonneg (x v)) (Finset.mem_univ u)
  change x u ^ 2 ≤ squareNorm x at h
  rw [hx] at h
  change x u = 0
  nlinarith only [h, sq_nonneg (x u)]

private theorem squareNorm_smul {n : ℕ} (a : ℝ) (x : Fin n → ℝ) :
    squareNorm (a • x) = a ^ 2 * squareNorm x := by
  simp only [squareNorm, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.mul_sum]

private theorem squareNorm_parallelogram {n : ℕ} (x y : Fin n → ℝ) :
    squareNorm (x + y) + squareNorm (x - y) = 2 * squareNorm x + 2 * squareNorm y := by
  simp only [squareNorm, Pi.add_apply, Pi.sub_apply, ← Finset.sum_add_distrib, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u _
  ring

private theorem bilinear_rayleigh {n : ℕ} (B : LinearMap.BilinForm ℝ (Fin n → ℝ))
    (hs : B.IsSymm) (l : ℝ) (hl : 0 ≤ l)
    (hRay : ∀ x : Fin n → ℝ, (∑ u, x u) = 0 → |B x x| ≤ l * squareNorm x)
    (x y : Fin n → ℝ) (hx : ∑ u, x u = 0) (hy : ∑ u, y u = 0) :
    |B x y| ≤ l * Real.sqrt (squareNorm x * squareNorm y) := by
  by_cases hx₀ : squareNorm x = 0
  · rw [squareNorm_zero hx₀, map_zero, LinearMap.zero_apply, abs_zero]
    positivity
  by_cases hy₀ : squareNorm y = 0
  · rw [squareNorm_zero hy₀, map_zero, abs_zero]
    positivity
  let a : ℝ := Real.sqrt (squareNorm y)
  let b : ℝ := Real.sqrt (squareNorm x)
  let u := a • x
  let v := b • y
  have ha : 0 < a := Real.sqrt_pos.mpr (lt_of_le_of_ne (squareNorm_nonneg _) (Ne.symm hy₀))
  have hb : 0 < b := Real.sqrt_pos.mpr (lt_of_le_of_ne (squareNorm_nonneg _) (Ne.symm hx₀))
  have ha2 : a ^ 2 = squareNorm y := Real.sq_sqrt (squareNorm_nonneg _)
  have hb2 : b ^ 2 = squareNorm x := Real.sq_sqrt (squareNorm_nonneg _)
  have hp := hRay (u + v) (by
    simp [u, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx, hy])
  have hm := hRay (u - v) (by
    simp [u, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hx, hy])
  have hpol : B (u + v) (u + v) - B (u - v) (u - v) = 4 * (a * b) * B x y := by
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply,
      u, v, map_smul, LinearMap.smul_apply, smul_eq_mul, hs.eq y x]
    ring
  have hquad : squareNorm (u + v) + squareNorm (u - v) = 4 * (a * b) * (a * b) := by
    rw [squareNorm_parallelogram]
    change 2 * squareNorm (a • x) + 2 * squareNorm (b • y) = _
    rw [squareNorm_smul, squareNorm_smul, ← ha2, ← hb2]
    ring
  have hab : 0 < 4 * (a * b) := by positivity
  have habs : 4 * (a * b) * |B x y| ≤ 4 * (a * b) * (l * (a * b)) := by
    have hk : |B (u + v) (u + v) - B (u - v) (u - v)| ≤
        l * (squareNorm (u + v) + squareNorm (u - v)) := by
      refine abs_le.mpr ⟨?_, ?_⟩ <;> linarith only [(abs_le.mp hp).1, (abs_le.mp hp).2,
        (abs_le.mp hm).1, (abs_le.mp hm).2]
    rw [hpol, hquad, abs_mul, abs_of_pos hab] at hk
    convert hk using 1
    ring
  have h := le_of_mul_le_mul_left habs hab
  rw [Real.sqrt_mul (squareNorm_nonneg x)]
  convert h using 1
  dsimp [a, b]
  ring

private def indicator {n : ℕ} (S : Finset (Fin n)) (u : Fin n) : ℝ :=
  if u ∈ S then 1 else 0

private noncomputable def mean {n : ℕ} (S : Finset (Fin n)) : ℝ := (S.card : ℝ) / n

private theorem sum_indicator {n : ℕ} (S : Finset (Fin n)) :
    (∑ u, indicator S u) = (S.card : ℝ) := by simp [indicator]

private theorem centered_bounds {n : ℕ} (hn : (0 : ℝ) < n) (S : Finset (Fin n)) :
    let x := indicator S - fun _ => mean S
    (∑ u, x u) = 0 ∧ squareNorm x ≤ (S.card : ℝ) := by
  let c := mean S
  let f := indicator S
  let x : Fin n → ℝ := f - fun _ => c
  change (∑ u, x u) = 0 ∧ squareNorm x ≤ (S.card : ℝ)
  have hc : c * (n : ℝ) = (S.card : ℝ) := div_mul_cancel₀ _ hn.ne'
  have hf : ∑ u, f u = (S.card : ℝ) := sum_indicator S
  have hf2 (u : Fin n) : f u ^ 2 = f u := by by_cases h : u ∈ S <;> simp [f, indicator, h]
  constructor
  · simp only [x, Pi.sub_apply, Finset.sum_sub_distrib, hf, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    linarith only [hc]
  · have he (u : Fin n) : x u ^ 2 = f u - (2 * c) * f u + c ^ 2 := by
      change (f u - c) ^ 2 = _
      nlinarith only [hf2 u]
    simp only [squareNorm, he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hnonneg : 0 ≤ c * (S.card : ℝ) := mul_nonneg
      (div_nonneg (Nat.cast_nonneg _) hn.le) (Nat.cast_nonneg _)
    nlinarith only [congrArg (fun t : ℝ => c * t) hc, hnonneg]

theorem target_bound : target_pred 1 := by
  classical
  intro n d adj l S T hn hl _ hsym hreg hspec
  have hn' : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let A : Matrix (Fin n) (Fin n) ℝ := fun u v => if adj u v = true then 1 else 0
  let B := A.toBilin'
  have hsymB : B.IsSymm := Matrix.isSymm_toBilin'_iff_isSymm.mpr (by
    ext u v
    change A v u = A u v
    simp only [A, hsym v u])
  have hB (x y : Fin n → ℝ) :
      B x y = ∑ u, ∑ v, x u * A u v * y v := Matrix.toBilin'_apply _ _ _
  have hRay (x : Fin n → ℝ) (hx : ∑ u, x u = 0) : |B x x| ≤ l * squareNorm x := by
    rw [hB]
    have hi (u v : Fin n) :
        x u * A u v * x v = (if adj u v = true then x u * x v else 0) := by
      by_cases h : adj u v = true <;> simp [A, h]
    simpa only [hi, squareNorm] using hspec x hx
  have hrow (u : Fin n) : ∑ v, A u v = d := by
    simp only [A, Finset.sum_boole, hreg]
  have hconst (f : Fin n → ℝ) (c : ℝ) :
      B f (fun _ => c) = (∑ u, f u) * (d : ℝ) * c := by
    rw [hB]
    simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hrow]
    rw [← Finset.sum_mul]
  let x := indicator S - fun _ => mean S
  let y := indicator T - fun _ => mean T
  obtain ⟨hx, hxnorm⟩ := centered_bounds hn' S
  obtain ⟨hy, hynorm⟩ := centered_bounds hn' T
  have hmix := bilinear_rayleigh B hsymB l hl hRay x y hx hy
  have hedge :
      B (indicator S) (indicator T) =
        ((Finset.univ.filter (fun p : Fin n × Fin n => p.1 ∈ S ∧ p.2 ∈ T ∧ adj p.1 p.2 = true)).card : ℝ) := by
    rw [hB, Finset.natCast_card_filter, ← Finset.univ_product_univ, Finset.sum_product]
    apply Finset.sum_congr rfl
    intro u _
    apply Finset.sum_congr rfl
    intro v _
    by_cases hu : u ∈ S <;> by_cases hv : v ∈ T <;> by_cases huv : adj u v = true <;>
      simp [indicator, A, hu, hv, huv]
  have hcenter : B x y = B (indicator S) (indicator T) -
      ((d : ℝ) / (n : ℝ)) * (S.card : ℝ) * (T.card : ℝ) := by
    simp only [x, y, map_sub, LinearMap.sub_apply]
    rw [hsymB.eq (fun _ => mean S) (indicator T)]
    simp only [hconst, sum_indicator, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mean]
    field_simp [hn'.ne']
    ring
  have hnprod : squareNorm x * squareNorm y ≤ (S.card : ℝ) * T.card :=
    mul_le_mul hxnorm hynorm (squareNorm_nonneg _) (Nat.cast_nonneg _)
  have hlast := hmix.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hnprod) hl)
  rw [hcenter, hedge] at hlast
  simpa only [one_mul] using hlast

#print axioms target_bound

end SharpBounds

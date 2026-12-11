/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-quantum-klein-pinsker-entropy`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-quantum-klein-pinsker-entropy/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

open scoped Matrix

theorem refined_relative_entropy (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) :
    (a - b) ^ 2 / ((a + 2 * b) / 3) ≤ 2 * (a * Real.log (a / b) - a + b) := by
  rcases ha.eq_or_lt with rfl | ha
  · have hpos : 0 < (0 + 2 * b) / 3 := by positivity
    apply (div_le_iff₀ hpos).2
    simp
    nlinarith [sq_nonneg b]
  let f (t : ℝ) := t * Real.log t - (5 / 2 : ℝ) * t + 7 - (27 / 2 : ℝ) / (t + 2)
  let g (t : ℝ) := Real.log t - 3 / 2 + (27 / 2 : ℝ) / (t + 2) ^ 2
  have hf (t : ℝ) (ht : 0 < t) : HasDerivAt f (g t) t := by
    have hne : t + 2 ≠ 0 := by positivity
    have hdiv := (hasDerivAt_const t (27 / 2 : ℝ)).div ((hasDerivAt_id t).add_const 2) hne
    have h := ((((hasDerivAt_id t).mul (Real.hasDerivAt_log ht.ne')).sub
      ((hasDerivAt_id t).const_mul (5 / 2 : ℝ))).add_const 7).sub hdiv
    convert h using 1
    · rfl
    · dsimp [g]
      field_simp [ht.ne', hne] <;> ring
  have hg (t : ℝ) (ht : 0 < t) : HasDerivAt g (1 / t - 27 / (t + 2) ^ 3) t := by
    have hne : t + 2 ≠ 0 := by positivity
    have hdiv := (hasDerivAt_const t (27 / 2 : ℝ)).div
      (((hasDerivAt_id t).add_const 2).pow 2) (pow_ne_zero _ hne)
    have h := ((Real.hasDerivAt_log ht.ne').sub_const (3 / 2 : ℝ)).add hdiv
    convert h using 1
    · rfl
    · simp only [id_eq, Pi.pow_apply, zero_mul, zero_sub, Nat.cast_ofNat,
        Nat.reduceSub, pow_one, mul_one]
      field_simp [ht.ne', hne] <;> ring
  have hmono : MonotoneOn g (Set.Ioi 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    · exact fun t ht => (hg t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht' : 0 < t := interior_subset ht
      rw [(hg t ht').deriv, sub_nonneg, div_le_div_iff₀ (by positivity) ht']
      nlinarith [mul_nonneg (sq_nonneg (t - 1)) (show 0 ≤ t + 8 by positivity)]
  have hg0 : g 1 = 0 := by norm_num [g]
  have hf0 : f 1 = 0 := by norm_num [f]
  have hOnePos : (1 : ℝ) ∈ Set.Ioi 0 := by norm_num [Set.mem_Ioi]
  let z := a / b
  have hz : 0 < z := div_pos ha hb
  have hfz : 0 ≤ f z := by
    rw [← hf0]
    by_cases h : z ≤ 1
    · have hanti : AntitoneOn f (Set.Ioc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        · exact fun t ht => (hf t ht.1).continuousAt.continuousWithinAt
        · exact fun t ht => (hf t (interior_subset ht).1).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : t ∈ Set.Ioc 0 1 := interior_subset ht
          rw [(hf t ht'.1).deriv, ← hg0]
          exact hmono ht'.1 hOnePos ht'.2
      exact hanti ⟨hz, h⟩ ⟨zero_lt_one, le_rfl⟩ h
    · have hfmono : MonotoneOn f (Set.Ici 1) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 1)
        · exact fun t ht => (hf t (zero_lt_one.trans_le ht)).continuousAt.continuousWithinAt
        · exact fun t ht => (hf t (zero_lt_one.trans_le (interior_subset ht))).differentiableAt.differentiableWithinAt
        · intro t ht
          have ht' : 1 ≤ t := interior_subset ht
          rw [(hf t (zero_lt_one.trans_le ht')).deriv, ← hg0]
          exact hmono hOnePos (zero_lt_one.trans_le ht') ht'
      have hmem : (1 : ℝ) ∈ Set.Ici 1 := by norm_num [Set.mem_Ici]
      exact hfmono hmem (le_of_not_ge h) (le_of_not_ge h)
  have hbz : a = b * z := by dsimp [z]; field_simp
  have heq : (a - b) ^ 2 / ((a + 2 * b) / 3) - 2 * (a * Real.log z - a + b) = -2 * b * f z := by
    rw [hbz]
    dsimp only [f]
    field_simp [hb.ne', show z + 2 ≠ 0 by positivity,
      show b * z + 2 * b ≠ 0 by positivity] <;> ring
  exact sub_nonpos.mp (heq.trans_le (mul_nonpos_of_nonpos_of_nonneg (by linarith) hfz))

example (b : ℝ) (hb : 0 < b) :
    (1 - b) ^ 2 / ((1 + 2 * b) / 3) ≤ 2 * (Real.log (1 / b) - 1 + b) := by
  simpa using refined_relative_entropy 1 b zero_le_one hb

theorem finite_pinsker {I : Type*} [Fintype I] (P Q : I → ℝ)
    (hPQ : ∀ i, 0 ≤ P i ∧ 0 < Q i) (hP : ∑ i, P i = 1) (hQ : ∑ i, Q i = 1) :
    (((1 / 2 : ℝ) * ∑ i, |P i - Q i|) ^ 2) ≤
      (1 / 2 : ℝ) * ∑ i, P i * Real.log (P i / Q i) := by
  let d (i : I) := (P i + 2 * Q i) / 3
  let t (i : I) := (P i - Q i) ^ 2 / d i
  have hd (i : I) : 0 < d i := by
    dsimp only [d]
    have := (hPQ i).1
    have := (hPQ i).2
    positivity
  have hd₁ : ∑ i, d i = 1 := by
    simp only [d, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hP, hQ]
    norm_num
  have ht : ∀ i, 0 ≤ t i := fun i => div_nonneg (sq_nonneg _) (hd i).le
  have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (R := ℝ) Finset.univ
    (fun i _ => ht i) (fun i _ => (hd i).le)
    (fun i _ => by
      rw [sq_abs, show t i * d i = (P i - Q i) ^ 2 from div_mul_cancel₀ _ (hd i).ne'])
  have hsum : (∑ i, t i) ≤ 2 * ∑ i, P i * Real.log (P i / Q i) := by
    calc
      _ ≤ ∑ i, 2 * (P i * Real.log (P i / Q i) - P i + Q i) := Finset.sum_le_sum
        (fun i _ => refined_relative_entropy _ _ (hPQ i).1 (hPQ i).2)
      _ = _ := by rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, hP, hQ]; ring
  rw [hd₁, mul_one] at hCS
  nlinarith [hCS.trans hsum]

example {n : ℕ} (P Q : Fin n → ℝ) (h : ∀ i, 0 ≤ P i ∧ 0 < Q i)
    (hP : ∑ i, P i = 1) (hQ : ∑ i, Q i = 1) :
    (((1 / 2 : ℝ) * ∑ i, |P i - Q i|) ^ 2) ≤ (1 / 2 : ℝ) * ∑ i, P i * Real.log (P i / Q i) :=
  finite_pinsker P Q h hP hQ


namespace SharpBounds

/-- Grand Problem Specification — Quantum Relative Entropy Positivity & Quantum Pinsker Bound (`summit-quantum-klein-pinsker-entropy`):
    For any orthonormal eigenbases `U, V` of `ℝ^n` and strictly positive density spectra `p, q ∈ Δ_n`, the non-commuting
    quantum relative entropy `D(ρ ‖ σ) = ∑_i p_i log p_i - ∑_{i,j} p_i ⟨U_i, V_j⟩² log q_j` dominates twice the squared
    total-variation distance between `p` and the pinched spectrum `M q` (simultaneously proving Klein's inequality `D(ρ ‖ σ) ≥ 0`).
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-quantum-klein-pinsker-entropy/`. -/
def target_conjecture : Prop :=
  ∀ (n : ℕ) (U V : Fin n → (Fin n → ℝ)) (p q : Fin n → ℝ),
    (∀ i k : Fin n, (∑ r : Fin n, U i r * U k r) = if i = k then 1 else 0) →
    (∀ j k : Fin n, (∑ r : Fin n, V j r * V k r) = if j = k then 1 else 0) →
    (∀ i : Fin n, 0 < p i ∧ 0 < q i) →
    (∑ i : Fin n, p i = 1) →
    (∑ j : Fin n, q j = 1) →
    (((1 / 2 : ℝ) * ∑ i : Fin n, |p i - ∑ j : Fin n, ((∑ r : Fin n, U i r * V j r) ^ 2) * q j|) ^ 2) ≤
      (1 / 2 : ℝ) * ((∑ i : Fin n, p i * Real.log (p i)) -
        ∑ i : Fin n, ∑ j : Fin n, p i * ((∑ r : Fin n, U i r * V j r) ^ 2) * Real.log (q j))

theorem target_theorem : target_conjecture := by
  classical
  intro n U V p q hU hV hpq hp hq
  let A : Matrix (Fin n) (Fin n) ℝ := U
  let B : Matrix (Fin n) (Fin n) ℝ := V
  let D : Matrix (Fin n) (Fin n) ℝ := A * Bᵀ
  have hA : A * Aᵀ = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hU i k
  have hB : B * Bᵀ = 1 := by
    ext j k
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact hV j k
  have hB' : Bᵀ * B = 1 := mul_eq_one_comm.mp hB
  have hD : D * Dᵀ = 1 := by
    change (A * Bᵀ) * (A * Bᵀ)ᵀ = 1
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      _ = A * ((Bᵀ * B) * Aᵀ) := by simp only [mul_assoc]
      _ = 1 := by rw [hB', one_mul, hA]
  have hD' : Dᵀ * D = 1 := mul_eq_one_comm.mp hD
  let W (i j : Fin n) := (D i j) ^ 2
  have hrow (i : Fin n) : ∑ j, W i j = 1 := by
    simpa [W, Matrix.mul_apply, pow_two] using
      congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X i i) hD
  have hcol (j : Fin n) : ∑ i, W i j = 1 := by
    simpa [W, Matrix.mul_apply, pow_two] using
      congrArg (fun X : Matrix (Fin n) (Fin n) ℝ => X j j) hD'
  have hW (i j : Fin n) : 0 ≤ W i j := sq_nonneg _
  let mean (i : Fin n) := ∑ j, W i j * q j
  have hmean (i : Fin n) : 0 < mean i := by
    have hex : ∃ j, 0 < W i j := by
      by_contra! h
      have hz := Finset.sum_nonpos (s := Finset.univ) (fun j _ => h j)
      rw [hrow] at hz
      exact (not_le_of_gt zero_lt_one) hz
    obtain ⟨j, hj⟩ := hex
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hW i k) (hpq k).2.le)
      ⟨j, Finset.mem_univ _, mul_pos hj (hpq j).2⟩
  have hmean_sum : ∑ i, mean i = 1 := by
    simp only [mean]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, hcol, one_mul, hq]
  have hJensen (i : Fin n) : (∑ j, W i j * Real.log (q j)) ≤ Real.log (mean i) := by
    have hlog (j : Fin n) : Real.log (q j) ≤ Real.log (mean i) + (q j / mean i - 1) := by
      have h := Real.log_le_sub_one_of_pos (div_pos (hpq j).2 (hmean i))
      rw [Real.log_div (hpq j).2.ne' (hmean i).ne'] at h
      linarith
    calc
      _ ≤ ∑ j, W i j * (Real.log (mean i) + (q j / mean i - 1)) :=
        Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hlog j) (hW i j))
      _ = Real.log (mean i) := by
        simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
          mul_one, div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul, hrow, one_mul]
        change Real.log (mean i) + (mean i * (mean i)⁻¹ - 1) = _
        rw [mul_inv_cancel₀ (hmean i).ne']
        ring
  have hrel : (∑ i, p i * Real.log (p i / mean i)) ≤
      (∑ i, p i * Real.log (p i)) - ∑ i, ∑ j, p i * W i j * Real.log (q j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum (fun i _ => ?_)
    rw [Real.log_div (hpq i).1.ne' (hmean i).ne', mul_sub]
    apply sub_le_sub_left
    simpa only [Finset.mul_sum, ← mul_assoc] using mul_le_mul_of_nonneg_left (hJensen i) (hpq i).1.le
  have h := (finite_pinsker p mean (fun i => ⟨(hpq i).1.le, hmean i⟩) hp hmean_sum).trans
    (mul_le_mul_of_nonneg_left hrel (by norm_num))
  have hDapply (i j : Fin n) : D i j = ∑ r, U i r * V j r := by
    change (A * Bᵀ) i j = _
    rw [Matrix.mul_apply]
    rfl
  simpa only [mean, W, hDapply] using h

end SharpBounds

#print axioms SharpBounds.target_theorem

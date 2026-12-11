/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-lp-strong-duality-minimax`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-lp-strong-duality-minimax/ (exclude .lake/) -/

import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.Order.Lattice
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace SharpBounds

/-- Grand Problem Specification — Von Neumann Minimax Saddle-Point Theorem (`summit-lp-strong-duality-minimax`):
    For every nonempty finite `m × n` real payoff matrix `A`, there exist mixed strategies `p ∈ Δ_m`, `q ∈ Δ_n`,
    and game value `v : ℝ` such that `p` guarantees expected payoff `≥ v` against every column and `q` caps expected
    loss at `≤ v` against every row.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-lp-strong-duality-minimax/`. -/
def target_conjecture : Prop :=
  ∀ (m n : ℕ) (A : Fin m → Fin n → ℝ),
    1 ≤ m → 1 ≤ n →
    ∃ (p : Fin m → ℝ) (q : Fin n → ℝ) (v : ℝ),
      (∀ i : Fin m, 0 ≤ p i) ∧ (∑ i : Fin m, p i = 1) ∧
      (∀ j : Fin n, 0 ≤ q j) ∧ (∑ j : Fin n, q j = 1) ∧
      (∀ j : Fin n, v ≤ ∑ i : Fin m, p i * A i j) ∧
      (∀ i : Fin m, (∑ j : Fin n, A i j * q j) ≤ v)

theorem target_theorem : target_conjecture := by
  classical
  intro m n A hm hn
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  let payoff : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) := LinearMap.pi fun j =>
    ∑ i, A i j • (LinearMap.proj i : (Fin m → ℝ) →ₗ[ℝ] ℝ)
  have hpay (p : Fin m → ℝ) (j : Fin n) : payoff p j = ∑ i, p i * A i j := by
    simp [payoff, LinearMap.sum_apply, mul_comm]
  have hpcont (j : Fin n) : Continuous (fun p : Fin m → ℝ => payoff p j) := by
    simp only [hpay]
    exact continuous_finsetSum _ (fun i _ => (continuous_apply i).mul continuous_const)
  have hj : (Finset.univ : Finset (Fin n)).Nonempty := ⟨j₀, Finset.mem_univ _⟩
  let value (p : Fin m → ℝ) := Finset.univ.inf' hj (payoff p)
  have hvalue : Continuous value := Continuous.finset_inf'_apply hj (fun j _ => hpcont j)
  obtain ⟨p, hp, hpm⟩ := (isCompact_stdSimplex ℝ (Fin m)).exists_isMaxOn
    ⟨Pi.single i₀ 1, single_mem_stdSimplex ℝ i₀⟩ hvalue.continuousOn
  let v := value p
  let best := payoff '' stdSimplex ℝ (Fin m)
  let upper := ⋂ j : Fin n, (fun y : Fin n → ℝ => y j) ⁻¹' Set.Ioi v
  have hConvBest : Convex ℝ best := (convex_stdSimplex ℝ (Fin m)).linear_image payoff
  have hConvUpper : Convex ℝ upper := convex_iInter fun j =>
    (convex_Ioi v).linear_preimage (LinearMap.proj j : (Fin n → ℝ) →ₗ[ℝ] ℝ)
  have hOpen : IsOpen upper := isOpen_iInter_of_finite fun j => isOpen_Ioi.preimage (continuous_apply j)
  have hu (y : Fin n → ℝ) : y ∈ upper ↔ ∀ j, v < y j := by simp [upper]
  have hd : Disjoint upper best := by
    refine Set.disjoint_left.mpr ?_
    intro y hy hy'
    obtain ⟨a, ha, rfl⟩ := hy'
    have hgt : v < value a := (Finset.lt_inf'_iff (H := hj)).2 fun j _ => (hu _).mp hy j
    exact (not_lt_of_ge (hpm ha)) hgt
  obtain ⟨L, b, hup, hlow⟩ := geometric_hahn_banach_open hConvUpper hOpen hConvBest hd
  let basis (j : Fin n) : Fin n → ℝ := Pi.single j 1
  let coeff (j : Fin n) := -L (basis j)
  let base : Fin n → ℝ := fun _ => v + 1
  have hbase : L base < b := hup base ((hu _).2 fun _ => by dsimp [base]; linarith)
  have hcoeff (j : Fin n) : 0 ≤ coeff j := by
    by_contra! h
    have hdir : 0 < L (basis j) := by dsimp [coeff] at h; linarith
    let t := (b - L base + 1) / L (basis j)
    have ht : 0 < t := div_pos (by linarith) hdir
    have hmem : base + t • basis j ∈ upper := (hu _).2 fun k => by
      change v < (v + 1) + t * basis j k
      have hb0 : 0 ≤ basis j k := by by_cases e : k = j <;> simp [basis, Pi.single_apply, e]
      linarith [mul_nonneg ht.le hb0]
    have hbad := hup _ hmem
    rw [map_add, map_smul] at hbad
    change L base + t * L (basis j) < b at hbad
    dsimp only [t] at hbad
    rw [div_mul_cancel₀ _ hdir.ne'] at hbad
    linarith
  have hrepr (y : Fin n → ℝ) : L y = -(∑ j, y j * coeff j) := by
    have hy : (∑ j, y j • basis j) = y := by
      ext k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Fintype.sum_eq_single k]
      · simp [basis]
      · intro j hj
        simp [basis, Pi.single_apply, Ne.symm hj]
    conv_lhs => rw [← hy]
    simp only [map_sum, map_smul, smul_eq_mul, coeff, mul_neg, Finset.sum_neg_distrib, neg_neg]
  let S := ∑ j, coeff j
  have hs : 0 < S := by
    by_contra! hS
    have hzero (j : Fin n) : coeff j = 0 := le_antisymm
      ((Finset.single_le_sum (fun k _ => hcoeff k) (Finset.mem_univ j)).trans hS) (hcoeff j)
    have hL0 (y : Fin n → ℝ) : L y = 0 := by simp [hrepr, hzero]
    have h1 := hlow (payoff p) ⟨p, hp, rfl⟩
    rw [hL0] at h1 hbase
    linarith
  have hrow (i : Fin m) : A i ∈ best := by
    refine ⟨Pi.single i 1, single_mem_stdSimplex ℝ i, ?_⟩
    ext j
    rw [hpay, Fintype.sum_eq_single i]
    · simp
    · intro k hk
      simp [Pi.single_apply, Ne.symm hk]
  refine ⟨p, fun j => coeff j / S, v, hp.1, hp.2, fun j => div_nonneg (hcoeff j) hs.le,
    ?_, ?_, ?_⟩
  · simp only [div_eq_mul_inv, ← Finset.sum_mul]
    exact mul_inv_cancel₀ hs.ne'
  · intro j
    rw [← hpay]
    exact Finset.inf'_le _ (Finset.mem_univ j)
  · intro i
    simp only [div_eq_mul_inv, ← mul_assoc, ← Finset.sum_mul]
    rw [← div_eq_mul_inv]
    apply (div_le_iff₀ hs).2
    by_contra! h
    let t := ((∑ j, A i j * coeff j) - v * S) / (2 * S)
    have ht : 0 < t := div_pos (sub_pos.mpr h) (mul_pos (by norm_num) hs)
    have hu' := hup (fun _ => v + t) ((hu _).2 fun _ => by linarith)
    have hl' := hlow (A i) (hrow i)
    rw [hrepr, ← Finset.mul_sum] at hu'
    rw [hrepr] at hl'
    change -((v + t) * S) < b at hu'
    have ht' : t * (2 * S) = (∑ j, A i j * coeff j) - v * S :=
      div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hs.ne')
    nlinarith [hu', hl', ht']

end SharpBounds

#print axioms SharpBounds.target_theorem

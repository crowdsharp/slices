/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-shapley-value-axiomatic-uniqueness`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-shapley-value-axiomatic-uniqueness/ (exclude .lake/) -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

noncomputable section

/- @donor: finite-unanimity-game-basis | A linear functional on normalized finite games is determined by its values on nonempty unanimity games -/
namespace SharpBounds

private def unanimity {n : ℕ} (T S : Finset (Fin n)) : ℝ := if T ⊆ S then 1 else 0
private def indicator {n : ℕ} (T S : Finset (Fin n)) : ℝ := if T = S then 1 else 0

private theorem linear_indicators {n : ℕ} (F : (Finset (Fin n) → ℝ) → ℝ)
    (hlin : ∀ (a b : ℝ) v w, F (fun S => a*v S+b*w S) = a*F v+b*F w)
    (hU : ∀ T : Finset (Fin n), T.Nonempty → F (unanimity T) = 0)
    (v : Finset (Fin n) → ℝ) (hv : v ∅ = 0) : F v = 0 := by
  classical
  have h0 : F 0 = 0 := by
    change F (fun _ => 0) = 0
    simpa using (hlin 0 0 0 0)
  have hadd (f g : Finset (Fin n) → ℝ) : F (f+g) = F f+F g := by
    change F (fun S => f S+g S) = _
    simpa only [one_mul] using hlin 1 1 f g
  have hscale (a : ℝ) (f : Finset (Fin n) → ℝ) : F (a • f) = a*F f := by
    change F (fun S => a*f S) = _
    simpa only [zero_mul, add_zero] using hlin a 0 f 0
  have hsum_apply (S : Finset (Finset (Fin n)))
      (f : Finset (Fin n) → Finset (Fin n) → ℝ) (x : Finset (Fin n)) :
      (∑ T ∈ S, f T) x = ∑ T ∈ S, f T x := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [ha, Pi.add_apply, ih]
  have hsum (S : Finset (Finset (Fin n))) (g : Finset (Fin n) → Finset (Fin n) → ℝ) :
      F (∑ T ∈ S, g T) = ∑ T ∈ S, F (g T) := by
    induction S using Finset.induction_on with
    | empty => simpa using h0
    | insert a s ha ih => simp [ha, hadd, ih]
  have hI' (C : Finset (Fin n)) :
      ∀ T : Finset (Fin n), Finset.univ \ T = C → T.Nonempty → F (indicator T) = 0 := by
    induction C using Finset.strongInductionOn
    rename_i C ih
    intro T hC ht
    let U := Finset.univ.filter (fun S : Finset (Fin n) => T ⊆ S)
    have hUT : T ∈ U := by simp [U]
    have hfun : unanimity T = ∑ S ∈ U, indicator S := by
      funext S
      simp only [hsum_apply, indicator, Finset.sum_ite_eq', U, Finset.mem_filter,
        Finset.mem_univ, true_and, unanimity]
    have hsumzero : (∑ S ∈ U.erase T, F (indicator S)) = 0 := by
      refine Finset.sum_eq_zero fun S hS => ?_
      have hsub : T ⊆ S := (Finset.mem_filter.mp (Finset.mem_erase.mp hS).2).2
      have hss : T ⊂ S := Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, (Finset.mem_erase.mp hS).1.symm⟩
      have hD : Finset.univ \ S ⊂ C := by
        rw [← hC]
        apply Finset.ssubset_iff_subset_ne.mpr
        refine ⟨fun j hj => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
          fun hjT => (Finset.mem_sdiff.mp hj).2 (hsub hjT)⟩, ?_⟩
        obtain ⟨j, hjS, hjT⟩ := Finset.exists_of_ssubset hss
        intro he
        have hj : j ∈ Finset.univ \ T := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjT⟩
        exact (Finset.mem_sdiff.mp (he.symm ▸ hj)).2 hjS
      exact ih _ hD S rfl (ht.mono hsub)
    have h := hU T ht
    rw [hfun, hsum, ← Finset.sum_erase_add _ _ hUT, hsumzero, zero_add] at h
    exact h
  have hv_rep : v = ∑ T : Finset (Fin n), v T • indicator T := by
    funext S
    simp only [hsum_apply, Pi.smul_apply, smul_eq_mul, indicator, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [hv_rep, hsum]
  apply Finset.sum_eq_zero
  intro T _
  rw [hscale]
  by_cases h : T.Nonempty
  · simp [hI' _ T rfl h]
  · have hz : T = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp [hz,hv]

example {n : ℕ} (v : Finset (Fin n) → ℝ) (hv : v ∅ = 0) :
    v ∅ = 0 :=
  linear_indicators (fun u : Finset (Fin n) → ℝ => u ∅) (fun _ _ _ _ => rfl)
    (fun T hT => by simp [unanimity, hT.ne_empty]) v hv

end SharpBounds
/- @end_donor -/

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Shapley's Cooperative Game Value Axiomatic Uniqueness & Marginal-Contribution Theorem (`summit-shapley-value-axiomatic-uniqueness`):
    There exists a UNIQUE linear allocation operator φ : (2^{[n]} → ℝ)_0 → ℝ^n satisfying Efficiency (∑_i φ_i(v) = v([n])), Symmetry, Null-Player (v(S ∪ {i}) = v(S) ⇒ φ_i(v) = 0), and Additivity — given explicitly by φ_i(v) = (1/n!) ∑_{π ∈ S_n} (v(P_i^π ∪ {i}) − v(P_i^π))!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-shapley-value-axiomatic-uniqueness/`. -/
def target_conjecture : Prop :=
  -- Formalizes Shapley's 1953 Existence & Axiomatic Uniqueness Theorem over n-player cooperative games v (v ∅ = 0):
  ∀ (n : ℕ), 1 ≤ n →
    let shapley : (Finset (Fin n) → ℝ) → Fin n → ℝ :=
      fun v i =>
        (1 / (Nat.factorial n : ℝ)) *
        ∑ π : Equiv.Perm (Fin n),
          let pre := Finset.univ.filter (fun j : Fin n => π j < π i)
          v (insert i pre) - v pre
    -- (1) Shapley's formula satisfies Efficiency, Null-Player, Symmetry, and Additivity:
    (∀ v : Finset (Fin n) → ℝ, v ∅ = 0 → ∑ i : Fin n, shapley v i = v Finset.univ) ∧
    (∀ (v : Finset (Fin n) → ℝ) (i : Fin n),
      (∀ S : Finset (Fin n), v (insert i S) = v S) → shapley v i = 0) ∧
    -- (2) Any linear (additive + homogeneous) operator ψ satisfying Efficiency, Symmetry, and Null-Player equals shapley!
    (∀ ψ : (Finset (Fin n) → ℝ) → Fin n → ℝ,
      (∀ (a b : ℝ) (v w : Finset (Fin n) → ℝ), ∀ i : Fin n,
        ψ (fun S => a * v S + b * w S) i = a * ψ v i + b * ψ w i) →
      (∀ v : Finset (Fin n) → ℝ, v ∅ = 0 → ∑ i : Fin n, ψ v i = v Finset.univ) →
      (∀ (v : Finset (Fin n) → ℝ) (i j : Fin n),
        (∀ S : Finset (Fin n), i ∉ S → j ∉ S → v (insert i S) = v (insert j S)) → ψ v i = ψ v j) →
      (∀ (v : Finset (Fin n) → ℝ) (i : Fin n),
        (∀ S : Finset (Fin n), v (insert i S) = v S) → ψ v i = 0) →
      ∀ v : Finset (Fin n) → ℝ, v ∅ = 0 → ∀ i : Fin n, ψ v i = shapley v i)

private def orderPrefix {n : ℕ} (p : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (p i).val < k)

private def marginal {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n)
    (p : Equiv.Perm (Fin n)) : ℝ :=
  v (insert i (orderPrefix p (p i).val)) - v (orderPrefix p (p i).val)

private def shapleyAverage {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  (1 / (n.factorial : ℝ)) * ∑ p, marginal v i p

private theorem prefix_insert {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    insert i (orderPrefix p (p i).val) = orderPrefix p ((p i).val+1) := by
  ext j
  simp only [orderPrefix, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (rfl | hl) <;> omega
  · intro h
    by_cases hj : (p j).val = (p i).val
    · exact Or.inl (p.injective (Fin.ext hj))
    · exact Or.inr (by omega)

private theorem prefix_telescope {n : ℕ} (p : Equiv.Perm (Fin n)) (v : Finset (Fin n) → ℝ) :
    (∑ i, marginal v i p) = v Finset.univ - v ∅ := by
  simp only [marginal, prefix_insert]
  rw [Equiv.sum_comp p (fun j : Fin n => v (orderPrefix p (j.val+1)) - v (orderPrefix p j.val))]
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => v (orderPrefix p (k+1)) - v (orderPrefix p k))]
  have htel (f : ℕ → ℝ) (m : ℕ) :
      (∑ k ∈ Finset.range m, (f (k+1)-f k)) = f m-f 0 := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih]; ring
  rw [htel (fun k => v (orderPrefix p k)) n]
  have h0 : orderPrefix p 0 = ∅ := by ext; simp [orderPrefix]
  have hn : orderPrefix p n = Finset.univ := by ext; simp [orderPrefix, (p _).isLt]
  rw [h0, hn]

private theorem shapley_efficient {n : ℕ} (v : Finset (Fin n) → ℝ) (hv : v ∅ = 0) :
    (∑ i, shapleyAverage v i) = v Finset.univ := by
  simp only [shapleyAverage, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [prefix_telescope, hv, sub_zero, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have h : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp [h]

private theorem shapley_null {n : ℕ} (v : Finset (Fin n) → ℝ) (i : Fin n)
    (h : ∀ S, v (insert i S) = v S) : shapleyAverage v i = 0 := by
  simp [shapleyAverage, marginal, h]

private theorem shapley_linear {n : ℕ} (a b : ℝ) (v w : Finset (Fin n) → ℝ) (i : Fin n) :
    shapleyAverage (fun S => a*v S+b*w S) i =
      a*shapleyAverage v i + b*shapleyAverage w i := by
  have he (p : Equiv.Perm (Fin n)) :
      marginal (fun S => a*v S+b*w S) i p = a*marginal v i p+b*marginal w i p := by
    unfold marginal
    ring
  simp only [shapleyAverage, he, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem unanimity_null {n : ℕ} {T : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ T) (S : Finset (Fin n)) : unanimity T (insert i S) = unanimity T S := by
  have he : T ⊆ insert i S ↔ T ⊆ S := ⟨fun h j hj => (Finset.mem_insert.mp (h hj)).resolve_left
      (fun he => hi (he ▸ hj)), fun h _ hj => Finset.mem_insert_of_mem (h hj)⟩
  simp only [unanimity, he]

private theorem unanimity_symmetry {n : ℕ} {T : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ T) (hj : j ∈ T) (S : Finset (Fin n)) (hsi : i ∉ S) (hsj : j ∉ S) :
    unanimity T (insert i S) = unanimity T (insert j S) := by
  by_cases hij : i=j
  · rw [hij]
  · have h₁ : ¬ T ⊆ insert i S := fun h => hsj ((Finset.mem_insert.mp (h hj)).resolve_left
      (fun h => hij h.symm))
    have h₂ : ¬ T ⊆ insert j S := fun h => hsi ((Finset.mem_insert.mp (h hi)).resolve_left hij)
    simp [unanimity, h₁,h₂]

private theorem unanimity_shapley_symmetry {n : ℕ} {T : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ T) (hj : j ∈ T) :
    shapleyAverage (unanimity T) i = shapleyAverage (unanimity T) j := by
  classical
  let sigma := Equiv.swap i j
  have hinv (k : Fin n) : sigma (sigma k) = k := Equiv.swap_apply_self ..
  have hs : sigma i = j := Equiv.swap_apply_left ..
  have ht : sigma j = i := Equiv.swap_apply_right ..
  have hmem (k : Fin n) : sigma k ∈ T ↔ k ∈ T := by
    by_cases he : k=i
    · subst k
      simp [hs, hi, hj]
    · by_cases he' : k=j
      · subst k
        simp [ht, hi, hj]
      · rw [show sigma k = k from Equiv.swap_apply_of_ne_of_ne he he']
  let e : Equiv.Perm (Equiv.Perm (Fin n)) :=
    { toFun := fun p => sigma.trans p
      invFun := fun p => sigma.trans p
      left_inv := fun p => Equiv.ext (fun k => congrArg p (hinv k))
      right_inv := fun p => Equiv.ext (fun k => congrArg p (hinv k)) }
  have hpre (p : Equiv.Perm (Fin n)) (k : Fin n) :
      k ∈ orderPrefix (e p) ((e p) j).val ↔ sigma k ∈ orderPrefix p (p i).val := by
    simp [orderPrefix,e,ht]
  have hins (p : Equiv.Perm (Fin n)) (k : Fin n) :
      k ∈ insert j (orderPrefix (e p) ((e p) j).val) ↔ sigma k ∈ insert i (orderPrefix p (p i).val) := by
    simp only [Finset.mem_insert,hpre]
    exact or_congr (show k=j ↔ sigma k=i from ⟨fun he => he.symm ▸ ht,
      fun h => sigma.injective (h.trans ht.symm)⟩) Iff.rfl
  have hsub (A B : Finset (Fin n)) (h : ∀ k, k ∈ A ↔ sigma k ∈ B) : T ⊆ A ↔ T ⊆ B := by
    constructor
    · intro hT k hk
      have he := (h (sigma k)).mp (hT ((hmem k).mpr hk))
      rw [hinv] at he
      exact he
    · intro hT k hk
      exact (h k).mpr (hT ((hmem k).mpr hk))
  have hm (p : Equiv.Perm (Fin n)) :
      marginal (unanimity T) j (e p) = marginal (unanimity T) i p := by
    simp only [marginal, unanimity, hsub _ _ (hpre p), hsub _ _ (hins p)]
  unfold shapleyAverage
  rw [← Equiv.sum_comp e (fun p => marginal (unanimity T) j p)]
  simp only [hm]

theorem target_theorem : target_conjecture := by
  classical
  intro n _ shapley
  change (∀ v : Finset (Fin n) → ℝ, v ∅ = 0 → ∑ i, shapleyAverage v i = v Finset.univ) ∧
    (∀ v i, (∀ S, v (insert i S) = v S) → shapleyAverage v i = 0) ∧ _
  refine ⟨shapley_efficient, shapley_null, ?_⟩
  intro psi hlin heff hsym hnull v hv i
  change psi v i = shapleyAverage v i
  let F (v : Finset (Fin n) → ℝ) := psi v i - shapleyAverage v i
  have hFlin (a b : ℝ) (f g : Finset (Fin n) → ℝ) :
      F (fun S => a*f S+b*g S) = a*F f+b*F g := by
    simp only [F, hlin, shapley_linear]
    ring
  have hFU (T : Finset (Fin n)) (hT : T.Nonempty) : F (unanimity T) = 0 := by
    have hzero : unanimity T ∅ = 0 := by simp [unanimity, hT.ne_empty]
    have hone : unanimity T Finset.univ = 1 := by simp [unanimity]
    let D (j : Fin n) := psi (unanimity T) j - shapleyAverage (unanimity T) j
    have hD (j : Fin n) (hj : j ∉ T) : D j = 0 := by
      simp [D, hnull _ _ (unanimity_null hj), shapley_null _ _ (unanimity_null hj)]
    by_cases hi : i ∈ T
    · have hEq (j : Fin n) (hj : j ∈ T) : D j = F (unanimity T) := by
        simp only [D,F, hsym _ _ _ (unanimity_symmetry hj hi), unanimity_shapley_symmetry hj hi]
      have hs : (∑ j, D j) = 0 := by
        simp only [D, Finset.sum_sub_distrib, heff _ hzero, shapley_efficient _ hzero,
          sub_self]
      have hf : (∑ j ∈ T, D j) = ∑ j, D j :=
        Finset.sum_subset (Finset.subset_univ _) (fun j _ hj => hD j hj)
      rw [← hf] at hs
      have hp : (∑ j ∈ T, D j) = (T.card : ℝ) * F (unanimity T) :=
        (Finset.sum_congr rfl hEq).trans (by simp [nsmul_eq_mul])
      rw [hp] at hs
      exact (mul_eq_zero.mp hs).resolve_left (by exact_mod_cast (Finset.card_ne_zero.mpr hT))
    · exact hD i hi
  exact sub_eq_zero.mp (linear_indicators F hFlin hFU v hv)

end SharpBounds

#print axioms SharpBounds.target_theorem

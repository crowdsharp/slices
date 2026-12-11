/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-lovasz-local-lemma-asymmetric`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-lovasz-local-lemma-asymmetric/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

namespace SharpBounds

/-- Grand Problem Specification — Asymmetric & Lopsided Lovász Local Lemma (`summit-lovasz-local-lemma-asymmetric`):
    On any finite probability space `(Fin N, P)` with events `A : Fin m → Finset (Fin N)`, dependency neighborhoods
    `dep : Fin m → Finset (Fin m)` (`i ∉ dep i`), and weights `x i ∈ [0, 1)`, lopsided independence outside `insert i (dep i)`
    and `P(A_i) ≤ x_i * ∏_{j ∈ dep i} (1 - x_j)` imply `P(⋂_i A_iᶜ) ≥ ∏_i (1 - x_i) > 0`.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-lovasz-local-lemma-asymmetric/`. -/
def target_conjecture : Prop :=
  ∀ (N m : ℕ) (P : Fin N → ℝ) (A : Fin m → Finset (Fin N)) (dep : Fin m → Finset (Fin m)) (x : Fin m → ℝ),
    (∀ ω : Fin N, 0 ≤ P ω) →
    (∑ ω : Fin N, P ω = 1) →
    (∀ i : Fin m, i ∉ dep i ∧ 0 ≤ x i ∧ x i < 1) →
    (∀ (i : Fin m) (S : Finset (Fin m)), i ∉ S → Disjoint S (dep i) →
      (∑ ω ∈ Finset.univ.filter (fun ω : Fin N => ω ∈ A i ∧ ∀ j ∈ S, ω ∉ A j), P ω) ≤
      (∑ ω ∈ A i, P ω) * (∑ ω ∈ Finset.univ.filter (fun ω : Fin N => ∀ j ∈ S, ω ∉ A j), P ω)) →
    (∀ i : Fin m, (∑ ω ∈ A i, P ω) ≤ x i * ∏ j ∈ dep i, (1 - x j)) →
    (∏ i : Fin m, (1 - x i)) ≤ ∑ ω ∈ Finset.univ.filter (fun ω : Fin N => ∀ i : Fin m, ω ∉ A i), P ω

theorem target_theorem : target_conjecture := by
  classical
  intro N m P A dep x hP hP₁ hx hind hsmall
  let avoids (S : Finset (Fin m)) (ω : Fin N) := ∀ j ∈ S, ω ∉ A j
  let avoid (S : Finset (Fin m)) : ℝ := ∑ ω ∈ Finset.univ.filter (avoids S), P ω
  let hit (i : Fin m) (S : Finset (Fin m)) : ℝ :=
    ∑ ω ∈ Finset.univ.filter (fun ω => ω ∈ A i ∧ avoids S ω), P ω
  let fac (i : Fin m) := 1 - x i
  have fac0 (i : Fin m) : 0 ≤ fac i := sub_nonneg.mpr (hx i).2.2.le
  have fac1 (i : Fin m) : fac i ≤ 1 := sub_le_self _ (hx i).2.1
  have avoid_nonneg (S : Finset (Fin m)) : 0 ≤ avoid S :=
    Finset.sum_nonneg (fun ω _ => hP ω)
  have avoid_empty : avoid ∅ = 1 := by simpa [avoid, avoids] using hP₁
  have avoid_insert (i : Fin m) (S : Finset (Fin m)) :
      avoid (insert i S) + hit i S = avoid S := by
    dsimp only [avoid, hit]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (avoids S)) (fun ω => ω ∉ A i)]
    simp only [Finset.filter_filter, avoids, Finset.forall_mem_insert, not_not, and_comm]
  have hit_anti (i : Fin m) {S T : Finset (Fin m)} (hST : S ⊆ T) : hit i T ≤ hit i S := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro ω hω
      obtain ⟨_, hi, hT⟩ := Finset.mem_filter.mp hω
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi, fun j hj => hT j (hST hj)⟩
    · exact fun ω _ _ => hP ω
  have chain (limit : ℕ) (hc : ∀ S : Finset (Fin m), S.card < limit →
      ∀ i ∉ S, hit i S ≤ x i * avoid S) (U V : Finset (Fin m)) (hUV : Disjoint U V)
      (hlim : U.card + V.card ≤ limit) : (∏ j ∈ V, fac j) * avoid U ≤ avoid (U ∪ V) := by
    induction V using Finset.induction_on with
    | empty => simp
    | insert j V hj ih =>
      have hd := Finset.disjoint_insert_right.mp hUV
      have hj' : j ∉ U ∪ V := by simp [hd.1, hj]
      rw [Finset.card_insert_of_notMem hj] at hlim
      have hcard : (U ∪ V).card < limit := lt_of_le_of_lt (Finset.card_union_le U V) (by omega)
      have hs := hc (U ∪ V) hcard j hj'
      have hins := avoid_insert j (U ∪ V)
      have hm : fac j * avoid (U ∪ V) ≤ avoid (insert j (U ∪ V)) := by
        dsimp only [fac]
        rw [sub_mul, one_mul]
        linarith
      rw [Finset.prod_insert hj, mul_assoc, Finset.union_insert]
      exact (mul_le_mul_of_nonneg_left (ih hd.2 (by omega)) (fac0 j)).trans hm
  have cond (k : ℕ) : ∀ S : Finset (Fin m), S.card = k →
      ∀ i ∉ S, hit i S ≤ x i * avoid S := by
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro S hk i hi
      let T := S \ dep i
      let U := S ∩ dep i
      have hT : T ⊆ S := Finset.sdiff_subset
      have hiT : i ∉ T := fun h => hi (hT h)
      have hTdep : Disjoint T (dep i) := Finset.disjoint_left.mpr (fun j hj hd =>
        (Finset.mem_sdiff.mp hj).2 hd)
      have hU : U ⊆ dep i := Finset.inter_subset_right
      have hTU : Disjoint T U := hTdep.mono_right hU
      have hsplit : T ∪ U = S := by
        ext j
        simp only [T, U, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        tauto
      have hsize : T.card + U.card ≤ k := by
        rw [← Finset.card_union_of_disjoint hTU, hsplit, hk]
      have hchain := chain k (fun V hV j hj => ih V.card hV V rfl j hj) T U hTU hsize
      rw [hsplit] at hchain
      have hprod : (∏ j ∈ dep i, fac j) ≤ ∏ j ∈ U, fac j := by
        rw [← Finset.prod_sdiff hU]
        exact mul_le_of_le_one_left (Finset.prod_nonneg fun j _ => fac0 j)
          (Finset.prod_le_one₀ (fun j _ => fac0 j) (fun j _ => fac1 j))
      have hInd : hit i T ≤ (∑ ω ∈ A i, P ω) * avoid T := hind i T hiT hTdep
      calc
        hit i S ≤ hit i T := hit_anti i hT
        _ ≤ (∑ ω ∈ A i, P ω) * avoid T := hInd
        _ ≤ (x i * ∏ j ∈ dep i, fac j) * avoid T :=
          mul_le_mul_of_nonneg_right (hsmall i) (avoid_nonneg T)
        _ ≤ (x i * ∏ j ∈ U, fac j) * avoid T :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hprod (hx i).2.1) (avoid_nonneg T)
        _ ≤ x i * avoid S := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left hchain (hx i).2.1
  have h := chain m (fun S _ i hi => cond S.card S rfl i hi) ∅ Finset.univ (by simp) (by simp)
  simpa only [avoid_empty, mul_one, Finset.empty_union, avoid, avoids, Finset.mem_univ, true_implies] using h

end SharpBounds

#print axioms SharpBounds.target_theorem

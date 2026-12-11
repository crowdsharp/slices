/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-submodular-greedy-nemhauser`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-submodular-greedy-nemhauser/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Grand Problem Specification — Nemhauser–Wolsey–Fisher (1 − 1/e) Monotone Submodular Greedy Theorem (`summit-submodular-greedy-nemhauser`):
    Decomposed into marginal-gain deficit + geometric contraction: k greedy steps achieve ≥ (1 − (1 − 1/k)^k) ≥ (1 − 1/e) of optimal.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-submodular-greedy-nemhauser/`. -/
def target_conjecture : Prop :=
  ∀ (n k : ℕ) (f : Finset (Fin n) → ℝ) (S : ℕ → Finset (Fin n)),
    1 ≤ k →
    f ∅ = 0 →
    (∀ A B : Finset (Fin n), A ⊆ B → f A ≤ f B) →
    (∀ (A B : Finset (Fin n)) (e : Fin n), e ∉ B → A ⊆ B → f (insert e B) - f B ≤ f (insert e A) - f A) →
    S 0 = ∅ →
    (∀ t : ℕ, t < k → ∃ e : Fin n, S (t + 1) = insert e (S t) ∧ ∀ x : Fin n, f (insert x (S t)) ≤ f (S (t + 1))) →
    ∀ T : Finset (Fin n), T.card ≤ k →
      (1 - Real.exp (-1)) * f T ≤ f (S k)

/- Reuses the CrowdSharp marginal deficit, greedy step, and contraction proofs by ChubbyChaCha. -/
private def lemma_submod_marginal_deficit_spec : Prop :=
  ∀ (n : ℕ) (f : Finset (Fin n) → ℝ),
    (∀ A B : Finset (Fin n), A ⊆ B → f A ≤ f B) →
    (∀ (A B : Finset (Fin n)) (e : Fin n), e ∉ B → A ⊆ B → f (insert e B) - f B ≤ f (insert e A) - f A) →
    ∀ S T : Finset (Fin n), f T - f S ≤ ∑ e ∈ T \ S, (f (insert e S) - f S)

private theorem marginal : lemma_submod_marginal_deficit_spec := by
  intro n f mono sub S T
  classical
  have grow (U : Finset (Fin n)) : f (S ∪ U) - f S ≤ ∑ e ∈ U \ S,(f (insert e S)-f S) := by
    induction U using Finset.induction_on with
    | empty => simp
    | @insert e U he ih =>
      by_cases hs : e ∈ S
      · simpa [Finset.union_insert,Finset.insert_eq_of_mem (Finset.mem_union_left U hs),Finset.insert_sdiff_of_mem U hs] using ih
      · have hm := sub S (S ∪ U) e (by simp [hs,he]) Finset.subset_union_left
        rw [Finset.union_insert,Finset.insert_sdiff_of_notMem _ hs,Finset.sum_insert (by simp [he])]
        linarith
  exact (sub_le_sub_right (mono T (S∪T) Finset.subset_union_right) _).trans (grow T)

private def lemma_submod_exp_contraction_spec : Prop :=
  ∀ (k : ℕ) (Δ : ℕ → ℝ),
    1 ≤ k → 0 ≤ Δ 0 →
    (∀ t : ℕ, t < k → Δ (t + 1) ≤ (1 - (1 : ℝ) / (k : ℝ)) * Δ t) →
    Δ k ≤ Real.exp (-1) * Δ 0

private theorem contraction : lemma_submod_exp_contraction_spec := by
  intro k Δ hk h0 step
  have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk
  have hkp : 0 < (k:ℝ) := by linarith
  let r := 1-(1:ℝ)/k
  have hr : 0 ≤ r := sub_nonneg.mpr ((div_le_one hkp).mpr hkr)
  have aux : ∀ j, j ≤ k → Δ j ≤ r^j * Δ 0 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      exact (step j (by omega)).trans (by simpa only [pow_succ',mul_assoc] using mul_le_mul_of_nonneg_left (ih (by omega)) hr)
  apply (aux k le_rfl).trans
  apply mul_le_mul_of_nonneg_right _ h0
  have bound : r ≤ Real.exp (-(1/(k:ℝ))) := by dsimp [r]; linarith [Real.add_one_le_exp (-(1/(k:ℝ)))]
  calc
    _ ≤ Real.exp (-(1/(k:ℝ)))^k := pow_le_pow_left₀ hr bound _
    _ = _ := by rw [←Real.exp_nat_mul]; congr 1; field_simp

private theorem greedyStep {n k : ℕ} {f : Finset (Fin n) → ℝ} {S T : Finset (Fin n)} (e : Fin n)
    (mono : ∀ A B : Finset (Fin n), A ⊆ B → f A ≤ f B)
    (sub : ∀ (A B : Finset (Fin n)) (e : Fin n),e ∉ B → A ⊆ B → f (insert e B)-f B ≤ f (insert e A)-f A)
    (best : ∀ x,f (insert x S) ≤ f (insert e S)) (ht : T.card ≤ k) :
    f T - f S ≤ k*(f (insert e S)-f S) := by
  classical
  have hp : 0 ≤ f (insert e S)-f S := sub_nonneg.mpr (mono _ _ (Finset.subset_insert _ _))
  have hcard : (T \ S).card ≤ k := (Finset.card_le_card Finset.sdiff_subset).trans ht
  calc
    _ ≤ _ := marginal n f mono sub S T
    _ ≤ ∑ _x ∈ T \ S,(f (insert e S)-f S) := Finset.sum_le_sum (fun x _ => sub_le_sub_right (best x) _)
    _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard) hp

theorem target_theorem : target_conjecture := by
  intro n k f S hk hz hmono hsub hS hgreedy T hT
  let Δ (t : ℕ) := f T - f (S t)
  have hbase : Δ 0 = f T := by simp [Δ,hS,hz]
  have hpos : 0 ≤ Δ 0 := by rw [hbase, ← hz]; exact hmono ∅ T (Finset.empty_subset _)
  have hkr : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hstep (t : ℕ) (ht : t < k) : Δ (t+1) ≤ (1 - (1:ℝ)/k) * Δ t := by
    obtain ⟨e, hs, hbest⟩ := hgreedy t ht
    have h := greedyStep (S := S t) e hmono hsub (by simpa only [hs] using hbest) hT
    rw [← hs] at h
    have hdiv : (f T - f (S t)) / (k : ℝ) ≤ f (S (t+1)) - f (S t) :=
      (div_le_iff₀ hkr).mpr (by simpa only [mul_comm] using h)
    dsimp [Δ]
    linarith only [hdiv, show (1 - (1 : ℝ) / k) * (f T - f (S t)) =
      (f T - f (S t)) - (f T - f (S t)) / k by ring]
  have hc := contraction k Δ hk hpos hstep
  rw [hbase] at hc
  dsimp [Δ] at hc
  linarith

#print axioms target_theorem

end SharpBounds

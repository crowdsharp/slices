/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Required Export:  CrowdSharp.Lemmas.target_lemma (replace template `sorry` with complete proof)
   Submit Proof:     POST /api/lemmas/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/lemmas/spec_lemma_kelly_numeraire_sufficiency_gibbs/ -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open scoped Classical

namespace CrowdSharp.Lemmas

/-- Kelly Numéraire Sufficiency Lemma (∀ j, E[R_j / ⟨w*, R⟩] ≤ 1 ⇒ ∀ w ∈ Δ_d, E[ln⟨w, R⟩] ≤ E[ln⟨w*, R⟩]) (`lemma-kelly-numeraire-sufficiency-gibbs`): Taking convex combination ∑_j w_j of the per-asset numéraire bounds gives E[⟨w, R⟩ / ⟨w*, R⟩] ≤ 1; applying Real.log_le_sub_one_of_pos to each ratio ⟨w, R_s⟩ / ⟨w*, R_s⟩ > 0 immediately proves log-optimality of w*! -/
def lemma_kelly_numeraire_sufficiency_gibbs_spec : Prop :=
  ∀ (S d : ℕ) (p : Fin S → ℝ) (R : Fin S → Fin d → ℝ) (w_star w : Fin d → ℝ),
    1 ≤ S → 1 ≤ d →
    (∀ s : Fin S, 0 ≤ p s) → (∑ s : Fin S, p s = 1) →
    (∀ s : Fin S, ∀ j : Fin d, 0 < R s j) →
    (∀ j : Fin d, 0 ≤ w_star j ∧ 0 ≤ w j) →
    (∑ j : Fin d, w_star j = 1) → (∑ j : Fin d, w j = 1) →
    (∀ j : Fin d, (∑ s : Fin S, p s * ((R s j) / (∑ k : Fin d, w_star k * R s k))) ≤ 1) →
    (∑ s : Fin S, p s * Real.log (∑ j : Fin d, w j * R s j)) ≤
      (∑ s : Fin S, p s * Real.log (∑ j : Fin d, w_star j * R s j))

private theorem ratio (S d : ℕ) (p : Fin S → ℝ) (R : Fin S → Fin d → ℝ)
    (v : Fin S → ℝ) (w : Fin d → ℝ) (hw : ∀ j, 0≤w j) (hw₀ : ∑ j : Fin d, w j=1)
    (hr : ∀ j, (∑ s : Fin S, p s*(R s j/v s))≤1) :
    (∑ s : Fin S, p s*((∑ j : Fin d, w j*R s j)/v s))≤1 := by
  calc
    _ = ∑ s : Fin S, ∑ j : Fin d, w j*(p s*(R s j/v s)) := by
      apply Finset.sum_congr rfl
      intro s _
      rw [div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
      exact Finset.sum_congr rfl (fun j _ => by ring)
    _ = ∑ j : Fin d, w j*(∑ s : Fin S, p s*(R s j/v s)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ ∑ j : Fin d, w j*1 :=
      Finset.sum_le_sum (fun j _ => mul_le_mul_of_nonneg_left (hr j) (hw j))
    _ = _ := by simpa using hw₀

private theorem wealth_pos (d : ℕ) (w a : Fin d → ℝ) (hw : ∀ j,0≤w j) (ha : ∀ j,0<a j)
    (hs : ∑ j : Fin d, w j=1) : 0 < ∑ j : Fin d, w j*a j := by
  have hx : ∃ j, 0<w j := by
    by_contra! h
    have hz : ∀ j, w j=0 := fun j => le_antisymm (h j) (hw j)
    simp [hz] at hs
  obtain ⟨j,hj⟩ := hx
  exact Finset.sum_pos' (fun i _ => mul_nonneg (hw i) (ha i).le)
    ⟨j,Finset.mem_univ _,mul_pos hj (ha j)⟩

theorem target_lemma : lemma_kelly_numeraire_sufficiency_gibbs_spec := by
  intro S d p R w_star w hS hd hp h_sum hR hw hstar hw₀ hr
  let u (s : Fin S) := ∑ j : Fin d, w j*R s j
  let v (s : Fin S) := ∑ j : Fin d, w_star j*R s j
  change (∑ s : Fin S, p s*Real.log (u s)) ≤ ∑ s : Fin S, p s*Real.log (v s)
  have hU (s) : 0<u s := wealth_pos d w (R s) (fun j => (hw j).2) (hR s) hw₀
  have hV (s) : 0<v s := wealth_pos d w_star (R s) (fun j => (hw j).1) (hR s) hstar
  have hrat : (∑ s : Fin S, p s*(u s/v s)) ≤ 1 :=
    ratio S d p R v w (fun j => (hw j).2) hw₀ hr
  apply sub_nonpos.mp
  calc
    _ = ∑ s : Fin S, (p s*Real.log (u s)-p s*Real.log (v s)) := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ s : Fin S, p s*(u s/v s-1) := by
      apply Finset.sum_le_sum
      intro s _
      rw [← mul_sub,← Real.log_div (hU s).ne' (hV s).ne']
      exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (hU s) (hV s))) (hp s)
    _ = (∑ s : Fin S, p s*(u s/v s))-1 := by
      simp_rw [mul_sub,Finset.sum_sub_distrib,mul_one,h_sum]
    _ ≤ 0 := sub_nonpos.mpr hrat

#print axioms target_lemma

end CrowdSharp.Lemmas

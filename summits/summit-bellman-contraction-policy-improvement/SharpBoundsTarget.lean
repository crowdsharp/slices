/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-bellman-contraction-policy-improvement`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-bellman-contraction-policy-improvement/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Finset.Max

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Bellman Discounted Dynamic-Programming ℓ_∞ Contraction & 2γ/(1−γ) Greedy Policy Error Theorem (`summit-bellman-contraction-policy-improvement`):
    Every γ-discounted Markov Decision Process Bellman optimality backup T is a γ-contraction in ‖·‖_∞, and acting greedily with respect to an ε-accurate value estimate V̂ (‖V̂ − V*‖_∞ ≤ ε) loses at most 2γε / (1 − γ) in infinite-horizon value.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-bellman-contraction-policy-improvement/`. -/
def target_conjecture : Prop :=
  ∀ (S A : ℕ) (γ ε : ℝ) (R : Fin S → Fin A → ℝ) (P : Fin S → Fin A → Fin S → ℝ)
    (V_star V_hat V_pi : Fin S → ℝ) (pi : Fin S → Fin A),
    1 ≤ S → 1 ≤ A → 0 ≤ γ → γ < 1 → 0 ≤ ε →
    (∀ s : Fin S, ∀ a : Fin A, (∀ s' : Fin S, 0 ≤ P s a s') ∧ (∑ s' : Fin S, P s a s' = 1)) →
    (∀ s : Fin S, ∀ a : Fin A, R s a + γ * (∑ s' : Fin S, P s a s' * V_star s') ≤ V_star s) →
    (∀ s : Fin S, ∃ a_opt : Fin A, V_star s = R s a_opt + γ * (∑ s' : Fin S, P s a_opt s' * V_star s')) →
    (∀ s : Fin S, |V_hat s - V_star s| ≤ ε) →
    (∀ s : Fin S, ∀ a : Fin A,
      R s a + γ * (∑ s' : Fin S, P s a s' * V_hat s') ≤
      R s (pi s) + γ * (∑ s' : Fin S, P s (pi s) s' * V_hat s')) →
    (∀ s : Fin S, V_pi s = R s (pi s) + γ * (∑ s' : Fin S, P s (pi s) s' * V_pi s')) →
    ∀ s : Fin S, V_star s - V_pi s ≤ (2 * γ * ε) / (1 - γ)

theorem target_theorem : target_conjecture := by
  intro S A γ ε R P Vstar Vhat Vpi pi hS hA hγ hγ₁ hε hP hsup hopt hhat hgreedy hpi
  let B := fun (s : Fin S) (a : Fin A) (V : Fin S → ℝ) => ∑ i, P s a i * V i
  have hbound (s : Fin S) (a : Fin A) (v w : Fin S → ℝ) (D : ℝ)
      (hD : ∀ i, v i-w i ≤ D) : B s a v-B s a w ≤ D := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin S)))
      (fun i _ => mul_le_mul_of_nonneg_left (hD i) ((hP s a).1 i))
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hP s a).2, one_mul] at h
    exact h
  have hleft (s : Fin S) (a : Fin A) : B s a Vstar - B s a Vhat ≤ ε :=
    hbound s a Vstar Vhat ε (fun i => by linarith [(abs_le.mp (hhat i)).1])
  have hright (s : Fin S) (a : Fin A) : B s a Vhat - B s a Vstar ≤ ε :=
    hbound s a Vhat Vstar ε (fun i => (abs_le.mp (hhat i)).2)
  let d := fun s : Fin S => Vstar s - Vpi s
  obtain ⟨s0,_,hs0⟩ := Finset.exists_max_image Finset.univ d
    ⟨⟨0,hS⟩, Finset.mem_univ _⟩
  have hD (s : Fin S) : d s ≤ d s0 := hs0 s (Finset.mem_univ _)
  obtain ⟨a,ha⟩ := hopt s0
  change Vstar s0 = R s0 a + γ*B s0 a Vstar at ha
  have hgr := hgreedy s0 a
  change R s0 a + γ * B s0 a Vhat ≤ R s0 (pi s0) + γ * B s0 (pi s0) Vhat at hgr
  have hPi := hpi s0
  change Vpi s0 = R s0 (pi s0) + γ * B s0 (pi s0) Vpi at hPi
  have hp₁ := mul_le_mul_of_nonneg_left (hleft s0 a) hγ
  have hp₂ := mul_le_mul_of_nonneg_left (hright s0 (pi s0)) hγ
  have hp₃ := mul_le_mul_of_nonneg_left
    (hbound s0 (pi s0) Vstar Vpi (d s0) hD) hγ
  have hf : d s0 ≤ 2*γ*ε/(1-γ) := by
    apply (le_div_iff₀ (by linarith : 0 < 1-γ)).2
    dsimp [d] at hp₃ ⊢
    linarith only [ha, hgr, hPi, hp₁, hp₂, hp₃]
  exact fun s => (hD s).trans hf

#print axioms target_theorem

end SharpBounds

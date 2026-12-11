/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-fano-data-processing-converses`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-fano-data-processing-converses/ (exclude .lake/) -/

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Grand Problem Specification — Fano's Information-Theoretic Converse & Markov Channel KL Data-Processing (`summit-fano-data-processing-converses`):
    Decomposed into the log-sum KL data-processing inequality + binary entropy error split: H(X | X̂) ≤ h₂(P_e) + P_e ln(M − 1).
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-fano-data-processing-converses/`. -/
def target_conjecture : Prop :=
  (∀ (n m : ℕ) (P Q : Fin n → ℝ) (W : Fin n → Fin m → ℝ),
    (∀ i : Fin n, 0 < P i ∧ 0 < Q i) →
    (∑ i : Fin n, P i = 1) → (∑ i : Fin n, Q i = 1) →
    (∀ (i : Fin n) (j : Fin m), 0 < W i j) →
    (∀ i : Fin n, ∑ j : Fin m, W i j = 1) →
    (∑ j : Fin m, (∑ i : Fin n, P i * W i j) * Real.log ((∑ i : Fin n, P i * W i j) / (∑ i : Fin n, Q i * W i j))) ≤
      (∑ i : Fin n, P i * Real.log (P i / Q i))) ∧
  (∀ (M : ℕ) (P : Fin M → ℝ) (i₀ : Fin M),
    2 ≤ M →
    (∀ i : Fin M, 0 < P i) → (∑ i : Fin M, P i = 1) →
    let pe := 1 - P i₀
    (- ∑ i : Fin M, P i * Real.log (P i)) ≤
      (-(1 - pe) * Real.log (1 - pe) - pe * Real.log pe) + pe * Real.log ((M : ℝ) - 1))

private theorem positive_log_sum {α : Type} (T : Finset α) (hT : T.Nonempty)
    (p q : α → ℝ) (hp : ∀ i ∈ T, 0 < p i) (hq : ∀ i ∈ T, 0 < q i) :
    (∑ i ∈ T, p i) * Real.log ((∑ i ∈ T, p i)/(∑ i ∈ T, q i)) ≤
      ∑ i ∈ T, p i*Real.log (p i/q i) := by
  let A := ∑ i ∈ T, p i
  let B := ∑ i ∈ T, q i
  have hA : 0 < A := Finset.sum_pos hp hT
  have hB : 0 < B := Finset.sum_pos hq hT
  have hpoint (i : α) (hi : i ∈ T) :
      p i*(Real.log (A/B)-Real.log (p i/q i)) ≤ (A/B)*q i-p i := by
    have hpi := (hp i hi).ne'
    have hqi := (hq i hi).ne'
    have he : Real.log (A/B)-Real.log (p i/q i) = Real.log (A*q i/(B*p i)) := by
      rw [Real.log_div hA.ne' hB.ne', Real.log_div hpi hqi,
        Real.log_div (mul_ne_zero hA.ne' hqi) (mul_ne_zero hB.ne' hpi),
        Real.log_mul hA.ne' hqi, Real.log_mul hB.ne' hpi]
      ring
    rw [he]
    calc
      _ ≤ p i*(A*q i/(B*p i)-1) := mul_le_mul_of_nonneg_left
        (Real.log_le_sub_one_of_pos (div_pos (mul_pos hA (hq i hi)) (mul_pos hB (hp i hi))))
        (hp i hi).le
      _ = _ := by field_simp
  have htotal := Finset.sum_le_sum hpoint
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum] at htotal
  change A*Real.log (A/B) - (∑ i ∈ T, p i*Real.log (p i/q i)) ≤ (A/B)*B-A at htotal
  rw [div_mul_cancel₀ A hB.ne',sub_self] at htotal
  exact sub_nonpos.mp htotal

theorem target_theorem : target_conjecture := by
  constructor
  · intro n m P Q W hp hsP hsQ hW hrow
    have hN : (Finset.univ : Finset (Fin n)).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty.mp h, Finset.sum_empty] at hsP
      exact zero_ne_one hsP
    have hcol (j : Fin m) :
        (∑ i, P i*W i j) * Real.log ((∑ i, P i*W i j)/(∑ i, Q i*W i j)) ≤
        ∑ i, (P i*W i j)*Real.log (P i/Q i) := by
      have he (i : Fin n) : P i*W i j/(Q i*W i j)=P i/Q i := by
        field_simp [(hW i j).ne', (hp i).2.ne']
      simpa only [he] using positive_log_sum Finset.univ hN
        (fun i => P i*W i j) (fun i => Q i*W i j)
        (fun i _ => mul_pos (hp i).1 (hW i j)) (fun i _ => mul_pos (hp i).2 (hW i j))
    calc
      _ ≤ ∑ j : Fin m, ∑ i : Fin n, (P i*W i j)*Real.log (P i/Q i) :=
        Finset.sum_le_sum fun j _ => hcol j
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        have he (j : Fin m) : (P i*W i j)*Real.log (P i/Q i) =
            W i j*(P i*Real.log (P i/Q i)) := by ring
        simp only [he, ← Finset.sum_mul,hrow,one_mul]
  · intro M P i₀ hM hp hs
    classical
    let T := (Finset.univ : Finset (Fin M)).erase i₀
    have hc : T.card = M-1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, Fintype.card_fin]
    have hT : T.Nonempty := Finset.card_pos.mp (by rw [hc]; omega)
    let pe := 1-P i₀
    have hpe : (∑ i ∈ T, P i) = pe := by
      have he := Finset.sum_erase_add Finset.univ P (Finset.mem_univ i₀)
      change (∑ i ∈ T, P i)+P i₀=∑ i, P i at he
      rw [hs] at he
      dsimp [pe]
      linarith
    have hpe' : 0 < pe := by
      rw [← hpe]
      exact Finset.sum_pos (fun i _ => hp i) hT
    have hsub : 1 - pe = P i₀ := by dsimp [pe]; ring
    have hcR : (T.card : ℝ) = (M : ℝ)-1 := by rw [hc, Nat.cast_sub (by omega), Nat.cast_one]
    have hM' : 0 < (M:ℝ)-1 := by rw [← hcR]; exact_mod_cast hT.card_pos
    have hh := positive_log_sum T hT P (fun _ => 1)
      (fun i _ => hp i) (fun _ _ => one_pos)
    simp only [Finset.sum_const,nsmul_eq_mul,mul_one,div_one,hcR,hpe] at hh
    rw [Real.log_div hpe'.ne' hM'.ne',mul_sub] at hh
    have he := Finset.sum_erase_add Finset.univ (fun i => P i*Real.log (P i)) (Finset.mem_univ i₀)
    change (∑ i ∈ T, P i*Real.log (P i))+P i₀*Real.log (P i₀) =
      ∑ i, P i * Real.log (P i) at he
    change -(∑ i, P i * Real.log (P i)) ≤
      (-(1-pe)*Real.log (1-pe)-pe*Real.log pe)+pe*Real.log ((M:ℝ)-1)
    rw [← he,hsub]
    linarith only [hh]

#print axioms target_theorem

end SharpBounds

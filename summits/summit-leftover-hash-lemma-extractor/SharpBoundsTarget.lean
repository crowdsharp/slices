/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-leftover-hash-lemma-extractor`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-leftover-hash-lemma-extractor/ (exclude .lake/) -/

import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace SharpBounds

/-- Grand Problem Specification — Impagliazzo–Levin–Luby Leftover Hash Lemma (2-Universal Randomness Extraction) (`summit-leftover-hash-lemma-extractor`):
    Decomposed into 2-universal collision L₂ variance + Cauchy–Schwarz L₂-to-TV bridge: (E_s ‖H_s(X) − U_M‖_TV)² ≤ (M/4) ∑ P(x)².
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-leftover-hash-lemma-extractor/`. -/
def target_conjecture : Prop :=
  ∀ (S U M : ℕ) (H : Fin S → Fin U → Fin M) (P : Fin U → ℝ),
    1 ≤ S → 1 ≤ M →
    (∀ x : Fin U, 0 ≤ P x) → (∑ x : Fin U, P x = 1) →
    (∀ x₁ x₂ : Fin U, x₁ ≠ x₂ → M * ((Finset.univ.filter (fun s : Fin S => H s x₁ = H s x₂)).card) ≤ S) →
    ((((1 : ℝ) / (S : ℝ)) * ∑ s : Fin S,
      ((1 / 2 : ℝ) * ∑ y : Fin M,
        |(∑ x ∈ Finset.univ.filter (fun x : Fin U => H s x = y), P x) - (1 : ℝ) / (M : ℝ)|)) ^ 2) ≤
      ((1 / 4 : ℝ) * (M : ℝ)) * (∑ x : Fin U, (P x) ^ 2)

theorem target_theorem : target_conjecture := by
  intro S U M H P hS hM hp hpSum hUniv
  classical
  let s : ℝ := S
  let m : ℝ := M
  have hs : 0 < s := by
    change 0 < (S:ℝ)
    exact_mod_cast hS
  have hm : 0 < m := by
    change 0 < (M:ℝ)
    exact_mod_cast hM
  let q := fun (a : Fin S) (y : Fin M) =>
    ∑ x ∈ Finset.univ.filter (fun x => H a x=y), P x
  let E := ∑ x, (P x)^2
  have hmaps (a : Fin S) (i : Fin U) (_ : i ∈ (Finset.univ : Finset (Fin U))) :
      H a i ∈ (Finset.univ : Finset (Fin M)) := Finset.mem_univ _
  have hq (a : Fin S) : (∑ y, q a y)=1 := by
    exact (Finset.sum_fiberwise_of_maps_to (hmaps a) P).trans hpSum
  have hcollision (a : Fin S) : (∑ y, (q a y)^2) =
      ∑ x : Fin U, ∑ z : Fin U, if H a x=H a z then P x*P z else 0 := by
    have hf (x : Fin U) : P x*q a (H a x) =
        ∑ z : Fin U, if H a x=H a z then P x*P z else 0 := by
      rw [← Finset.sum_filter]
      unfold q
      rw [Finset.mul_sum]
      congr 1
      ext z
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      exact eq_comm
    simp_rw [← hf]
    rw [← Finset.sum_fiberwise_of_maps_to (hmaps a)]
    apply Finset.sum_congr rfl
    intro y _
    rw [pow_two]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x hx
    rw [(Finset.mem_filter.mp hx).2]
  have hPair (x z : Fin U) :
      (∑ a : Fin S, if H a x=H a z then P x*P z else 0) ≤
        (s/m)*(P x*P z) + (if x=z then s*(P x)^2 else 0) := by
    by_cases he : x=z
    · subst z
      simp only [ite_true,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
      change s*(P x*P x) ≤ s/m*(P x*P x)+s*(P x)^2
      rw [pow_two]
      linarith only [mul_nonneg (div_nonneg hs.le hm.le) (mul_nonneg (hp x) (hp x))]
    · rw [ite_eq_right he,add_zero,← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (mul_nonneg (hp x) (hp z))
      apply (le_div_iff₀ hm).2
      have hc : m * ((Finset.univ.filter (fun a : Fin S => H a x=H a z)).card : ℝ) ≤ s := by
        change (M:ℝ) * _ ≤ (S:ℝ)
        exact_mod_cast hUniv x z he
      simpa only [mul_comm] using hc
  have hcollTotal : (∑ a, ∑ y, (q a y)^2) ≤ s*E + s/m := by
    simp_rw [hcollision]
    rw [Finset.sum_comm]
    have hswap (x : Fin U) :
        (∑ a : Fin S, ∑ z : Fin U, if H a x=H a z then P x*P z else 0) =
          ∑ z : Fin U, ∑ a : Fin S, if H a x=H a z then P x*P z else 0 :=
      Finset.sum_comm
    simp_rw [hswap]
    calc
      _ ≤ ∑ x : Fin U, ∑ z : Fin U, ((s/m)*(P x*P z)+(if x=z then s*(P x)^2 else 0)) :=
        Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun z _ => hPair x z
      _ = _ := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq,Finset.mem_univ,ite_true,
          ← Finset.mul_sum,hpSum,mul_one, E]
        ring
  let Δ := fun a y => q a y - 1/m
  have hvariance (a : Fin S) : (∑ y, (Δ a y)^2)=(∑ y, (q a y)^2)-1/m := by
    simp only [Δ,sub_sq,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      ← Finset.mul_sum,← Finset.sum_mul,hq,mul_one,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,Fintype.card_fin]
    change (∑ y, (q a y)^2)-2*(1/m)+m*(1/m)^2=_
    field_simp
    ring
  have hdev : (∑ a, ∑ y, (Δ a y)^2) ≤ s*E := by
    simp_rw [hvariance]
    rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin]
    change (∑ a, ∑ y, (q a y)^2) - s*(1/m) ≤ s*E
    rw [show s*(1/m)=s/m by ring]
    linarith only [hcollTotal]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin S × Fin M))
    (fun _ => (1:ℝ)) (fun p => |Δ p.1 p.2|)
  simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul, Finset.card_univ,Fintype.card_prod,
    Fintype.card_fin,Nat.cast_mul,mul_one,sq_abs,Fintype.sum_prod_type] at hcs
  have hbound : (∑ a, ∑ y, |Δ a y|)^2 ≤ (s*m)*(s*E) :=
    hcs.trans (mul_le_mul_of_nonneg_left hdev (mul_nonneg hs.le hm.le))
  change ((1/s)*(∑ a, (1/2:ℝ)*∑ y, |Δ a y|))^2 ≤ (1/4:ℝ)*m*E
  rw [← Finset.mul_sum]
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hs)
  calc
    _ = (1/4:ℝ)*(∑ a, ∑ y, |Δ a y|)^2 := by field_simp; ring
    _ ≤ (1/4:ℝ)*((s*m)*(s*E)) := mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = _ := by ring

#print axioms target_theorem

end SharpBounds

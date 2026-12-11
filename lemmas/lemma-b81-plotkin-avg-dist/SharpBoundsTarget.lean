import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b81_plotkin_avg_dist_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b81_plotkin_avg_dist_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b81-plotkin-avg-dist`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b81-plotkin-avg-dist/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Plotkin Average-Distance Bound for High-Distance Codes: Tight on Hadamard simplex codes. -/
noncomputable def lemma_b81_plotkin_avg_dist_spec : Prop :=
  ∀ (n d : ℕ) (C : Finset (Fin n → Bool)), 2 * d > n → (∀ u ∈ C, ∀ v ∈ C, u ≠ v → d ≤ (Finset.univ.filter (fun i => u i ≠ v i)).card) → C.card * (2 * d - n) ≤ 2 * d

private def Hamming {n : ℕ} (u v : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i => u i ≠ v i)).card

private def character (b : Bool) : ℤ := if b then -1 else 1

private theorem pair_moment {n : ℕ} (u v : Fin n → Bool) :
    (n : ℤ) - 2 * (Hamming u v : ℤ) = ∑ i : Fin n, character (u i) * character (v i) := by
  have h (i : Fin n) : character (u i) * character (v i) =
      1 - 2 * (if u i ≠ v i then 1 else 0) := by
    cases u i <;> cases v i <;> decide
  simp only [h, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Hamming]

private theorem square_moment {n : ℕ} (Code : Finset (Fin n → Bool)) :
    (∑ u ∈ Code, ∑ v ∈ Code, ((n : ℤ) - 2 * (Hamming u v : ℤ))) =
      ∑ i : Fin n, (∑ u ∈ Code, character (u i)) ^ 2 := by
  simp only [pair_moment]
  calc
    _ = ∑ u ∈ Code, ∑ i : Fin n, ∑ v ∈ Code, character (u i) * character (v i) := by
      exact Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i : Fin n, ∑ u ∈ Code, ∑ v ∈ Code, character (u i) * character (v i) :=
      Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

theorem target_lemma : lemma_b81_plotkin_avg_dist_spec := by
  classical
  intro n d C hn h
  let m := (2*d-n : ℕ)
  have hm : (m:ℤ) = 2*(d:ℤ) - n := by
    unfold m
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  have hnn : 0 ≤ (∑ u ∈ C, ∑ v ∈ C, ((n:ℤ)-2*(Hamming u v:ℤ))) := by
    rw [square_moment]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow (u : Fin n → Bool) (hu : u ∈ C) :
      (∑ v ∈ C, ((n:ℤ)-2*(Hamming u v:ℤ))) ≤ 2*(d:ℤ)-(C.card:ℤ)*(m:ℤ) := by
    calc
      _ ≤ ∑ v ∈ C, ((if v=u then 2*(d:ℤ) else 0)-(m:ℤ)) := by
        apply Finset.sum_le_sum
        intro v hv
        split
        · rename_i e
          subst v
          simp only [Hamming,ne_self_iff_false,Finset.filter_false,Finset.card_empty,Nat.cast_zero,mul_zero,sub_zero,hm]
          omega
        · rename_i he
          have hd := h u hu v hv (Ne.symm he)
          change d ≤ Hamming u v at hd
          omega
      _ = _ := by simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',hu,ite_true,
        Finset.sum_const,nsmul_eq_mul]
  have ht := hnn.trans (Finset.sum_le_sum hrow)
  rw [Finset.sum_const,nsmul_eq_mul] at ht
  by_cases hc : C.card=0
  · simp only [hc,zero_mul,Nat.zero_le]
  · have hp : (0:ℤ) < C.card := by omega
    have hb := nonneg_of_mul_nonneg_right ht hp
    have hi : (C.card:ℤ)*(m:ℤ) ≤ 2*(d:ℤ) := by linarith only [hb]
    exact_mod_cast hi

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card

set_option maxHeartbeats 400000

/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/summits/summit-plotkin-griesmer-coding-converses/ (exclude .lake/) -/


namespace SharpBounds

/-- Grand Problem Specification — Plotkin & q-ary Singleton Coding Converse Bounds (`summit-plotkin-griesmer-coding-converses`):
    (1) Every binary code `C ⊆ {false, true}^n` with minimum Hamming distance `d` in the Plotkin regime `n < 2d`
        satisfies `|C| * (2d - n) ≤ 2d`; AND
    (2) Every `q`-ary code `C ⊆ (Fin n → Fin q)` (`q ≥ 1`, `1 ≤ d ≤ n + 1`) with minimum Hamming distance `≥ d`
        satisfies `|C| ≤ q ^ (n + 1 - d)`.
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). -/
def target_conjecture : Prop :=
  (∀ (n d : ℕ) (C : Finset (Fin n → Bool)),
    n < 2 * d →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) →
    C.card * (2 * d - n) ≤ 2 * d) ∧
  (∀ (q n d : ℕ) (C : Finset (Fin n → Fin q)),
    1 ≤ q → 1 ≤ d → d ≤ n + 1 →
    (∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) →
    C.card ≤ q ^ (n + 1 - d))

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
    _ = ∑ u ∈ Code, ∑ i : Fin n, ∑ v ∈ Code, character (u i) * character (v i) :=
      Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    _ = ∑ i : Fin n, ∑ u ∈ Code, ∑ v ∈ Code, character (u i) * character (v i) :=
      Finset.sum_comm
    _ = _ := by simp only [← Finset.mul_sum, ← Finset.sum_mul, pow_two]

/-- Binary Plotkin bound, from the square of the signed column sums. -/
theorem plotkin_binary (n d : ℕ) (C : Finset (Fin n → Bool)) (hn : n < 2 * d)
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) :
    C.card * (2*d-n) ≤ 2*d := by
  classical
  let m := (2*d-n : ℕ)
  have hm : (m:ℤ) = 2*(d:ℤ) - n := by
    simp only [m, Nat.cast_sub (by omega : n ≤ 2 * d), Nat.cast_mul, Nat.cast_ofNat]
  have hnn : 0 ≤ (∑ u ∈ C, ∑ v ∈ C, ((n:ℤ)-2*(Hamming u v:ℤ))) := by
    rw [square_moment]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hrow (u : Fin n → Bool) (hu : u ∈ C) :
      (∑ v ∈ C, ((n:ℤ)-2*(Hamming u v:ℤ))) ≤ 2*(d:ℤ)-(C.card:ℤ)*(m:ℤ) := by
    calc
      _ ≤ ∑ v ∈ C, ((if v=u then 2*(d:ℤ) else 0)-(m:ℤ)) := by
        apply Finset.sum_le_sum
        intro v hv
        by_cases he : v = u
        · subst v
          simp [Hamming, hm]
        · have hd : d ≤ Hamming u v := h u hu v hv (Ne.symm he)
          simp only [ite_eq_right he]
          omega
      _ = _ := by simp only [Finset.sum_sub_distrib,Finset.sum_ite_eq',hu,ite_true,
        Finset.sum_const,nsmul_eq_mul]
  have ht := hnn.trans (Finset.sum_le_sum hrow)
  rw [Finset.sum_const,nsmul_eq_mul] at ht
  by_cases hc : C.card=0
  · simp only [hc,zero_mul,Nat.zero_le]
  · have hb := nonneg_of_mul_nonneg_right ht (by omega : (0:ℤ) < C.card)
    exact_mod_cast sub_nonneg.mp hb


/-- Puncturing d-1 coordinates is injective for every code of minimum distance d. -/
theorem singleton_qary (q n d : ℕ) (C : Finset (Fin n → Fin q)) (_hq : 1 ≤ q)
    (hd : 1 ≤ d) (hdn : d ≤ n+1)
    (h : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card) :
    C.card ≤ q^(n+1-d) := by
  classical
  let m := n+1-d
  have hm : m ≤ n := by omega
  let f (u : Fin n → Fin q) (i : Fin m) := u (Fin.castLE hm i)
  have hi : Set.InjOn f (C : Set (Fin n → Fin q)) := by
    intro u hu v hv he
    by_contra hn
    have hdist := h u hu v hv hn
    have hs : (Finset.univ.filter (fun i : Fin n => u i ≠ v i)) ⊆
        (Finset.univ.filter (fun i : Fin n => ¬ (i : ℕ) < m)) := by
      intro i hit
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ i,fun hi => ?_⟩
      exact (Finset.mem_filter.mp hit).2 (congrFun he ⟨i.val,hi⟩)
    have hc := Finset.card_le_card hs
    have hlt : (Finset.univ.filter (fun i : Fin n => (i : ℕ) < m)).card = m := by
      rw [Fin.card_filter_val_lt,Nat.min_eq_right hm]
    have hp := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n))) (p := fun i => (i : ℕ) < m)
    rw [hlt,Finset.card_univ,Fintype.card_fin] at hp
    dsimp only [m] at hp hc
    omega
  have hu := (C.image f).card_le_univ
  rwa [Finset.card_image_of_injOn hi,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hu

theorem target_theorem : target_conjecture :=
  ⟨plotkin_binary, singleton_qary⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem

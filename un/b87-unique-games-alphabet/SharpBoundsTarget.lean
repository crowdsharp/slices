import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

open Classical

namespace SharpBounds

/-- Supremum completeness-soundness gap `(1 - ε) - ε → 1` as `ε → 0`: `∀ ε > 0, (1 - 2*ε) < C` (`C = 1`). -/
noncomputable def target_pred (C : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η →
    ∃ (k : ℕ), 2 ≤ k ∧
      let edges : Finset (Fin k × Fin k) := Finset.univ.filter (fun e => (e.2.val + k - e.1.val) % k ≤ 1)
      C - η ≤ 1 - (2 : ℝ) / (k : ℝ) ∧ (edges.card : ℝ) = 2 * (k : ℝ)

end SharpBounds

namespace SharpBounds

private def nextVertex (k : ℕ) (hk : 2 ≤ k) (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val+1,h⟩ else ⟨0,by omega⟩

private theorem next_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : nextVertex k hk i ≠ i := by
  intro h
  have he := congrArg Fin.val h
  unfold nextVertex at he
  split_ifs at he <;> simp at he <;> omega

private theorem edgeIff {k : ℕ} (hk : 2 ≤ k) (i j : Fin k) :
    (j.val + k - i.val) % k ≤ 1 ↔ j = i ∨ j = nextVertex k hk i := by
  have hi := i.isLt
  have hj := j.isLt
  by_cases h : i.val ≤ j.val
  · have he : j.val + k - i.val = (j.val - i.val) + k := by omega
    rw [he, Nat.add_mod_right, Nat.mod_eq_of_lt (show j.val-i.val < k by omega)]
    unfold nextVertex
    split_ifs <;> simp [Fin.ext_iff] <;> omega
  · rw [Nat.mod_eq_of_lt (show j.val + k - i.val < k by omega)]
    unfold nextVertex
    split_ifs <;> simp [Fin.ext_iff] <;> omega

private theorem edgeCount {k : ℕ} (hk : 2 ≤ k) :
    ((Finset.univ : Finset (Fin k × Fin k)).filter
      (fun e => (e.2.val + k - e.1.val) % k ≤ 1)).card = 2*k := by
  classical
  let f (e : Fin k × Bool) : Fin k × Fin k :=
    (e.1, if e.2 then nextVertex k hk e.1 else e.1)
  have hf : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ h
    have hc : a = c := congrArg Prod.fst h
    subst c
    have hs := congrArg Prod.snd h
    cases b <;> cases d <;> simp [f, next_ne hk a, (next_ne hk a).symm] at hs ⊢
  let g : Fin k × Bool ↪ Fin k × Fin k := ⟨f,hf⟩
  have he : ((Finset.univ : Finset (Fin k × Fin k)).filter
       (fun e => (e.2.val + k - e.1.val) % k ≤ 1)) =
       (Finset.univ : Finset (Fin k × Bool)).map g := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_map]
    rw [edgeIff hk]
    constructor
    · rintro (h | h)
      · subst j
        exact ⟨(i,false), rfl⟩
      · subst j
        exact ⟨(i,true), rfl⟩
    · rintro ⟨⟨u,b⟩,hu⟩
      have hi : u = i := congrArg Prod.fst hu
      subst u
      have hj := congrArg Prod.snd hu
      cases b
      · exact Or.inl hj.symm
      · exact Or.inr hj.symm
  rw [he, Finset.card_map]
  simp [Fintype.card_prod, Nat.mul_comm]

theorem target_bound : target_pred (1) := by
  intro η hη
  obtain ⟨k,hk⟩ := exists_nat_gt (2/η+2)
  have h₂ : (2 : ℝ) < k := lt_of_le_of_lt (by linarith [div_nonneg (by norm_num : (0:ℝ) ≤ 2) hη.le]) hk
  have hkn : 2 ≤ k := by exact_mod_cast h₂.le
  have hk0 : (0 : ℝ) < k := by linarith
  have hh : (2 : ℝ) / k ≤ η := by
    have hb : (2 : ℝ)/η ≤ k := by linarith
    have hc := (div_le_iff₀ hη).mp hb
    exact (div_le_iff₀ hk0).mpr (by linarith only [hc])
  refine ⟨k,hkn,by linarith,?_⟩
  exact_mod_cast edgeCount hkn

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

import RuskeySavageHypercubeDag.Specs
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.NormNum

open scoped Classical

namespace RuskeySavageHypercubeDag.EmptyMatchingReflectedGrayCodeEliminator

private theorem edge_iff {d : ℕ} {u v : Fin d → Bool} :
    Specs.isHypercubeEdge u v ↔ ∃ i, u i ≠ v i ∧ ∀ j, j ≠ i → u j = v j := by
  classical
  unfold Specs.isHypercubeEdge
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · have hm : i ∈ Finset.univ.filter (fun j => u j ≠ v j) := by rw [hi]; simp
      exact (Finset.mem_filter.mp hm).2
    · by_contra hne
      have hm : j ∈ Finset.univ.filter (fun j => u j ≠ v j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hi, Finset.mem_singleton] at hm
      exact hj hm
  · rintro ⟨i, hi, hrest⟩
    refine ⟨i, Finset.ext fun j => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hji : j = i
    · subst j
      simp [hi]
    · simp [hji, hrest j hji]

private theorem edge_same_head {d : ℕ} (b : Bool) {u v : Fin d → Bool}
    (h : Specs.isHypercubeEdge u v) : Specs.isHypercubeEdge (Fin.cons b u) (Fin.cons b v) := by
  obtain ⟨i, hi, hrest⟩ := edge_iff.mp h
  refine edge_iff.mpr ⟨i.succ, by simpa, ?_⟩
  intro j
  refine Fin.cases (by simp) (fun k hk => ?_) j
  simpa using hrest k (fun e => hk (congrArg Fin.succ e))

private theorem edge_flip_head {d : ℕ} (u : Fin d → Bool) {a b : Bool} (h : a ≠ b) :
    Specs.isHypercubeEdge (Fin.cons a u) (Fin.cons b u) := by
  apply edge_iff.mpr
  refine ⟨0, by simpa, ?_⟩
  intro j
  exact Fin.cases (by simp) (fun _ _ => by simp) j

private theorem edge_symm {d : ℕ} {u v : Fin d → Bool} (h : Specs.isHypercubeEdge u v) :
    Specs.isHypercubeEdge v u := by
  obtain ⟨i, hi, hrest⟩ := edge_iff.mp h
  exact edge_iff.mpr ⟨i, hi.symm, fun j hj => (hrest j hj).symm⟩

private def reflect {m d : ℕ} (f : Fin m ≃ (Fin d → Bool)) :
    Fin (m + m) ≃ (Fin (d + 1) → Bool) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr f (Fin.revPerm.trans f)).trans
    ((Equiv.boolProdEquivSum (Fin d → Bool)).symm.trans (Fin.consEquiv fun _ => Bool)))

private theorem reflect_left {m d : ℕ} (f : Fin m ≃ (Fin d → Bool)) (i : Fin m) :
    reflect f (Fin.castAdd m i) = Fin.cons false (f i) := by
  simp [reflect, Fin.consEquiv]

private theorem reflect_right {m d : ℕ} (f : Fin m ≃ (Fin d → Bool)) (i : Fin m) :
    reflect f (Fin.natAdd m i) = Fin.cons true (f i.rev) := by
  simp only [reflect, Equiv.trans_apply, finSumFinEquiv_symm_apply_natAdd] <;> rfl

private theorem reflect_path {m d : ℕ} (f : Fin m ≃ (Fin d → Bool))
    (hpath : ∀ i j : Fin m, j.val = i.val + 1 → Specs.isHypercubeEdge (f i) (f j))
    (i j : Fin (m + m)) (h : j.val = i.val + 1) :
    Specs.isHypercubeEdge (reflect f i) (reflect f j) := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i <;> rcases j with j | j
  · simp only [finSumFinEquiv_apply_left, reflect_left]
    exact edge_same_head false (hpath i j h)
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd] at h
    simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, reflect_left, reflect_right]
    have e : j.rev = i := Fin.ext (by have := i.isLt; simp [Fin.val_rev]; omega)
    rw [e]
    exact edge_flip_head _ (by decide)
  · simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right,
      Fin.val_castAdd, Fin.val_natAdd] at h
    have := j.isLt
    omega
  · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at h
    simp only [finSumFinEquiv_apply_right, reflect_right]
    have hrev : i.rev.val = j.rev.val + 1 := by
      have := j.isLt
      simp [Fin.val_rev]
      omega
    exact edge_same_head true (edge_symm (hpath j.rev i.rev hrev))

private theorem reflect_wrap {m d : ℕ} (f : Fin m ≃ (Fin d → Bool))
    (i j : Fin (m + m)) (hi : i.val + 1 = m + m) (hj : j.val = 0) :
    Specs.isHypercubeEdge (reflect f i) (reflect f j) := by
  obtain ⟨i, rfl⟩ := finSumFinEquiv.surjective i
  obtain ⟨j, rfl⟩ := finSumFinEquiv.surjective j
  rcases i with i | i
  · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hi
    have := i.isLt
    omega
  · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hi
    rcases j with j | j
    · simp only [finSumFinEquiv_apply_left, Fin.val_castAdd] at hj
      simp only [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, reflect_left, reflect_right]
      have e : i.rev = j := Fin.ext (by simp [Fin.val_rev]; omega)
      rw [e]
      exact edge_flip_head _ (by decide)
    · simp only [finSumFinEquiv_apply_right, Fin.val_natAdd] at hj
      have := i.isLt
      omega

private theorem reflectedOrdering (d : ℕ) :
    ∃ f : Fin (2 ^ d) ≃ (Fin d → Bool),
      (∀ i j : Fin (2 ^ d), j.val = i.val + 1 → Specs.isHypercubeEdge (f i) (f j)) ∧
      (0 < d → ∀ i j : Fin (2 ^ d), i.val + 1 = 2 ^ d → j.val = 0 →
        Specs.isHypercubeEdge (f i) (f j)) := by
  induction d with
  | zero =>
    let e : Fin (2 ^ 0) ≃ (Fin 0 → Bool) :=
      ⟨fun _ => Fin.elim0, fun _ => ⟨0, by decide⟩,
        fun i => Fin.ext (by have hi := i.isLt; norm_num at hi ⊢ <;> omega),
        fun f => funext fun i => Fin.elim0 i⟩
    refine ⟨e, ?_, by omega⟩
    intro i j h
    have hj := j.isLt
    norm_num at hj
    omega
  | succ d ih =>
    rw [pow_succ, Nat.mul_two]
    obtain ⟨f, hpath, _⟩ := ih
    exact ⟨reflect f, reflect_path f hpath, fun _ => reflect_wrap f⟩
theorem empty_matching_gray_code_ok : RuskeySavageHypercubeDag.Specs.EmptyMatchingReflectedGrayCodeEliminatorSpec := by
  intro d hd
  obtain ⟨f, hpath, hwrap⟩ := reflectedOrdering d
  refine ⟨Equiv.refl _, f, ?_⟩
  intro i j h
  change Specs.isHypercubeEdge (f i) (f j)
  by_cases hlt : i.val + 1 < 2 ^ d
  · exact hpath i j (h.trans (Nat.mod_eq_of_lt hlt))
  · have hend : i.val + 1 = 2 ^ d := by have := i.isLt; omega
    rw [hend, Nat.mod_self] at h
    exact hwrap (by omega) i j hend h

end RuskeySavageHypercubeDag.EmptyMatchingReflectedGrayCodeEliminator

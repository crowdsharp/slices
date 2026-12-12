import Mathlib.Data.Fintype.Sum
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ko/b54-konig-matching-cover/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for König's Theorem:
    for every bipartite graph on `Fin m × Fin n`, min vertex cover size `≤ C ·` max matching size (exact `C = 1`). -/
def target_pred (C : ℝ) : Prop :=
  ∀ (m n : ℕ) (E : Finset (Fin m × Fin n)),
    ∃ (M : Finset (Fin m × Fin n)) (A : Finset (Fin m)) (B : Finset (Fin n)),
      M ⊆ E ∧
      (∀ e1 ∈ M, ∀ e2 ∈ M, e1 ≠ e2 → e1.1 ≠ e2.1 ∧ e1.2 ≠ e2.2) ∧
      (∀ e ∈ E, e.1 ∈ A ∨ e.2 ∈ B) ∧
      ((A.card + B.card : ℕ) : ℝ) ≤ C * (M.card : ℝ)

theorem target_bound : target_pred (1) := by
  classical
  intro m n E
  let neigh (S : Finset (Fin m)) := (Finset.univ : Finset (Fin n)).filter
    (fun y => ∃ x ∈ S, (x,y) ∈ E)
  let gap (S : Finset (Fin m)) : ℤ := (S.card:ℤ) - (neigh S).card
  obtain ⟨S,_,hmax⟩ := Finset.exists_max_image
    (Finset.univ : Finset (Finset (Fin m))) gap ⟨∅,Finset.mem_univ _⟩
  have hgap : 0 ≤ gap S := by
    have h := hmax ∅ (Finset.mem_univ _)
    simpa [gap,neigh] using h
  let d := (gap S).toNat
  have hd : (d:ℤ) = (S.card:ℤ)-(neigh S).card := Int.toNat_of_nonneg hgap
  let r (x : Fin m) (y : Fin n ⊕ Fin d) : Prop :=
    match y with
    | .inl y => (x,y) ∈ E
    | .inr _ => True
  letI : DecidableRel r := fun x y => Classical.propDecidable (r x y)
  obtain ⟨f,hf,hfE⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective r).mp (by
    intro T
    let U := (Finset.univ : Finset (Fin n ⊕ Fin d)).filter (fun y => ∃ x ∈ T, r x y)
    have hcard : T.card ≤ U.card := by
      by_cases hT : T = ∅
      · simp only [hT,Finset.card_empty,zero_le]
      have hLeft : U.toLeft = neigh T := by
        ext y
        simp only [U,neigh,Finset.mem_toLeft,Finset.mem_filter,Finset.mem_univ,true_and,r]
      have hRight : U.toRight = Finset.univ := by
        ext y
        simp only [U,Finset.mem_toRight,Finset.mem_filter,Finset.mem_univ,true_and,r]
        obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr hT
        exact ⟨fun _ => trivial, fun _ => ⟨x,hx,trivial⟩⟩
      rw [← Finset.card_toLeft_add_card_toRight,hLeft,hRight,Finset.card_univ,Fintype.card_fin]
      have hb := hmax T (Finset.mem_univ _)
      dsimp only [gap] at hb
      omega
    convert hcard using 2
    ext y
    simp only [U,Finset.mem_filter])
  let M := E.filter (fun e => f e.1 = Sum.inl e.2)
  let A := Sᶜ
  let B := neigh S
  let U := Finset.univ.image f
  have hcardU : U.card = m := by
    dsimp only [U]
    rw [Finset.card_image_of_injective _ hf,Finset.card_univ,Fintype.card_fin]
  have hleft : m-d ≤ U.toLeft.card := by
    have hh := Finset.card_toLeft_add_card_toRight (u := U)
    have hr : U.toRight.card ≤ d := by
      simpa only [Fintype.card_fin] using Finset.card_le_univ U.toRight
    omega
  have htarget : U.toLeft ⊆ M.image Prod.snd := by
    intro y hy
    have hf' := Finset.mem_toLeft.mp hy
    obtain ⟨x,_,hx⟩ := Finset.mem_image.mp hf'
    have hxy : (x,y) ∈ E := by
      have ht := hfE x
      rwa [hx] at ht
    exact Finset.mem_image.mpr ⟨(x,y),Finset.mem_filter.mpr ⟨hxy,hx⟩,rfl⟩
  have hlow : m-d ≤ M.card :=
    hleft.trans ((Finset.card_le_card htarget).trans Finset.card_image_le)
  refine ⟨M,A,B,Finset.filter_subset _ _,?_,?_,?_⟩
  · intro e1 he1 e2 he2 hdiff
    have he1' := (Finset.mem_filter.mp he1).2
    have he2' := (Finset.mem_filter.mp he2).2
    constructor
    · intro h
      apply hdiff
      exact Prod.ext h (Sum.inl.inj (he1'.symm.trans ((congrArg f h).trans he2')))
    · intro h
      apply hdiff
      exact Prod.ext (hf (he1'.trans ((congrArg Sum.inl h).trans he2'.symm))) h
  · intro e he
    by_cases he1 : e.1 ∈ S
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _,e.1,he1,by simpa only [Prod.mk.eta] using he⟩)
    · exact Or.inl (Finset.mem_compl.mpr he1)
  · have hA : A.card = m-S.card := by
      simp only [A,Finset.card_compl,Fintype.card_fin]
    have hs : S.card≤m := by simpa only [Fintype.card_fin] using Finset.card_le_univ S
    have he : A.card+B.card = m-d := by
      change A.card+(neigh S).card = m-d
      omega
    rw [one_mul,he]
    exact_mod_cast hlow

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

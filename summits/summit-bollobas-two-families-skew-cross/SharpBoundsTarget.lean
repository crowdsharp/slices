/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-bollobas-two-families-skew-cross`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-bollobas-two-families-skew-cross/ (exclude .lake/) -/

import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Bollobás Two-Families Cross-Disjoint Set-Pairs & LYM Generalization Theorem (`summit-bollobas-two-families-skew-cross`):
    If pairs (A₁, B₁)..(A_m, B_m) of finite subsets satisfy A_i ∩ B_i = ∅ for every i and A_i ∩ B_j ≠ ∅ whenever i ≠ j (or skew i < j in symmetric form), then ∑_{i=1}^m C(|A_i| + |B_i|, |A_i|)^{-1} ≤ 1!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-bollobas-two-families-skew-cross/`. -/
def target_conjecture : Prop :=
  ∀ (N m : ℕ) (A B : Fin m → Finset (Fin N)),
    (∀ i : Fin m, Disjoint (A i) (B i)) →
    (∀ i j : Fin m, i ≠ j → ((A i) ∩ (B j)).Nonempty) →
    (∑ i : Fin m, (1 : ℝ) / (Nat.choose ((A i).card + (B i).card) (A i).card : ℝ)) ≤ 1

private def separatedRanks {A B : Type*} {a b : ℕ} (q : A ⊕ B ≃ Fin (a+b)) : Prop :=
  ∀ x : A, ∀ y : B, q (Sum.inl x) < q (Sum.inr y)

private theorem separated_left {A B : Type*} [Fintype A] [Fintype B]
    {q : A ⊕ B ≃ Fin (Fintype.card A + Fintype.card B)} (hq : separatedRanks q) (x : A) :
    (q (.inl x)).val < Fintype.card A := by
  let f (y : B) : Fin (Fintype.card A + Fintype.card B - (q (.inl x)).val - 1) :=
    ⟨(q (.inr y)).val - (q (.inl x)).val - 1, by
      have hh := (q (Sum.inr y)).isLt
      have hh' := hq x y
      change (q (.inl x)).val < (q (.inr y)).val at hh'
      omega⟩
  have hi : Function.Injective f := by
    intro y z he
    have he' := congrArg Fin.val he
    have hy := hq x y
    have hz := hq x z
    change (q (.inl x)).val < (q (.inr y)).val at hy
    change (q (.inl x)).val < (q (.inr z)).val at hz
    change (q (.inr y)).val - (q (.inl x)).val - 1 =
      (q (.inr z)).val - (q (.inl x)).val - 1 at he'
    exact Sum.inr.inj (q.injective (Fin.ext (by omega)))
  have hc := Fintype.card_le_of_injective f hi
  rw [Fintype.card_fin] at hc
  have hh := (q (Sum.inl x)).isLt
  omega

private theorem separated_right {A B : Type*} [Fintype A] [Fintype B]
    {q : A ⊕ B ≃ Fin (Fintype.card A + Fintype.card B)} (hq : separatedRanks q) (y : B) :
    Fintype.card A ≤ (q (.inr y)).val := by
  let f (x : A) : Fin (q (.inr y)).val := ⟨(q (.inl x)).val, hq x y⟩
  have h := Fintype.card_le_of_injective f
    (fun x z hz => by
      have h := congrArg (fun a : Fin (q (.inr y)).val => a.val) hz
      exact Sum.inl.inj (q.injective (Fin.ext h)))
  simpa using h

private noncomputable def rankBlocks (A B : Type*) [Fintype A] [Fintype B] :
    {q : A ⊕ B ≃ Fin (Fintype.card A + Fintype.card B) // separatedRanks q} ≃
      ((A ≃ Fin (Fintype.card A)) × (B ≃ Fin (Fintype.card B))) := by
  classical
  let m := Fintype.card A
  let n := Fintype.card B
  let left (q : {q : A ⊕ B ≃ Fin (m+n) // separatedRanks q}) (x : A) : Fin m :=
    ⟨(q.val (.inl x)).val,separated_left q.property x⟩
  let right (q : {q : A ⊕ B ≃ Fin (m+n) // separatedRanks q}) (y : B) : Fin n :=
    ⟨(q.val (.inr y)).val - m, by
      have h := (q.val (Sum.inr y)).isLt
      have ha := separated_right q.property y
      dsimp only [m,n] at *
      omega⟩
  have hl (q : {q : A ⊕ B ≃ Fin (m+n) // separatedRanks q}) : Function.Bijective (left q) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨fun x y he => by
      have hh := congrArg (fun a : Fin m => a.val) he
      exact Sum.inl.inj (q.val.injective (Fin.ext hh)), by simp [m]⟩
  have hr (q : {q : A ⊕ B ≃ Fin (m+n) // separatedRanks q}) : Function.Bijective (right q) := by
    apply (Fintype.bijective_iff_injective_and_card _).mpr
    refine ⟨?_,by simp [n]⟩
    intro x y he
    have h := congrArg Fin.val he
    have hx := separated_right q.property x
    have hy := separated_right q.property y
    change (q.val (.inr x)).val - m = (q.val (.inr y)).val - m at h
    exact Sum.inr.inj (q.val.injective (Fin.ext (by dsimp only [m] at *; omega)))
  refine
    { toFun := fun q => (Equiv.ofBijective _ (hl q), Equiv.ofBijective _ (hr q))
      invFun := fun e => ⟨(Equiv.sumCongr e.1 e.2).trans finSumFinEquiv, ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro x y
    change (e.1 x).val < m + (e.2 y).val
    have := (e.1 x).isLt
    omega
  · intro q
    apply Subtype.ext
    ext (x | y)
    · rfl
    · change m + ((q.val (.inr y)).val - m) = _
      have h := separated_right q.property y
      dsimp only [m] at *
      omega
  · intro e
    apply Prod.ext
    · ext x; rfl
    · ext y
      change m + (e.2 y).val - m = _
      omega

private def beforePair {N : ℕ} (A B : Finset (Fin N)) (g : Equiv.Perm (Fin N)) : Prop :=
  ∀ x ∈ A, ∀ y ∈ B, g x < g y

private theorem card_beforePair {N : ℕ} (A B : Finset (Fin N)) (hAB : Disjoint A B) :
    Fintype.card {g : Equiv.Perm (Fin N) // beforePair A B g} *
      Nat.choose (A.card+B.card) A.card = N.factorial := by
  classical
  let U := A ∪ B
  let uAB := Equiv.Finset.union A B hAB
  let G := Equiv.Perm (Fin N)
  let K := Equiv.Perm U
  let lift (s : K) := s.extendDomain (Equiv.refl U)
  let act (g : G) (s : K) := (lift s).trans g
  have invLeft (g : G) (s : K) : act ((lift s).symm.trans g) s = g := by
    apply Equiv.ext
    intro i
    simp [act]
  have invRight (g : G) (s : K) : (lift s).symm.trans (act g s) = g := by
    apply Equiv.ext
    intro i
    simp [act]
  let D := {z : G × K // beforePair A B (act z.1 z.2)}
  let Good := {g : G // beforePair A B g}
  letI : Fintype D := Fintype.ofFinite _
  letI (g : G) : Fintype {s : K // beforePair A B (act g s)} := Fintype.ofFinite _
  let e₁ : D ≃ Good × K :=
    { toFun := fun z => (⟨act z.val.1 z.val.2,z.property⟩,z.val.2)
      invFun := fun z => ⟨(((lift z.2).symm.trans z.1.val),z.2), by
        rw [invLeft]; exact z.1.property⟩
      left_inv := by intro z; apply Subtype.ext; exact Prod.ext (invRight _ _) rfl
      right_inv := by intro z; exact Prod.ext (Subtype.ext (invLeft _ _)) rfl }
  let e₂ : D ≃ Σ g : G, {s : K // beforePair A B (act g s)} :=
    { toFun := fun z => ⟨z.val.1,⟨z.val.2,z.property⟩⟩
      invFun := fun z => ⟨(z.1,z.2.val),z.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcU : U.card = Fintype.card A + Fintype.card B := by
    simpa [U, Fintype.card_coe] using Finset.card_union_of_disjoint hAB
  have fiber (g : G) : Fintype.card {s : K // beforePair A B (act g s)} =
      (A.card.factorial * B.card.factorial) := by
    let V := U.image g
    let f : U → V := fun x => ⟨g x,Finset.mem_image_of_mem g x.property⟩
    have hf : Function.Bijective f := by
      refine ⟨fun a b h => Subtype.ext (g.injective (congrArg Subtype.val h)),?_⟩
      intro x
      obtain ⟨y,hy,hxy⟩ := Finset.mem_image.mp x.property
      exact ⟨⟨y,hy⟩,Subtype.ext hxy⟩
    have hV : V.card = Fintype.card A + Fintype.card B :=
      (Finset.card_image_of_injective U g.injective).trans hcU
    let o := V.orderIsoOfFin hV
    let r := (Equiv.ofBijective f hf).trans o.symm.toEquiv
    let e : K ≃ ((A ⊕ B) ≃ Fin (Fintype.card A + Fintype.card B)) :=
      Equiv.equivCongr uAB.symm r
    have hg (s : K) : beforePair A B (act g s) ↔ separatedRanks (e s) := by
      have hact (x : U) : act g s x.val = g (s x).val := by
        change g ((s.extendDomain (Equiv.refl U)) x.val) = _
        exact congrArg g (s.extendDomain_apply_image (Equiv.refl U) x)
      constructor
      · intro h a b
        let aa := uAB (.inl a)
        let bb := uAB (.inr b)
        change o.symm (f (s aa)) < o.symm (f (s bb))
        rw [o.symm.lt_iff_lt]
        have hh := h a.val a.property b.val b.property
        change act g s aa.val < act g s bb.val at hh
        change g (s aa).val < g (s bb).val
        simpa only [hact] using hh
      · intro h a ha b hb
        let aa := uAB (.inl ⟨a,ha⟩)
        let bb := uAB (.inr ⟨b,hb⟩)
        have hh := h ⟨a,ha⟩ ⟨b,hb⟩
        change o.symm (f (s aa)) < o.symm (f (s bb)) at hh
        rw [o.symm.lt_iff_lt] at hh
        change g (s aa).val < g (s bb).val at hh
        change act g s aa.val < act g s bb.val
        simpa only [hact] using hh
    letI : Fintype {q : A ⊕ B ≃ Fin (Fintype.card A + Fintype.card B) // separatedRanks q} :=
      Fintype.ofEquiv _ (rankBlocks A B).symm
    rw [Fintype.card_congr (Equiv.subtypeEquiv e hg), Fintype.card_congr (rankBlocks A B),
      Fintype.card_prod, Fintype.card_equiv (Fintype.equivFin A), Fintype.card_equiv (Fintype.equivFin B)]
    simp
  have h₁ := Fintype.card_congr e₁
  have h₂ := Fintype.card_congr e₂
  rw [Fintype.card_prod, Fintype.card_perm] at h₁
  rw [Fintype.card_sigma] at h₂
  simp only [fiber, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, G, Fintype.card_perm,
    Fintype.card_fin] at h₂
  have he := h₁.symm.trans h₂
  rw [Fintype.card_coe, hcU, Fintype.card_coe, Fintype.card_coe,
    ← Nat.add_choose_mul_factorial_mul_factorial A.card B.card] at he
  rw [← Nat.choose_symm_add (a := A.card) (b := B.card)] at he
  have hmul : (A.card.factorial * B.card.factorial) *
      (Fintype.card {g : Equiv.Perm (Fin N) // beforePair A B g} *
        Nat.choose (A.card+B.card) A.card) =
      (A.card.factorial * B.card.factorial) * N.factorial := by
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Good] using he
  exact Nat.eq_of_mul_eq_mul_left (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) hmul

theorem target_theorem : target_conjecture := by
  classical
  intro N m A B hd hb
  let F (i : Fin m) := Finset.univ.filter (beforePair (A i) (B i))
  have hdis (i j : Fin m) (hij : i ≠ j) : Disjoint (F i) (F j) := by
    apply Finset.disjoint_left.mpr
    intro g hi hj
    obtain ⟨a,ha⟩ := hb i j hij
    obtain ⟨b,hb'⟩ := hb j i hij.symm
    have ha' := Finset.mem_inter.mp ha
    have hb'' := Finset.mem_inter.mp hb'
    exact lt_asymm ((Finset.mem_filter.mp hi).2 a ha'.1 b hb''.2)
      ((Finset.mem_filter.mp hj).2 b hb''.1 a ha'.2)
  have hsum : (∑ i, (F i).card) ≤ N.factorial := by
    rw [← Finset.card_biUnion (fun i _ j _ h => hdis i j h)]
    simpa [Fintype.card_perm] using Finset.card_le_univ (Finset.univ.biUnion F)
  have hfrac (i : Fin m) :
      (1 : ℝ) / (Nat.choose ((A i).card + (B i).card) (A i).card : ℝ) =
        ((F i).card : ℝ) / (N.factorial : ℝ) := by
    have hcard := card_beforePair (A i) (B i) (hd i)
    have hnat : (F i).card * Nat.choose ((A i).card + (B i).card) (A i).card =
        N.factorial := by
      convert hcard using 2
      simp [F, Fintype.card_subtype]
    have hval : ((F i).card : ℝ) * ((Nat.choose ((A i).card + (B i).card) (A i).card : ℕ) : ℝ) =
        (N.factorial : ℝ) := by exact_mod_cast hnat
    have hc : 0 < (Nat.choose ((A i).card + (B i).card) (A i).card : ℝ) := by
      exact_mod_cast Nat.choose_pos (by omega : (A i).card ≤ (A i).card + (B i).card)
    have hn : 0 < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
    apply (div_eq_div_iff hc.ne' hn.ne').2
    simpa [mul_comm] using hval.symm
  simp_rw [hfrac, ← Finset.sum_div]
  apply (div_le_iff₀ (by exact_mod_cast Nat.factorial_pos N)).2
  simpa only [one_mul] using (show (∑ i, ((F i).card : ℝ)) ≤ (N.factorial : ℝ) by exact_mod_cast hsum)
end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_theorem

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Ring.RingNF
import Mathlib.Tactic.NormNum.Ineq

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under gr/b52-grid-isoperim-z2-n16/ (exclude .lake/) -/


namespace SharpBounds

/-- Airtight Mathlib-bound spec for Discrete `ℤ²` Edge-Isoperimetric Inequality at size `16`:
    every `S ⊆ ℤ × ℤ` of cardinality `16` has at least `C` unit boundary edges. -/
def target_pred (C : ℝ) : Prop :=
  ∀ S : Finset (ℤ × ℤ),
    S.card = 16 →
    C ≤ ((S.sum (fun p =>
      (if (p.1 + 1, p.2) ∉ S then 1 else 0) +
      (if (p.1 - 1, p.2) ∉ S then 1 else 0) +
      (if (p.1, p.2 + 1) ∉ S then 1 else 0) +
      (if (p.1, p.2 - 1) ∉ S then 1 else 0))) : ℝ)

private theorem rowExits (S : Finset (ℤ × ℤ)) (d : ℤ) (hd : d*d=1) :
    (S.image Prod.snd).card ≤ (S.filter (fun p => (p.1+d,p.2) ∉ S)).card := by
  classical
  let T := S.filter (fun p => (p.1+d,p.2) ∉ S)
  have hsub : S.image Prod.snd ⊆ T.image Prod.snd := by
    intro y hy
    obtain ⟨p,hp,hpy⟩ := Finset.mem_image.mp hy
    let U := (S.filter (fun t => t.2=y)).image (fun t => d*t.1)
    have hn : U.Nonempty :=
      ⟨d*p.1,Finset.mem_image.mpr ⟨p,Finset.mem_filter.mpr ⟨hp,hpy⟩,rfl⟩⟩
    obtain ⟨q,hq,hqe⟩ := Finset.mem_image.mp (Finset.max'_mem U hn)
    obtain ⟨hqS,hqy⟩ := Finset.mem_filter.mp hq
    refine Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨hqS,?_⟩,hqy⟩
    intro hnext
    have hnxt : d*(q.1+d) ∈ U :=
      Finset.mem_image.mpr ⟨(q.1+d,q.2),Finset.mem_filter.mpr ⟨hnext,hqy⟩,rfl⟩
    have hle := Finset.le_max' U _ hnxt
    rw [← hqe,mul_add,hd] at hle
    omega
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private theorem colExits (S : Finset (ℤ × ℤ)) (d : ℤ) (hd : d*d=1) :
    (S.image Prod.fst).card ≤ (S.filter (fun p => (p.1,p.2+d) ∉ S)).card := by
  classical
  let sw (p : ℤ × ℤ) := (p.2,p.1)
  have hinv : Function.Involutive sw := fun _ => rfl
  let T := S.image sw
  have hrow := rowExits T d hd
  have hl : T.image Prod.snd = S.image Prod.fst := by simp only [T,Finset.image_image]; rfl
  have hfilter : T.filter (fun p => (p.1+d,p.2) ∉ T) =
      (S.filter (fun p => (p.1,p.2+d) ∉ S)).image sw := by
    ext p
    simp only [T,Finset.mem_filter,Finset.mem_image]
    constructor
    · rintro ⟨⟨q,hq,hpq⟩,hn⟩
      subst p
      refine ⟨q,⟨hq,?_⟩,rfl⟩
      intro hqq
      exact hn ⟨(q.1,q.2+d),hqq,rfl⟩
    · rintro ⟨q,⟨hq,hn⟩,hpq⟩
      subst p
      refine ⟨⟨q,hq,rfl⟩,?_⟩
      rintro ⟨z,hz,he⟩
      apply hn
      have hze := congrArg sw he
      change z = (q.1,q.2+d) at hze
      exact hze ▸ hz
  rw [hl,hfilter] at hrow
  exact hrow.trans Finset.card_image_le

private theorem gridProjections (S : Finset (ℤ × ℤ)) :
    S.card ≤ (S.image Prod.fst).card*(S.image Prod.snd).card := by
  classical
  rw [← Finset.card_product]
  apply Finset.card_le_card
  intro p hp
  exact Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ hp,Finset.mem_image_of_mem _ hp⟩

private theorem gridBoundary (S : Finset (ℤ × ℤ)) :
    2*((S.image Prod.fst).card+(S.image Prod.snd).card) ≤
      S.sum (fun p =>
        (if (p.1+1,p.2) ∉ S then (1:ℕ) else 0) +
        (if (p.1-1,p.2) ∉ S then (1:ℕ) else 0) +
        (if (p.1,p.2+1) ∉ S then (1:ℕ) else 0) +
        (if (p.1,p.2-1) ∉ S then (1:ℕ) else 0)) := by
  classical
  have hr := rowExits S 1 (by decide)
  have hl := rowExits S (-1) (by decide)
  have hu := colExits S 1 (by decide)
  have hd := colExits S (-1) (by decide)
  simp only [Finset.sum_add_distrib, Finset.sum_boole (R := ℕ), Nat.cast_id]
  simp only [← sub_eq_add_neg] at hl hd
  omega

theorem target_bound : target_pred (16) := by
  intro S hcard
  let r := (S.image Prod.fst).card
  let c := (S.image Prod.snd).card
  have hprod := gridProjections S
  rw [hcard] at hprod
  change 16 ≤ r*c at hprod
  have hprod' : (16:ℤ) ≤ (r:ℤ)*(c:ℤ) := by exact_mod_cast hprod
  have hsum : 16 ≤ 2*(r+c) := by
    by_contra h
    have hu : (r:ℤ)+(c:ℤ) ≤ 7 := by omega
    have h0 : 0 ≤ (r:ℤ)+(c:ℤ) := by omega
    have hsq : ((r:ℤ)+(c:ℤ))^2 ≤ (7:ℤ)^2 :=
      pow_le_pow_left₀ h0 hu _
    nlinarith only [hsq,hprod',sq_nonneg ((r:ℤ)-(c:ℤ))]
  exact_mod_cast hsum.trans (gridBoundary S)

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

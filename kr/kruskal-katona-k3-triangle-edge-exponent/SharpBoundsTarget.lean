/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.KruskalKatonaK3TriangleEdgeExponentBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : KruskalKatonaK3TriangleEdgeExponentBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/kr/kruskal-katona-k3-triangle-edge-exponent/ (exclude .lake/) -/

import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Equiv.Fin.Basic

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Lovász–Kruskal–Katona Triangle-to-Edge Power-Law Constant (|T| ≤ C · |∂T|^{3/2} for 3-Uniform Families) (`kruskal-katona-k3-triangle-edge-exponent`):
    Sharp universal constant C = 2/9 in |F|^2 <= C * |partial F|^3 for 3-uniform hypergraphs. -/
def KruskalKatonaK3TriangleEdgeExponentBound (C : ℝ) : Prop :=
  (2 / 9 : ℝ) ≤ C ∧
  ∀ (n : ℕ) (F : Finset (Finset (Fin n))),
    (∀ A ∈ F, A.card = 3) →
    let shadow := (Finset.univ.powersetCard 2).filter (fun B => ∃ A ∈ F, B ⊆ A)
    ((F.card : ℝ) ^ 2) ≤ C * ((shadow.card : ℝ) ^ 3)

private noncomputable def ordered {n : ℕ} (r : ℕ) (F : Finset (Finset (Fin n))) :
    Finset (Fin r → Fin n) :=
  Finset.univ.filter fun f => Function.Injective f ∧ Finset.univ.image f ∈ F

private theorem ordered_count {n r : ℕ} (F : Finset (Finset (Fin n)))
    (hF : ∀ A ∈ F, A.card = r) :
    (ordered r F).card = F.card * r.factorial := by
  let P := F × Equiv.Perm (Fin r)
  let e (A : F) : Fin r ≃ ↥A.val := Fintype.equivOfCardEq (by simp [hF A.val A.2])
  let f (p : P) (i : Fin r) : Fin n := (e p.1 (p.2 i)).val
  have hset (p : P) : Finset.univ.image (f p) = p.1.val := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 hx
      exact (e p.1 (p.2 i)).2
    · intro hx
      obtain ⟨i, hi⟩ := (p.2.trans (e p.1)).surjective ⟨x,hx⟩
      exact Finset.mem_image.2 ⟨i,Finset.mem_univ _,congrArg Subtype.val hi⟩
  change (ordered r F).card = _
  have hcard : (Finset.univ : Finset P).card = (ordered r F).card := by
    apply Finset.card_nbij f
    · intro p _
      apply Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩
      refine ⟨Subtype.val_injective.comp ((e p.1).injective.comp p.2.injective), ?_⟩
      rw [hset]
      exact p.1.2
    · rintro ⟨A,a⟩ _ ⟨B,b⟩ _ h
      have hab : A = B := Subtype.ext ((hset ⟨A,a⟩).symm.trans
        ((congrArg (Finset.image · Finset.univ) h).trans (hset ⟨B,b⟩)))
      subst B
      congr 1
      exact Equiv.ext (fun i => (e A).injective (Subtype.ext (congrFun h i)))
    · intro g hg
      have h := (Finset.mem_filter.1 hg).2
      let A : F := ⟨Finset.univ.image g,h.2⟩
      let g' (i : Fin r) : ↥A.val := ⟨g i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩
      have hj : Function.Bijective g' := (Fintype.bijective_iff_injective_and_card g').2
        ⟨fun _ _ hh => h.1 (congrArg Subtype.val hh), by simp [hF A.val A.2]⟩
      let perm := (Equiv.ofBijective g' hj).trans (e A).symm
      refine ⟨⟨A,perm⟩,Finset.mem_univ _,?_⟩
      funext i
      change (e A ((e A).symm (g' i))).val = g i
      rw [Equiv.apply_symm_apply]
  rw [← hcard]
  simp [P,Fintype.card_perm]

private theorem trace_bound {V : Type} [Fintype V] (w : V → V → ℝ) :
    (∑ i, ∑ j, ∑ k, w i j * w j k * w k i)^2 ≤
      (∑ i, ∑ j, (w i j)^2)^3 := by
  let S := ∑ i, ∑ j, (w i j)^2
  let B (i j : V) := ∑ k, w j k * w k i
  let D := ∑ i, ∑ j, ∑ k, w i j * w j k * w k i
  change D^2 ≤ S^3
  have he : D = ∑ p : V × V, w p.1 p.2 * B p.1 p.2 := by
    rw [Fintype.sum_prod_type]
    simp only [D, B, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    ring
  have hb (i j : V) : (B i j)^2 ≤ (∑ k, (w j k)^2) * ∑ k, (w k i)^2 :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hc : (∑ p : V×V, (B p.1 p.2)^2) ≤ S^2 := by
    rw [Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, ∑ j, (∑ k, (w j k)^2) * ∑ k, (w k i)^2 :=
        Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => hb i j))
      _ = S^2 := by
        simp only [← Finset.sum_mul, ← Finset.mul_sum]
        rw [Finset.sum_comm (f := fun i k => (w k i)^2)]
        ring
  have hs : 0 ≤ S := Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => sq_nonneg _))
  calc
    D^2 ≤ (∑ p : V×V, (w p.1 p.2)^2) * ∑ p : V×V, (B p.1 p.2)^2 := by
      rw [he]
      exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ = S * (∑ p : V×V, (B p.1 p.2)^2) := by rw [Fintype.sum_prod_type]
    _ ≤ S * S^2 := mul_le_mul_of_nonneg_left hc hs
    _ = S^3 := by ring

private theorem two_image {n : ℕ} (f : Fin 2 → Fin n) :
    Finset.univ.image f = {f 0, f 1} := by
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl | rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

private theorem two_inj {n : ℕ} (f : Fin 2 → Fin n) :
    Function.Injective f ↔ f 0 ≠ f 1 := by
  refine ⟨fun h => h.ne (by decide), ?_⟩
  intro h i j hij
  fin_cases i <;> fin_cases j <;> simp_all

theorem coefficient_floor {C : ℝ} (h : KruskalKatonaK3TriangleEdgeExponentBound C) :
    (2/9 : ℝ) ≤ C := h.1

theorem target_bound : KruskalKatonaK3TriangleEdgeExponentBound (2/9) := by
  refine ⟨le_rfl, ?_⟩
  intro n F hF
  let S : Finset (Finset (Fin n)) :=
    (Finset.univ.powersetCard 2).filter (fun B => ∃ A ∈ F, B ⊆ A)
  change ((F.card : ℝ)^2) ≤ (2/9) * ((S.card : ℝ)^3)
  let w (i j : Fin n) : ℝ := if i ≠ j ∧ {i,j} ∈ S then 1 else 0
  let D := ∑ i, ∑ j, ∑ k, w i j * w j k * w k i
  have hw (i j) : 0 ≤ w i j := by dsimp [w]; split <;> norm_num
  have hS (e) (he : e ∈ S) : e.card = 2 :=
    (Finset.mem_powersetCard.1 (Finset.mem_filter.1 he).1).2
  have hEdge : (∑ i, ∑ j, (w i j)^2) = 2 * (S.card : ℝ) := by
    let e := finTwoArrowEquiv (Fin n)
    calc
      _ = ∑ p : Fin n × Fin n, (w p.1 p.2)^2 := (Fintype.sum_prod_type _).symm
      _ = ∑ f : Fin 2 → Fin n, (w (f 0) (f 1))^2 :=
        (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
      _ = ∑ f : Fin 2 → Fin n, if f ∈ ordered 2 S then (1 : ℝ) else 0 := by
        apply Finset.sum_congr rfl
        intro f _
        simp only [ordered, Finset.mem_filter, Finset.mem_univ, true_and, two_inj, two_image, w]
        split <;> norm_num
      _ = ((ordered 2 S).card : ℝ) := by
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ = 2 * (S.card : ℝ) := by
        rw [ordered_count S hS]
        change ((S.card * 2 : ℕ) : ℝ) = 2 * (S.card : ℝ)
        push_cast
        ring
  have hLow : 6 * (F.card : ℝ) ≤ D := by
    let e : (Fin 3 → Fin n) ≃ Fin n × Fin n × Fin n :=
      (Fin.consEquiv (fun _ : Fin 3 => Fin n)).symm.trans
        (Equiv.prodCongr (Equiv.refl _) (finTwoArrowEquiv (Fin n)))
    have hD : D = ∑ f : Fin 3 → Fin n, w (f 0) (f 1) * w (f 1) (f 2) * w (f 2) (f 0) := by
      calc
        _ = ∑ p : Fin n × Fin n × Fin n,
              w p.1 p.2.1 * w p.2.1 p.2.2 * w p.2.2 p.1 := by
          simp only [D, Fintype.sum_prod_type]
        _ = _ := (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm
    calc
      _ = ((ordered 3 F).card : ℝ) := by
        rw [ordered_count F hF]
        change 6 * (F.card : ℝ) = ((F.card * 6 : ℕ) : ℝ)
        push_cast
        ring
      _ = ∑ f : Fin 3 → Fin n, if f ∈ ordered 3 F then (1 : ℝ) else 0 :=
        by rw [Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
      _ ≤ D := by
        rw [hD]
        apply Finset.sum_le_sum
        intro f _
        split_ifs with hf
        · have hp := (Finset.mem_filter.1 hf).2
          have hed (i j : Fin 3) (hij : i ≠ j) : w (f i) (f j) = 1 := by
            have hne := hp.1.ne hij
            have he : {f i, f j} ∈ S := by
              refine Finset.mem_filter.2 ⟨Finset.mem_powersetCard.2
                ⟨Finset.subset_univ _, Finset.card_pair hne⟩, _, hp.2, ?_⟩
              intro u hu
              simp only [Finset.mem_insert, Finset.mem_singleton] at hu
              rcases hu with rfl | rfl
              · exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
              · exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
            simp [w,hne,he]
          rw [hed 0 1 (by decide), hed 1 2 (by decide), hed 2 0 (by decide)]
          norm_num
        · exact mul_nonneg (mul_nonneg (hw _ _) (hw _ _)) (hw _ _)
  have htrace := trace_bound w
  change D^2 ≤ _ at htrace
  rw [hEdge] at htrace
  have hnon : 0 ≤ 6 * (F.card : ℝ) := by positivity
  have hsq : (6 * (F.card : ℝ))^2 ≤ D^2 := (sq_le_sq₀ hnon (hnon.trans hLow)).2 hLow
  nlinarith

#print axioms coefficient_floor

#print axioms target_bound

end SharpBounds

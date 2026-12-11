/- CrowdSharp Grand Problem Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    SharpBounds.target_conjecture : Prop (DO NOT MODIFY)
   Required Export:  theorem target_theorem : target_conjecture := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/summits/submit (JSON `summit_id`: `summit-delsarte-linear-programming-code-bound`, single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under summits/summit-delsarte-linear-programming-code-bound/ (exclude .lake/) -/

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Grand Problem Specification — Delsarte Krawtchouk Positive-Definite Linear-Programming Binary Code Upper Bound (`summit-delsarte-linear-programming-code-bound`):
    For ANY (linear or non-linear!) binary code C ⊆ {0, 1}^n, the MacWilliams–Krawtchouk dual distance moments B_k = (1/|C|) ∑_{u,v ∈ C} K_k(d_H(u,v); n) = (1/|C|) ∑_{|S|=k} (∑_{u∈C} χ_S(u))² are ≥ 0 for every 0 ≤ k ≤ n — powering Delsarte's LP bound and McEliece–Rodemich–Rumsey–Welch!
    Export required in `SharpBoundsTarget.lean`:
      `theorem target_theorem : target_conjecture := ...`
    using standard Lean 4 axioms only (`--trust=0`, `0 sorry`, `leanprover/lean4:v4.36.0`). 
    Submit via `POST /api/summits/submit` or PR to `https://github.com/crowdsharp/slices` under `summits/summit-delsarte-linear-programming-code-bound/`. -/
def target_conjecture : Prop :=
  -- Formalizes Delsarte's (1973) Fundamental Krawtchouk Dual-Distribution Nonnegativity Theorem for ALL binary codes C <= {0,1}^n:
  ∀ (n k : ℕ) (Code : Finset (Fin n → Bool)),
    k ≤ n →
    let kraw := fun w : ℕ =>
      ∑ j ∈ Finset.range (k + 1),
        ((-1 : ℤ) ^ j) * (Nat.choose w j : ℤ) * (Nat.choose (n - w) (k - j) : ℤ)
    let dH := fun u v : Fin n → Bool => (Finset.univ.filter (fun i : Fin n => u i ≠ v i)).card
    0 ≤ ∑ u ∈ Code, ∑ v ∈ Code, kraw (dH u v)

/- @donor: subset-card-by-intersection | Counts fixed-size subsets by overlap with a fixed coordinate set. -/
theorem subset_fiber_card {n : ℕ} (D : Finset (Fin n)) {j k : ℕ} (hjk : j ≤ k) :
    (((Finset.univ : Finset (Fin n)).powersetCard k).filter
      (fun U => (U ∩ D).card = j)).card =
      D.card.choose j * (n-D.card).choose (k-j) := by
  classical
  let T := (Finset.univ : Finset (Fin n)) \ D
  have ht : T.card = n-D.card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ D), Finset.card_univ, Fintype.card_fin]
  let S := ((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun U => (U ∩ D).card = j)
  let P := (D.powersetCard j).product (T.powersetCard (k-j))
  have hp : P.card = D.card.choose j * (n-D.card).choose (k-j) := by
    dsimp [P]
    rw [Finset.card_product, Finset.card_powersetCard, Finset.card_powersetCard, ht]
  change S.card = _
  rw [← hp]
  refine Finset.card_bij (fun U _ => (U ∩ D,U \ D)) ?_ ?_ ?_
  · intro U hU
    obtain ⟨hu,ha⟩ := Finset.mem_filter.mp hU
    have hu' := (Finset.mem_powersetCard.mp hu).2
    have hs := Finset.card_inter_add_card_sdiff U D
    have hh : U \ D ⊆ T := fun i hi =>
      Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩
    have H : (U \ D).card = k-j := by omega
    exact Finset.mem_product.mpr
      ⟨Finset.mem_powersetCard.mpr ⟨Finset.inter_subset_right,ha⟩,
        Finset.mem_powersetCard.mpr ⟨hh,H⟩⟩
  · intro A _ B _ e
    have h1 : A ∩ D = B ∩ D := congrArg Prod.fst e
    have h2 : A \ D = B \ D := congrArg Prod.snd e
    exact calc
      A = A \ D ∪ A ∩ D := (Finset.sdiff_union_inter A D).symm
      _ = B \ D ∪ B ∩ D := by rw [h1,h2]
      _ = B := Finset.sdiff_union_inter B D
  · rintro ⟨A,B⟩ h
    obtain ⟨ha,hb⟩ := Finset.mem_product.mp h
    obtain ⟨haD,hac⟩ := Finset.mem_powersetCard.mp ha
    obtain ⟨hbT,hbc⟩ := Finset.mem_powersetCard.mp hb
    have hbD (x : Fin n) (hx : x ∈ B) : x ∉ D := (Finset.mem_sdiff.mp (hbT hx)).2
    have hdis : Disjoint A B :=
      Finset.disjoint_left.mpr fun x hx hx' => hbD x hx' (haD hx)
    have hin : (A ∪ B) ∩ D = A := by
      ext x
      simp only [Finset.mem_union, Finset.mem_inter]
      exact ⟨fun h => h.1.resolve_right (fun hb => hbD x hb h.2), fun h => ⟨Or.inl h,haD h⟩⟩
    have hout : (A ∪ B) \ D = B := by
      ext x
      simp only [Finset.mem_sdiff,Finset.mem_union]
      exact ⟨fun h => h.1.resolve_left (fun ha => h.2 (haD ha)), fun h => ⟨Or.inr h,hbD x h⟩⟩
    refine ⟨A ∪ B, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,?_⟩,by rw [hin,hac]⟩, ?_⟩
    · rw [Finset.card_union_of_disjoint hdis, hac,hbc]
      omega
    · change ((A ∪ B)∩D,(A ∪ B)\D) = (A,B)
      rw [hin,hout]

example (D : Finset (Fin 4)) :
    (((Finset.univ : Finset (Fin 4)).powersetCard 2).filter
      (fun U => (U ∩ D).card = 1)).card =
      D.card.choose 1 * (4-D.card).choose 1 :=
  subset_fiber_card D (by decide : 1 ≤ 2)

/- @end_donor -/

private def codeCharacter {n : ℕ} (U : Finset (Fin n)) (u : Fin n → Bool) : ℤ :=
  ∏ i ∈ U, (if u i then -1 else 1)

private theorem code_character_product {n : ℕ} (U : Finset (Fin n)) (u v : Fin n → Bool) :
    codeCharacter U u * codeCharacter U v =
      (-1 : ℤ) ^ (U ∩ Finset.univ.filter (fun i => u i ≠ v i)).card := by
  classical
  let D := Finset.univ.filter (fun i : Fin n => u i ≠ v i)
  have hb (i : Fin n) : (if u i then (-1:ℤ) else 1) * (if v i then -1 else 1) =
      if i ∈ D then -1 else 1 := by
    cases hu : u i <;> cases hv : v i <;> norm_num [D,hu,hv]
  have he : U.filter (fun i => i ∈ D) = U ∩ D := by ext i; simp
  unfold codeCharacter
  rw [← Finset.prod_mul_distrib]
  simp_rw [hb]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, he, Finset.prod_const]

private theorem code_kernel {n k : ℕ} (u v : Fin n → Bool) :
    (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
      codeCharacter U u * codeCharacter U v) =
      ∑ j ∈ Finset.range (k+1), (-1 : ℤ)^j *
        ((Finset.univ.filter (fun i => u i ≠ v i)).card.choose j : ℤ) *
        ((n-(Finset.univ.filter (fun i => u i ≠ v i)).card).choose (k-j) : ℤ) := by
  classical
  let D := Finset.univ.filter (fun i : Fin n => u i ≠ v i)
  let C := (Finset.univ : Finset (Fin n)).powersetCard k
  have hh (U : Finset (Fin n)) (hU : U ∈ C) : (U ∩ D).card ∈ Finset.range (k+1) := by
    have he := (Finset.mem_powersetCard.mp hU).2
    have hh := Finset.card_le_card (Finset.inter_subset_left (s₁ := U) (s₂ := D))
    exact Finset.mem_range.mpr (by omega)
  simp only [code_character_product]
  change (∑ U ∈ C, (-1:ℤ)^((U∩D).card)) = _
  rw [← Finset.sum_fiberwise_of_maps_to' hh (fun j => (-1:ℤ)^j)]
  apply Finset.sum_congr rfl
  intro j hj
  have hjk : j≤k := by have := Finset.mem_range.mp hj; omega
  rw [Finset.sum_const, subset_fiber_card D hjk, nsmul_eq_mul, Nat.cast_mul]
  ring

theorem target_theorem : target_conjecture := by
  intro n k Code hk
  classical
  let C := (Finset.univ : Finset (Fin n)).powersetCard k
  have hsum :
      (∑ u ∈ Code, ∑ v ∈ Code, ∑ U ∈ C, codeCharacter U u * codeCharacter U v) =
        ∑ U ∈ C, (∑ u ∈ Code, codeCharacter U u)^2 := by
    calc
      _ = ∑ u ∈ Code, ∑ U ∈ C, ∑ v ∈ Code, codeCharacter U u * codeCharacter U v := by
        apply Finset.sum_congr rfl
        intro u _
        exact Finset.sum_comm
      _ = ∑ U ∈ C, ∑ u ∈ Code, ∑ v ∈ Code, codeCharacter U u * codeCharacter U v :=
        Finset.sum_comm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro U _
        rw [pow_two, Finset.sum_mul]
        simp only [Finset.mul_sum]
  have hn : 0 ≤ ∑ U ∈ C, (∑ u ∈ Code, codeCharacter U u)^2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [← hsum] at hn
  simpa only [C, code_kernel] using hn

#print axioms target_theorem

end SharpBounds

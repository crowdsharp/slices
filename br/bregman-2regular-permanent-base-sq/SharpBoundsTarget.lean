import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.Push

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.Bregman2regularPermanentBaseSqBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : Bregman2regularPermanentBaseSqBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/br/bregman-2regular-permanent-base-sq/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Bregman Row-Sum-2 Squared Permanent Growth Base ((perm A)² ≤ C^n for All n, C = 2) (`bregman-2regular-permanent-base-sq`):
    Exact sharp base C = 2 in (perm A)^2 <= C^n for binary matrices with row sums <= 2. -/
def Bregman2regularPermanentBaseSqBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ (n : ℕ) (A : Fin n → Fin n → ℕ),
    1 ≤ n →
    (∀ i j : Fin n, A i j = 0 ∨ A i j = 1) →
    (∀ i : Fin n, ∑ j : Fin n, A i j ≤ 2) →
    (((∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)) ^ 2 : ℕ) : ℝ) ≤ (C ^ n)

private theorem uniqueOther {α : Type*} [DecidableEq α] {T : Finset α} (hc : T.card ≤ 2)
    {a b c : α} (ha : a ∈ T) (hb : b ∈ T) (hc' : c ∈ T)
    (hba : b ≠ a) (hca : c ≠ a) : b = c := by
  have hcard : (T.erase a).card ≤ 1 := by rw [Finset.card_erase_of_mem ha]; omega
  exact Finset.card_le_one.mp hcard b (Finset.mem_erase.mpr ⟨hba,hb⟩)
    c (Finset.mem_erase.mpr ⟨hca,hc'⟩)

private theorem permChoices {n : ℕ} (k : ℕ) (V : Finset (Fin n)) (S : Finset (Equiv.Perm (Fin n)))
    (hV : V.card = k)
    (hrows : ∀ i, (S.image (fun σ => σ i)).card ≤ 2)
    (hfixed : ∀ i ∉ V, ∀ σ ∈ S, ∀ τ ∈ S, σ i = τ i) : S.card ^ 2 ≤ 2 ^ k := by
  classical
  induction k using Nat.strong_induction_on generalizing V S with
  | ind k ih =>
    by_cases hsmall : S.card ≤ 1
    · exact (Nat.pow_le_pow_left hsmall 2).trans (by simp only [one_pow]; exact Nat.one_le_pow k 2 (by decide))
    · obtain ⟨a,ha,b,hb,hab⟩ : ∃ a ∈ S, ∃ b ∈ S, a ≠ b := by
        by_contra hh
        apply hsmall
        exact Finset.card_le_one.mpr fun a ha b hb => by_contra fun he => hh ⟨a,ha,b,hb,he⟩
      obtain ⟨i,hi⟩ : ∃ i, a i ≠ b i := by
        by_contra! hh
        exact hab (Equiv.ext hh)
      have hiV : i ∈ V := by
        by_contra hh
        exact hi (hfixed i hh a ha b hb)
      have second (c d : Equiv.Perm (Fin n)) (hc : c ∈ S) (hd : d ∈ S) (hne : c i ≠ d i) :
          ∃ j ∈ V, j ≠ i ∧ d j = c i := by
        let j := d.symm (c i)
        have hj : d j = c i := d.apply_symm_apply (c i)
        have hji : j ≠ i := fun he => hne (by rw [he] at hj; exact hj.symm)
        have hjV : j ∈ V := by
          by_contra hh
          exact hji (c.injective ((hfixed j hh c hc d hd).trans hj))
        exact ⟨j,hjV,hji,hj⟩
      have hk : 2 ≤ k := by
        obtain ⟨j,hjV,hji,-⟩ := second a b ha hb hi
        rw [← hV]
        have hh := Finset.card_le_card (show ({i,j} : Finset (Fin n)) ⊆ V from
          Finset.insert_subset hiV (Finset.singleton_subset_iff.mpr hjV))
        rwa [Finset.card_pair (Ne.symm hji)] at hh
      have hbranch (c d : Equiv.Perm (Fin n)) (hc : c ∈ S) (hd : d ∈ S) (hne : c i ≠ d i) :
          (S.filter (fun σ => σ i = c i)).card ^ 2 ≤ 2 ^ (k-2) := by
        obtain ⟨j,hjV,hji,hj⟩ := second c d hc hd hne
        let W := (V.erase i).erase j
        have hW : W.card = k-2 := by
          simp only [W, Finset.card_erase_of_mem hiV,
            Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hji,hjV⟩), hV]
          omega
        let T := S.filter (fun σ => σ i = c i)
        apply ih (k-2) (by omega) W T hW
        · intro r
          exact (Finset.card_le_card (Finset.image_subset_image (Finset.filter_subset _ _))).trans (hrows r)
        · intro r hr u hu v hv
          obtain ⟨huS,hui⟩ := Finset.mem_filter.mp hu
          obtain ⟨hvS,hvi⟩ := Finset.mem_filter.mp hv
          by_cases hri : r = i
          · subst r
            exact hui.trans hvi.symm
          · by_cases hrj : r = j
            · subst r
              apply uniqueOther (hrows j) (Finset.mem_image.mpr ⟨d,hd,rfl⟩)
                (Finset.mem_image.mpr ⟨u,huS,rfl⟩) (Finset.mem_image.mpr ⟨v,hvS,rfl⟩)
              · intro he
                exact hji (u.injective (he.trans (hj.trans hui.symm)))
              · intro he
                exact hji (v.injective (he.trans (hj.trans hvi.symm)))
            · exact hfixed r (fun hv => hr (Finset.mem_erase.mpr ⟨hrj,Finset.mem_erase.mpr ⟨hri,hv⟩⟩)) u huS v hvS
      have hsmallB : S.filter (fun σ => ¬ σ i = a i) = S.filter (fun σ => σ i = b i) := by
        ext σ
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨hσ,hn⟩
          exact ⟨hσ, uniqueOther (hrows i) (Finset.mem_image.mpr ⟨a,ha,rfl⟩)
            (Finset.mem_image.mpr ⟨σ,hσ,rfl⟩) (Finset.mem_image.mpr ⟨b,hb,rfl⟩) hn (Ne.symm hi)⟩
        · rintro ⟨hσ,he⟩
          exact ⟨hσ, fun h => hi (h.symm.trans he)⟩
      have hadd := Finset.card_filter_add_card_filter_not (s := S) (p := fun σ => σ i = a i)
      rw [hsmallB] at hadd
      let l := (S.filter (fun σ => σ i = a i)).card
      let r := (S.filter (fun σ => σ i = b i)).card
      have hsum : l + r = S.card := hadd
      have h₁ : l^2 ≤ 2^(k-2) := hbranch a b ha hb hi
      have h₂ : r^2 ≤ 2^(k-2) := hbranch b a hb ha (Ne.symm hi)
      have hs : (l+r)^2 ≤ 2*(l^2 + r^2) := by
        have h : ((l : ℤ)+(r : ℤ))^2 ≤ 2*((l : ℤ)^2 + (r : ℤ)^2) := by
          nlinarith [sq_nonneg ((l : ℤ) - (r : ℤ))]
        exact_mod_cast h
      calc
        S.card^2 = (l+r)^2 := by rw [hsum]
        _ ≤ 2*(l^2 + r^2) := hs
        _ ≤ 2^k := by
          conv_rhs => rw [show k = (k-2)+2 by omega, pow_add]
          omega

private theorem binaryPermanentTwo (n : ℕ) (A : Fin n → Fin n → ℕ)
    (hbin : ∀ i j, A i j = 0 ∨ A i j = 1)
    (hrows : ∀ i : Fin n, ∑ j : Fin n, A i j ≤ 2) :
    (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)) ^ 2 ≤ 2 ^ n := by
  classical
  let S := (Finset.univ : Finset (Equiv.Perm (Fin n))).filter (fun σ => ∀ i, A i (σ i) = 1)
  have hperm : (∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A i (σ i)) = S.card := by
    calc
      _ = ∑ σ : Equiv.Perm (Fin n), (if ∀ i, A i (σ i) = 1 then 1 else 0 : ℕ) := by
        apply Finset.sum_congr rfl
        intro σ _
        by_cases h : ∀ i, A i (σ i) = 1
        · rw [if_pos h, Finset.prod_eq_one (fun i _ => h i)]
        · rw [if_neg h]
          obtain ⟨i,hi⟩ := not_forall.mp h
          exact Finset.prod_eq_zero (Finset.mem_univ i) ((hbin i (σ i)).resolve_right hi)
      _ = S.card := by rw [Finset.sum_boole]; rfl
  rw [hperm]
  apply permChoices n Finset.univ S (Finset.card_fin _) _ (by simp)
  intro i
  have hsub : S.image (fun σ => σ i) ⊆ Finset.univ.filter (fun j => A i j = 1) := by
    intro j hj
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp hj
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hσ).2 i⟩
  apply (Finset.card_le_card hsub).trans
  calc
    _ = ∑ j : Fin n, (if A i j = 1 then 1 else 0 : ℕ) := by rw [Finset.sum_boole]; rfl
    _ = ∑ j, A i j := by
      apply Finset.sum_congr rfl
      intro j _
      rcases hbin i j with hh | hh <;> simp only [hh, zero_ne_one, ite_false, ite_true]
    _ ≤ 2 := hrows i

theorem target_bound : Bregman2regularPermanentBaseSqBound (2) := by
  refine ⟨zero_lt_two, ?_⟩
  intro n A hn hbin hrows
  exact_mod_cast binaryPermanentTwo n A hbin hrows

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

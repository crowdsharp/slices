import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

set_option maxHeartbeats 400000

/- CrowdSharp Structural Lemma Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Target:    CrowdSharp.Lemmas.lemma_b81_hamming_sphere_packing_spec : Prop (DO NOT MODIFY)
   Required Export:  theorem target_lemma : lemma_b81_hamming_sphere_packing_spec := ... inside `namespace CrowdSharp.Lemmas` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/lemmas/submit (JSON `slug`: `lemma-b81-hamming-sphere-packing`) OR PR to https://github.com/crowdsharp/slices under lemmas/lemma-b81-hamming-sphere-packing/ (exclude .lake/) -/



namespace CrowdSharp.Lemmas

/-- Hamming Sphere-Packing Upper Bound & Perfect Codes: Saturated precisely by Hamming, Binary Golay G₂₃, and Ternary Golay G₁₁. -/
noncomputable def lemma_b81_hamming_sphere_packing_spec : Prop :=
  ∀ (n t : ℕ) (C : Finset (Fin n → Bool)), (∀ u ∈ C, ∀ v ∈ C, u ≠ v → 2 * t + 1 ≤ (Finset.univ.filter (fun i => u i ≠ v i)).card) → C.card * (∑ i ∈ Finset.range (t + 1), Nat.choose n i) ≤ 2 ^ n

theorem target_lemma : lemma_b81_hamming_sphere_packing_spec := by
  classical
  intro n t C h
  let U : Finset (Fin n) := Finset.univ
  let balls := U.powerset.filter (fun s => s.card≤t)
  let flip (u : Fin n → Bool) (s : Finset (Fin n)) (i : Fin n) := if i∈s then !u i else u i
  have hdiff (u : Fin n → Bool) (s : Finset (Fin n)) :
      Finset.univ.filter (fun i => u i ≠ flip u s i)=s := by
    ext i
    by_cases hi : i∈s <;> cases hb : u i <;> simp [flip,hi,hb]
  have hflip (u : Fin n → Bool) (s : Finset (Fin n)) : hammingDist u (flip u s)=s.card :=
    congrArg Finset.card (hdiff u s)
  let f (p : (Fin n → Bool) × Finset (Fin n)) := flip p.1 p.2
  have hinj : Set.InjOn f ((C ×ˢ balls : Finset _) : Set _) := by
    rintro ⟨u,p⟩ hu ⟨v,q⟩ hv he
    obtain ⟨huC,hp⟩ := Finset.mem_product.mp hu
    obtain ⟨hvC,hq⟩ := Finset.mem_product.mp hv
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    change p.card≤t at hp'
    change q.card≤t at hq'
    change flip u p=flip v q at he
    have huv : u=v := by
      by_contra hn
      have hc := h u huC v hvC hn
      change 2*t+1 ≤ hammingDist u v at hc
      have hd := hammingDist_triangle u (flip u p) v
      rw [hflip,hammingDist_comm (flip u p) v,he,hflip] at hd
      omega
    subst v
    have hpq : p=q := by rw [← hdiff u p,← hdiff u q,he]
    exact congrArg (Prod.mk u) hpq
  have hc := ((C ×ˢ balls).image f).card_le_univ
  rw [Finset.card_image_of_injOn hinj,Finset.card_product,Fintype.card_fun,Fintype.card_fin,
    Fintype.card_bool] at hc
  have hb : balls.card = ∑ k ∈ Finset.range (t+1), Nat.choose n k := by
    have hh := Finset.sum_card_fiberwise_eq_card_filter U.powerset (Finset.range (t+1)) Finset.card
    simp only [Finset.mem_range,Nat.lt_succ_iff,← Finset.powersetCard_eq_filter,
      Finset.card_powersetCard,U,Finset.card_univ,Fintype.card_fin] at hh
    exact hh.symm
  rwa [hb] at hc

end CrowdSharp.Lemmas

set_option pp.fullNames true in
#print axioms CrowdSharp.Lemmas.target_lemma

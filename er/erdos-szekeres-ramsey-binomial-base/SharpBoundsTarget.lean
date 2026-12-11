import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.ErdosSzekeresRamseyBinomialBaseBound (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : ErdosSzekeresRamseyBinomialBaseBound (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 10 MB) OR PR to https://github.com/crowdsharp/slices under slices/er/erdos-szekeres-ramsey-binomial-base/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Interdisciplinary Open-Problem Frontier Constant — Erdős–Szekeres All-k Diagonal Ramsey Exponential Upper Base (R(k, k) ≤ C^k / 4 for All k ≥ 2) (`erdos-szekeres-ramsey-binomial-base`):
    All-k>=2 exponential base C in R(k, k) <= (1/4) * C^k. -/
def ErdosSzekeresRamseyBinomialBaseBound (C : ℝ) : Prop :=
  2 ≤ C ∧
  ∀ (k N : ℕ) (red : Fin N → Fin N → Bool),
    2 ≤ k → ((1 / 4 : ℝ) * (C ^ k)) ≤ (N : ℝ) →
    (∀ u : Fin N, red u u = false) →
    (∀ u v : Fin N, red u v = red v u) →
    (∃ S : Finset (Fin N), S.card = k ∧ ∀ u ∈ S, ∀ v ∈ S, u ≠ v → red u v = true) ∨
    (∃ T : Finset (Fin N), T.card = k ∧ ∀ u ∈ T, ∀ v ∈ T, u ≠ v → red u v = false)

private def monochromatic {V : Type} (red : V → V → Bool) (color : Bool)
    (s : Finset V) : Prop :=
  ∀ u ∈ s, ∀ v ∈ s, u ≠ v → red u v = color

private theorem insertMonochromatic {V : Type} [DecidableEq V] (red : V → V → Bool)
    (hsym : ∀ x y, red x y = red y x) {color : Bool} {s : Finset V} {z : V}
    (hs : monochromatic red color s) (hz : ∀ w ∈ s, red z w = color) :
    monochromatic red color (insert z s) := by
  intro u hu v hv huv
  rcases Finset.mem_insert.mp hu with huz | huS
  · rcases Finset.mem_insert.mp hv with hvz | hvS
    · exact False.elim (huv (huz.trans hvz.symm))
    · rw [huz]
      exact hz v hvS
  · rcases Finset.mem_insert.mp hv with hvz | hvS
    · rw [hvz, hsym u z]
      exact hz u huS
    · exact hs u huS v hvS huv

private theorem ramseyBinomial {V : Type} [DecidableEq V] (red : V → V → Bool)
    (hsym : ∀ x y, red x y = red y x) (a b : ℕ) (s : Finset V)
    (hlarge : (a + b).choose a ≤ s.card) :
    (∃ A : Finset V, A ⊆ s ∧ A.card = a + 1 ∧ monochromatic red true A) ∨
    (∃ B : Finset V, B ⊆ s ∧ B.card = b + 1 ∧ monochromatic red false B) := by
  classical
  have hsng (z : V) (color : Bool) : monochromatic red color ({z} : Finset V) := by
    intro u hu v hv huv
    exact False.elim (huv ((Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm))
  induction a generalizing b s with
  | zero =>
    simp only [Nat.zero_add, Nat.choose_zero_right] at hlarge
    obtain ⟨z, hz⟩ := Finset.one_le_card.mp hlarge
    exact Or.inl ⟨{z}, Finset.singleton_subset_iff.mpr hz, Finset.card_singleton _, hsng z true⟩
  | succ a ihA =>
    induction b generalizing s with
    | zero =>
      simp only [Nat.add_zero, Nat.choose_self] at hlarge
      obtain ⟨z, hz⟩ := Finset.one_le_card.mp hlarge
      exact Or.inr ⟨{z}, Finset.singleton_subset_iff.mpr hz, Finset.card_singleton _, hsng z false⟩
    | succ b ihB =>
      have hpos : 0 < ((a + 1) + (b + 1)).choose (a + 1) := Nat.choose_pos (by omega)
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (hpos.trans_le hlarge)
      let U := s.erase z
      let R := U.filter (fun w => red z w = true)
      let B := U.filter (fun w => ¬ red z w = true)
      have hsplit : R.card + B.card = U.card := Finset.card_filter_add_card_filter_not _
      have hsize : U.card = s.card - 1 := Finset.card_erase_of_mem hz
      have hPascal : ((a + 1) + (b + 1)).choose (a + 1) =
          (a + (b + 1)).choose a + ((a + 1) + b).choose (a + 1) := by
        rw [show (a + 1) + (b + 1) = (a + (b + 1)) + 1 by omega, Nat.choose_succ_succ',
          show a + (b + 1) = (a + 1) + b by omega]
      have hUs : U ⊆ s := Finset.erase_subset z s
      have hRU : R ⊆ U := Finset.filter_subset _ _
      have hBU : B ⊆ U := Finset.filter_subset _ _
      have hRz : z ∉ R := fun hm => Finset.notMem_erase z s (hRU hm)
      have hBz : z ∉ B := fun hm => Finset.notMem_erase z s (hBU hm)
      by_cases hr : (a + (b + 1)).choose a ≤ R.card
      · rcases ihA (b + 1) R hr with ⟨A, hAR, hcard, hcolor⟩ | ⟨T, hTR, hcard, hcolor⟩
        · have hzA : z ∉ A := fun h => hRz (hAR h)
          refine Or.inl ⟨insert z A, Finset.insert_subset_iff.mpr ⟨hz, hAR.trans (hRU.trans hUs)⟩,
            ?_, insertMonochromatic red hsym hcolor ?_⟩
          · rw [Finset.card_insert_of_notMem hzA, hcard]
          · intro w hw
            exact (Finset.mem_filter.mp (hAR hw)).2
        · exact Or.inr ⟨T, hTR.trans (hRU.trans hUs), hcard, hcolor⟩
      · have hb : ((a + 1) + b).choose (a + 1) ≤ B.card := by omega
        rcases ihB B hb with ⟨A, hAB, hcard, hcolor⟩ | ⟨T, hTB, hcard, hcolor⟩
        · exact Or.inl ⟨A, hAB.trans (hBU.trans hUs), hcard, hcolor⟩
        · have hzT : z ∉ T := fun h => hBz (hTB h)
          refine Or.inr ⟨insert z T, Finset.insert_subset_iff.mpr ⟨hz, hTB.trans (hBU.trans hUs)⟩,
            ?_, insertMonochromatic red hsym hcolor ?_⟩
          · rw [Finset.card_insert_of_notMem hzT, hcard]
          · intro w hw
            simpa using (Finset.mem_filter.mp (hTB hw)).2

theorem target_bound : ErdosSzekeresRamseyBinomialBaseBound (4) := by
  refine ⟨by norm_num, ?_⟩
  intro k N red hk hbound _ hsym
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, k = a + 1 :=
    ⟨k - 1, (Nat.sub_add_cancel (by omega)).symm⟩
  have hpow : ((1 / 4 : ℝ) * (4 : ℝ) ^ (a + 1)) = (2 : ℝ) ^ (a + a) := calc
    _ = (4 : ℝ) ^ a := by rw [pow_succ]; ring
    _ = _ := by rw [pow_add, ← mul_pow]; norm_num
  rw [hpow] at hbound
  have hboundN : (2 : ℕ) ^ (a + a) ≤ N := by exact_mod_cast hbound
  have hsize : (a + a).choose a ≤ (Finset.univ : Finset (Fin N)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Nat.choose_le_two_pow _ _).trans hboundN
  rcases ramseyBinomial red hsym a a Finset.univ hsize with ⟨A, _, hcard, hmono⟩ | ⟨B, _, hcard, hmono⟩
  · exact Or.inl ⟨A, hcard, hmono⟩
  · exact Or.inr ⟨B, hcard, hmono⟩

end SharpBounds

#print axioms SharpBounds.target_bound

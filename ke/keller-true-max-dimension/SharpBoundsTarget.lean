import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.VecNotation
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.NormNum

/- @donor: restricted-keller-parity-obstruction | A clique with both an opposite coordinate and a nonopposite difference cannot fill the binary parity cube. -/
section CrowdSharpDonor
namespace CrowdSharpKeller
open Finset

def parity {d : ℕ} (u : Fin d → Fin 4) : Fin d → Fin 2 :=
  fun i => ⟨(u i).val % 2, Nat.mod_lt _ (by decide)⟩

def Restricted {d : ℕ} (S : Finset (Fin d → Fin 4)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v →
    (∃ i : Fin d, (u i).val + 2 = (v i).val ∨ (v i).val + 2 = (u i).val) ∧
    (∃ j : Fin d, u j ≠ v j ∧ (u j).val + 2 ≠ (v j).val ∧ (v j).val + 2 ≠ (u j).val)

private theorem parity_injective {d : ℕ} {S : Finset (Fin d → Fin 4)} (h : Restricted S) :
    Set.InjOn parity (S : Set (Fin d → Fin 4)) := by
  intro u hu v hv hpar
  by_contra hne
  obtain ⟨i, hi, h₁, h₂⟩ := (h u hu v hv hne).2
  have hm := congrArg (fun a : Fin d → Fin 2 => (a i).val) hpar
  change (u i).val % 2 = (v i).val % 2 at hm
  have hne' : (u i).val ≠ (v i).val := fun e => hi (Fin.ext e)
  have hu4 := (u i).isLt
  have hv4 := (v i).isLt
  omega

theorem restricted_card_lt {d : ℕ} (hd : 0 < d) (S : Finset (Fin d → Fin 4))
    (h : Restricted S) : S.card < 2^d := by
  classical
  have hc : (S.image parity).card = S.card := card_image_of_injOn (parity_injective h)
  have hfull : (univ : Finset (Fin d → Fin 2)).card = 2^d := by
    simp only [card_univ, Fintype.card_pi_const, Fintype.card_fin]
  by_contra! hlarge
  have hsurj : S.image parity = univ := eq_of_subset_of_card_le (subset_univ _) (by
    rw [hc, hfull]
    exact hlarge)
  have hzero : (fun _ : Fin d => (0 : Fin 2)) ∈ S.image parity := by rw [hsurj]; exact mem_univ _
  have hone : (fun _ : Fin d => (1 : Fin 2)) ∈ S.image parity := by rw [hsurj]; exact mem_univ _
  obtain ⟨u, hu, hu0⟩ := mem_image.mp hzero
  obtain ⟨v, hv, hv1⟩ := mem_image.mp hone
  have hpar (i : Fin d) : (u i).val % 2 = 0 ∧ (v i).val % 2 = 1 := by
    exact ⟨congrArg (fun a : Fin d → Fin 2 => (a i).val) hu0,
      congrArg (fun a : Fin d → Fin 2 => (a i).val) hv1⟩
  have hne : u ≠ v := by
    intro he
    have hn := hpar ⟨0, hd⟩
    rw [he] at hn
    omega
  obtain ⟨i, hi | hi⟩ := (h u hu v hv hne).1
  · have hm := hpar i
    omega
  · have hm := hpar i
    omega

example : ({(![0, 0] : Fin 2 → Fin 4), ![2, 1]} : Finset (Fin 2 → Fin 4)).card < 2^2 :=
  restricted_card_lt (by decide) _ (by unfold Restricted; decide +kernel)

end CrowdSharpKeller
end CrowdSharpDonor
/- @end_donor -/

set_option maxHeartbeats 400000

/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_pred (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_pred (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under slices/ke/keller-true-max-dimension/ (exclude .lake/) -/


open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Landmark Constant — Largest Dimension d Where Keller's Cube-Tiling Conjecture Holds (d = C = 7) (`keller-true-max-dimension`):
    Largest dimension d = 7 in which every unit-cube tiling of ℝ^d forces two face-sharing cubes. -/
def target_pred (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ C →
    ∀ S : Finset (Fin d → Fin 4),
      (∀ u ∈ S, ∀ v ∈ S, u ≠ v →
        (∃ i : Fin d, (u i).val + 2 = (v i).val ∨ (v i).val + 2 = (u i).val) ∧
        (∃ j : Fin d, u j ≠ v j ∧ (u j).val + 2 ≠ (v j).val ∧ (v j).val + 2 ≠ (u j).val)) →
      S.card < 2 ^ d

theorem target_bound : target_pred (7) := by
  unfold target_pred
  refine ⟨by norm_num, fun d hd _ S h => ?_⟩
  exact CrowdSharpKeller.restricted_card_lt (by omega) S h

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

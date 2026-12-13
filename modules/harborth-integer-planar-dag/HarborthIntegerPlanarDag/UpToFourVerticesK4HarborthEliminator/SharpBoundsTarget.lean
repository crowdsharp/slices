import HarborthIntegerPlanarDag.Specs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

namespace HarborthIntegerPlanarDag.UpToFourVerticesK4HarborthEliminator

open HarborthIntegerPlanarDag.Specs

def coordinates : Fin 4 → Fin 2 → ℝ :=
  ![![0, 0], ![16, 0], ![8, 15], ![8, 6]]

def lengths : Fin 4 → Fin 4 → ℕ :=
  ![![0, 16, 17, 10], ![16, 0, 17, 10], ![17, 17, 0, 9], ![10, 10, 9, 0]]

private theorem coordinates_injective : Function.Injective coordinates := by
  intro u v huv
  have h₀ := congrFun huv 0
  have h₁ := congrFun huv 1
  fin_cases u <;> fin_cases v <;>
    norm_num [coordinates] at h₀ <;> norm_num [coordinates] at h₁ <;> rfl

private theorem segments {a b c d : Fin 4} (hab : a < b) (hcd : c < d)
    (hne : (a, b) ≠ (c, d)) :
    SegProperDisjoint (coordinates a) (coordinates b) (coordinates c) (coordinates d) := by
  intro s t hs hs' ht ht' h₀ h₁
  simp only [coordinates_injective.eq_iff]
  fin_cases a <;> fin_cases b <;> norm_num [Fin.lt_def] at hab <;>
    fin_cases c <;> fin_cases d <;> norm_num [Fin.lt_def] at hcd <;>
    norm_num [Prod.mk.injEq] at hne <;> norm_num [coordinates] at h₀ <;>
    norm_num [coordinates] at h₁ <;> norm_num <;>
    first | (constructor <;> linarith) | linarith

private theorem vertex_off_edge {u v w : Fin 4} (huv : u < v) (hwu : w ≠ u) (hwv : w ≠ v)
    (s : ℝ) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    ¬ (s * coordinates u 0 + (1 - s) * coordinates v 0 = coordinates w 0 ∧
      s * coordinates u 1 + (1 - s) * coordinates v 1 = coordinates w 1) := by
  rintro ⟨h₀, h₁⟩
  fin_cases u <;> fin_cases v <;> norm_num [Fin.lt_def] at huv <;>
    fin_cases w <;> norm_num at hwu <;> norm_num at hwv <;>
    norm_num [coordinates] at h₀ <;> norm_num [coordinates] at h₁ <;> linarith

theorem k4_lengths {a b : Fin 4} (hne : a ≠ b) :
    1 ≤ lengths a b ∧ (lengths a b : ℝ) ≤ 17 ∧
      (coordinates a 0 - coordinates b 0) ^ 2 +
        (coordinates a 1 - coordinates b 1) ^ 2 = (lengths a b : ℝ) ^ 2 := by
  fin_cases a <;> fin_cases b <;> norm_num at hne <;> norm_num [coordinates, lengths]

theorem k4_drawing : IsFaryDrawing (fun u v : Fin 4 => decide (u ≠ v)) coordinates :=
  ⟨coordinates_injective, fun _ _ _ _ a b c _ _ => segments a b c,
    fun _ _ _ a b c _ => vertex_off_edge a b c⟩

theorem n_le4_k4_harborth_ok : UpToFourVerticesK4HarborthEliminatorSpec := by
  intro n adj hn hdiag _ _
  let f : Fin n → Fin 4 := Fin.castLE hn
  have hf : Function.Injective f := Fin.castLE_injective hn
  have order {u v : Fin n} (h : u < v) : f u < f v := h
  refine ⟨fun u => coordinates (f u), fun u v => lengths (f u) (f v), ⟨?_, ?_, ?_⟩, ?_⟩
  · exact coordinates_injective.comp hf
  · intro a b c d hab hcd hne _ _
    apply segments (order hab) (order hcd)
    intro hp
    exact hne (Prod.ext (hf (congrArg Prod.fst hp)) (hf (congrArg Prod.snd hp)))
  · intro u v w huv hwu hwv _
    exact vertex_off_edge (order huv) (fun h => hwu (hf h)) (fun h => hwv (hf h))
  · intro u v huv
    have hne : f u ≠ f v := by
      intro h
      have he := hf h
      subst v
      rw [hdiag] at huv
      contradiction
    have h := k4_lengths hne
    exact ⟨h.1, h.2.2⟩

#print axioms n_le4_k4_harborth_ok

end HarborthIntegerPlanarDag.UpToFourVerticesK4HarborthEliminator

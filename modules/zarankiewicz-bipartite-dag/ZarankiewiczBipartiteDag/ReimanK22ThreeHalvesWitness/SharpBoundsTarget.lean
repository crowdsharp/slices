import ZarankiewiczBipartiteDag.Specs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.Sqrt
import Mathlib.NumberTheory.Bertrand
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Basic

namespace ZarankiewiczBipartiteDag.ReimanK22ThreeHalvesWitness

open Specs

private theorem not_rectangle {F : Type*} [Field F] {l₁ l₂ u₁ u₂ : F × F}
    (hl : l₁ ≠ l₂) (hu : u₁ ≠ u₂)
    (h₁₁ : u₁.2 = l₁.1 * u₁.1 + l₁.2) (h₁₂ : u₂.2 = l₁.1 * u₂.1 + l₁.2)
    (h₂₁ : u₁.2 = l₂.1 * u₁.1 + l₂.2) (h₂₂ : u₂.2 = l₂.1 * u₂.1 + l₂.2) :
    False := by
  have hmul : (l₁.1 - l₂.1) * (u₁.1 - u₂.1) = 0 := by
    linear_combination h₂₁ - h₁₁ + h₁₂ - h₂₂
  rcases mul_eq_zero.mp hmul with h | h
  · have hfst := sub_eq_zero.mp h
    have hsnd := h₁₁.symm.trans h₂₁
    rw [hfst] at hsnd
    exact hl (Prod.ext hfst (add_left_cancel hsnd))
  · have hfst := sub_eq_zero.mp h
    exact hu (Prod.ext hfst (by rw [h₁₁, h₁₂, hfst]))

private theorem affine_matrix {p n : ℕ} (hp : p.Prime) (hpn : p ^ 2 ≤ n) :
    ∃ M : Fin n → Fin n → Bool, IsKssFreeMatrix n 2 M ∧
      p ^ 3 ≤ (Finset.univ.filter (fun u : Fin n × Fin n => M u.1 u.2 = true)).card := by
  classical
  let _ : Fact p.Prime := ⟨hp⟩
  have hcard : Fintype.card (ZMod p × ZMod p) ≤ Fintype.card (Fin n) := by
    simpa only [Fintype.card_prod, Fintype.card_fin, ZMod.card, pow_two] using hpn
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let M (i j : Fin n) : Bool := decide (∃ (l u : ZMod p × ZMod p),
      e l = i ∧ e u = j ∧ u.2 = l.1 * u.1 + l.2)
  have hM (i j : Fin n) : M i j = true ↔ ∃ (l u : ZMod p × ZMod p),
      e l = i ∧ e u = j ∧ u.2 = l.1 * u.1 + l.2 := by simp only [M, decide_eq_true_eq]
  have hEu (l u : ZMod p × ZMod p) : M (e l) (e u) = true ↔ u.2 = l.1 * u.1 + l.2 := by
    constructor
    · intro h
      obtain ⟨l', u', hl, hu, he⟩ := (hM _ _).mp h
      simpa only [e.injective hl, e.injective hu] using he
    · exact fun h => (hM _ _).mpr ⟨l, u, rfl, rfl, h⟩
  refine ⟨M, ?_, ?_⟩
  · rintro ⟨A, B, hA, hB, hab⟩
    obtain ⟨i₁, i₂, hi₁, hi₂, hni⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < A.card)
    obtain ⟨j₁, j₂, hj₁, hj₂, hnj⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < B.card)
    obtain ⟨l₁, u₁, rfl, rfl, h₁₁⟩ := (hM _ _).mp (hab _ hi₁ _ hj₁)
    obtain ⟨l₂, u₂, rfl, rfl, h₂₂⟩ := (hM _ _).mp (hab _ hi₂ _ hj₂)
    exact not_rectangle (fun h => hni (congrArg e h)) (fun h => hnj (congrArg e h))
      h₁₁ ((hEu _ _).mp (hab _ hi₁ _ hj₂)) ((hEu _ _).mp (hab _ hi₂ _ hj₁)) h₂₂
  · let E := Finset.univ.filter (fun u : Fin n × Fin n => M u.1 u.2 = true)
    let edge (w : (ZMod p × ZMod p) × ZMod p) : E :=
      ⟨(e w.1, e (w.2, w.1.1 * w.2 + w.1.2)),
       Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hEu _ _).mpr rfl⟩⟩
    have hinj : Function.Injective edge := by
      intro w z h
      have hpair := congrArg Subtype.val h
      have hl : w.1 = z.1 := e.injective (congrArg Prod.fst hpair)
      have hu := e.injective (congrArg Prod.snd hpair)
      exact Prod.ext hl (congrArg Prod.fst hu)
    have hE := Fintype.card_le_of_injective edge hinj
    simpa only [Fintype.card_prod, ZMod.card, Fintype.card_coe, pow_succ, pow_zero, one_mul, E]
      using hE

private theorem power_upper {x t : ℝ} (hx : 0 < x) (ht : 0 ≤ t) (h : x ≤ t ^ 2) :
    x ^ ((2 : ℝ) - 1 / 2) ≤ t ^ 3 := by
  rw [show (2 : ℝ) - 1 / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add hx, Real.rpow_one,
    ← Real.sqrt_eq_rpow]
  calc
    x * Real.sqrt x ≤ t ^ 2 * t :=
      mul_le_mul h ((Real.sqrt_le_left ht).mpr h) (Real.sqrt_nonneg x) (sq_nonneg _)
    _ = t ^ 3 := by ring

theorem reiman_k22_zarankiewicz_ok : ReimanK22ThreeHalvesWitnessSpec := by
  refine ⟨(1 / 8 : ℝ), by norm_num, ?_⟩
  intro n hn
  have hpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  by_cases hlarge : 4 ≤ n
  · let m := n.sqrt / 2
    have hs : 2 ≤ n.sqrt := Nat.le_sqrt.mpr (by omega : 2 * 2 ≤ n)
    obtain ⟨p, hp, hmp, hp₂⟩ := Nat.exists_prime_lt_and_le_two_mul m (by dsimp [m]; omega)
    have hps : p ≤ n.sqrt := by dsimp [m] at hp₂; omega
    have hsp : n.sqrt + 1 ≤ 2 * p := by dsimp [m] at hmp; omega
    have hpn := (Nat.pow_le_pow_left hps 2).trans (Nat.sqrt_le' n)
    have hN : n ≤ (2 * p) ^ 2 :=
      (Nat.lt_succ_sqrt' n).le.trans (Nat.pow_le_pow_left hsp 2)
    obtain ⟨M, hfree, hcount⟩ := affine_matrix hp hpn
    have hpR : 0 ≤ (p : ℝ) := Nat.cast_nonneg _
    have hNR : (n : ℝ) ≤ (2 * (p : ℝ)) ^ 2 := by exact_mod_cast hN
    have hb := power_upper hpos (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpR) hNR
    refine ⟨M, hfree, ?_⟩
    calc
      (1 / 8 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / 2) ≤ (p : ℝ) ^ 3 := by linarith only [hb]
      _ ≤ _ := by exact_mod_cast hcount
  · let z : Fin n := ⟨0, by omega⟩
    let M (i j : Fin n) : Bool := decide (i = z ∧ j = z)
    refine ⟨M, ?_, ?_⟩
    · rintro ⟨A, B, hA, hB, hab⟩
      obtain ⟨i₁, i₂, hi₁, hi₂, hne⟩ := Finset.one_lt_card_iff.mp (by omega : 1 < A.card)
      obtain ⟨j, hj⟩ := Finset.card_pos.mp (by omega : 0 < B.card)
      have h₁ := of_decide_eq_true (hab i₁ hi₁ j hj)
      have h₂ := of_decide_eq_true (hab i₂ hi₂ j hj)
      exact hne (h₁.1.trans h₂.1.symm)
    · have hsmall : (n : ℝ) ≤ (2 : ℝ) ^ 2 := by
        norm_num
        exact_mod_cast (show n ≤ 4 by omega)
      have hb := power_upper hpos (by norm_num : (0 : ℝ) ≤ 2) hsmall
      have hmem : (z, z) ∈ Finset.univ.filter (fun u : Fin n × Fin n => M u.1 u.2 = true) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [M]⟩
      calc
        (1 / 8 : ℝ) * (n : ℝ) ^ ((2 : ℝ) - 1 / 2) ≤ 1 := by norm_num at hb; linarith only [hb]
        _ ≤ _ := by exact_mod_cast (Finset.card_pos.mpr ⟨_, hmem⟩)

#print axioms reiman_k22_zarankiewicz_ok

end ZarankiewiczBipartiteDag.ReimanK22ThreeHalvesWitness

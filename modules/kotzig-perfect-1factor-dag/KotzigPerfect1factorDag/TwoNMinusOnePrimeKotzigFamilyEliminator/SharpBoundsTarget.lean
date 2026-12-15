import KotzigPerfect1factorDag.Specs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Option
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace KotzigPerfect1factorDag.TwoNMinusOnePrimeKotzigFamilyEliminator

open KotzigPerfect1factorDag.Specs

private def starter {F : Type} [Field F] [DecidableEq F] (c : F) : Option F → Option F
  | none => some c
  | some x => if x = c then none else some (2 * c - x)

private theorem starter_involutive {F : Type} [Field F] [DecidableEq F] (c : F) :
    Function.Involutive (starter c) := by
  intro x
  cases x with
  | none => simp [starter]
  | some x =>
    by_cases h : x = c
    · simp [starter, h]
    · have h' : 2 * c - x ≠ c := by
        intro he
        apply h
        linear_combination -he
      simp only [starter, if_neg h, if_neg h', Option.some.injEq]
      ring

private theorem starter_fixed_free {F : Type} [Field F] [DecidableEq F] (h₂ : (2 : F) ≠ 0)
    (c : F) (x : Option F) : starter c x ≠ x := by
  cases x with
  | none => simp [starter]
  | some x =>
    by_cases h : x = c
    · simp [starter, h]
    · intro he
      have hedge : 2 * c - x = x := by simpa only [starter, if_neg h, Option.some.injEq] using he
      have hz : 2 * (c - x) = 0 := by linear_combination hedge
      exact h (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h₂)).symm

private theorem single_color {F : Type} [Field F] [DecidableEq F] (h₂ : (2 : F) ≠ 0)
    {u v : Option F} (hne : u ≠ v) : ∃! c : F, starter c u = v := by
  cases u with
  | none =>
    cases v with
    | none => exact False.elim (hne rfl)
    | some y => exact ⟨y, rfl, fun c hc => Option.some.inj hc⟩
  | some x =>
    cases v with
    | none =>
      refine ⟨x, by simp [starter], fun c hc => ?_⟩
      by_cases h : x = c
      · exact h.symm
      · simp [starter, h] at hc
    | some y =>
      have hxy : x ≠ y := fun he => hne (congrArg some he)
      let c := (x + y) / 2
      have hc : 2 * c = x + y := by
        dsimp [c]
        rw [mul_div_cancel₀ _ h₂]
      have hxc : x ≠ c := by
        intro he
        apply hxy
        rw [← he] at hc
        linear_combination hc
      refine ⟨c, ?_, ?_⟩
      · simp only [starter, if_neg hxc, Option.some.injEq]
        linear_combination hc
      · intro b hb
        by_cases h : x = b
        · simp [starter, h] at hb
        · simp only [starter, if_neg h, Option.some.injEq] at hb
          apply mul_left_cancel₀ h₂
          linear_combination hb - hc

private theorem connected {p : ℕ} [Fact (Nat.Prime p)] (h₂ : (2 : ZMod p) ≠ 0)
    {a b : ZMod p} (hab : a ≠ b) (u v : Option (ZMod p)) :
    Relation.ReflTransGen (fun x y => starter a x = y ∨ starter b x = y) u v := by
  let R (x y : Option (ZMod p)) := starter a x = y ∨ starter b x = y
  let d : ZMod p := 2 * (a - b)
  have hd : d ≠ 0 := mul_ne_zero h₂ (sub_ne_zero.mpr hab)
  have shift (x : ZMod p) : Relation.ReflTransGen R (some x) (some (x + d)) := by
    by_cases h : x = b
    · subst x
      apply Relation.ReflTransGen.single
      left
      simp only [starter, if_neg hab.symm, Option.some.injEq, d]
      ring
    · by_cases hy : 2 * b - x = a
      · apply Relation.ReflTransGen.single
        right
        simp only [starter, if_neg h, Option.some.injEq, d]
        linear_combination 2 * hy
      · refine (Relation.ReflTransGen.single
          (show R (some x) (some (2 * b - x)) from Or.inr (by simp [starter, h]))).tail ?_
        left
        simp only [starter, if_neg hy, Option.some.injEq, d]
        ring
  have iterate (x : ZMod p) (k : ℕ) :
      Relation.ReflTransGen R (some x) (some (x + ((k : ℕ) : ZMod p) * d)) := by
    induction k with
    | zero => simp [Relation.ReflTransGen.refl]
    | succ k ih =>
      convert ih.trans (shift (x + (k : ZMod p) * d)) using 2
      rw [Nat.cast_succ]
      ring
  have finite_path (x y : ZMod p) : Relation.ReflTransGen R (some x) (some y) := by
    let z := (y - x) / d
    have h := iterate x z.val
    rw [ZMod.natCast_zmod_val] at h
    have hz : x + z * d = y := by rw [show z = (y - x) / d from rfl, div_mul_cancel₀ _ hd]; ring
    rwa [hz] at h
  change Relation.ReflTransGen R u v
  cases u with
  | none =>
    cases v with
    | none => exact .refl
    | some y => exact (Relation.ReflTransGen.single
        (show R none (some a) from Or.inl rfl)).trans (finite_path a y)
  | some x =>
    cases v with
    | none => exact (finite_path x a).tail (Or.inl (by simp [starter]))
    | some y => exact finite_path x y

theorem two_n_minus1_prime_p1f_ok : TwoNMinusOnePrimeKotzigFamilyEliminatorSpec := by
  classical
  intro n hn hp
  let p := 2 * n - 1
  letI : Fact (Nat.Prime p) := ⟨hp⟩
  have hp₂ : 2 < p := by dsimp [p]; omega
  have h₂ : (2 : ZMod p) ≠ 0 := by
    intro h
    have hh : (↑(2 : ℕ) : ZMod p) = 0 := by simpa using h
    have dvd := (ZMod.natCast_eq_zero_iff 2 p).mp hh
    exact (not_le.mpr hp₂) (Nat.le_of_dvd (by decide) dvd)
  let colors : Fin (2 * n - 1) ≃ ZMod p :=
    (Fintype.equivFinOfCardEq (ZMod.card p)).symm
  let vertices : Fin (2 * n) ≃ Option (ZMod p) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_option, ZMod.card]; dsimp [p]; omega)).symm
  let σ (c : Fin (2 * n - 1)) : Equiv.Perm (Fin (2 * n)) :=
    vertices.trans ((Function.Involutive.toPerm _ (starter_involutive (colors c))).trans vertices.symm)
  have action (c : Fin (2 * n - 1)) (u : Fin (2 * n)) :
      vertices (σ c u) = starter (colors c) (vertices u) := by simp [σ]
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro c u
    constructor
    · intro h
      exact starter_fixed_free h₂ (colors c) (vertices u) ((action c u).symm.trans (congrArg vertices h))
    · apply vertices.injective
      rw [action, action]
      exact starter_involutive _ _
  · intro u v huv
    obtain ⟨c, hc, hu⟩ := single_color h₂ (fun h => huv (vertices.injective h))
    refine ⟨colors.symm c, vertices.injective (by rw [action, Equiv.apply_symm_apply, hc]), ?_⟩
    intro c' hc'
    apply colors.injective
    rw [Equiv.apply_symm_apply]
    exact hu _ ((action c' u).symm.trans (congrArg vertices hc'))
  · intro a b hab u v
    have h := connected h₂ (fun he => hab (colors.injective he)) (vertices u) (vertices v)
    have lift_edge {x y : Option (ZMod p)}
        (he : starter (colors a) x = y ∨ starter (colors b) x = y) :
        σ a (vertices.symm x) = vertices.symm y ∨ σ b (vertices.symm x) = vertices.symm y := by
      rcases he with h | h
      · left
        apply vertices.injective
        simpa only [action, Equiv.apply_symm_apply] using h
      · right
        apply vertices.injective
        simpa only [action, Equiv.apply_symm_apply] using h
    have lifted : Relation.ReflTransGen (fun x y => σ a x = y ∨ σ b x = y)
        (vertices.symm (vertices u)) (vertices.symm (vertices v)) :=
      h.lift vertices.symm (fun _ _ he => lift_edge he)
    simpa only [Equiv.symm_apply_apply] using lifted

#print axioms two_n_minus1_prime_p1f_ok

end KotzigPerfect1factorDag.TwoNMinusOnePrimeKotzigFamilyEliminator

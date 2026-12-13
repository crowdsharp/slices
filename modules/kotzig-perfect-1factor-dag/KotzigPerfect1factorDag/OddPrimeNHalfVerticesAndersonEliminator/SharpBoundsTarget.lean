import KotzigPerfect1factorDag.Specs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace KotzigPerfect1factorDag.OddPrimeNHalfVerticesAndersonEliminator

open KotzigPerfect1factorDag.Specs

private abbrev Color (F : Type) [Zero F] := F ⊕ {d : F // d ≠ 0}

private def within {F : Type} [Field F] [DecidableEq F] (c : F)
    (v : Bool × F) : Bool × F :=
  if v.2 = c then (!v.1, v.2) else (v.1, 2 * c - v.2)

private def between {F : Type} [Field F] (d : F) (v : Bool × F) : Bool × F :=
  (!v.1, if v.1 then v.2 - d else v.2 + d)

private def matching {F : Type} [Field F] [DecidableEq F] :
    Color F → Bool × F → Bool × F
  | .inl c => within c
  | .inr d => between d.val

private theorem matching_involutive {F : Type} [Field F] [DecidableEq F] (s : Color F) :
    Function.Involutive (matching s) := by
  rintro ⟨b, x⟩
  cases s with
  | inl c =>
    by_cases hx : x = c
    · simp [matching, within, hx]
    · have h' : 2 * c - x ≠ c := fun he => hx (by linear_combination -he)
      simp [matching, within, hx, h']
  | inr d => cases b <;> simp [matching, between]

private theorem matching_no_fixed {F : Type} [Field F] [DecidableEq F] (h₂ : (2 : F) ≠ 0)
    (s : Color F) (v : Bool × F) : matching s v ≠ v := by
  rcases v with ⟨b, x⟩
  cases s with
  | inr d => cases b <;> simp [matching, between]
  | inl c =>
    by_cases hx : x = c
    · cases b <;> simp [matching, within, hx]
    · intro h
      have he : 2 * c - x = x := by
        simpa [matching, within, hx] using congrArg Prod.snd h
      have hz : 2 * (c - x) = 0 := by linear_combination he
      exact hx (sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left h₂)).symm

private theorem exactly_one_color {F : Type} [Field F] [DecidableEq F] (h₂ : (2 : F) ≠ 0)
    {v w : Bool × F} (hne : v ≠ w) : ∃! s : Color F, matching s v = w := by
  obtain ⟨b, x⟩ := v
  obtain ⟨e, y⟩ := w
  by_cases hbe : b = e
  · subst e
    have hxy : x ≠ y := fun h => hne (Prod.ext rfl h)
    let c := (x + y) / 2
    have hc : 2 * c = x + y := by dsimp [c]; rw [mul_div_cancel₀ _ h₂]
    have hxc : x ≠ c := by
      intro he
      apply hxy
      rw [← he] at hc
      linear_combination hc
    refine ⟨.inl c, ?_, ?_⟩
    · simp [matching, within, hxc]
      linear_combination hc
    · intro s hs
      cases s with
      | inl a =>
        by_cases hxa : x = a
        · cases b <;> simp [matching, within, hxa] at hs
        · have he : 2 * a - x = y := by simpa [matching, within, hxa] using congrArg Prod.snd hs
          congr 1
          apply mul_left_cancel₀ h₂
          linear_combination he - hc
      | inr d => cases b <;> simp [matching, between] at hs
  · have he : e = !b := by cases e <;> cases b <;> simp_all
    subst e
    by_cases hxy : x = y
    · subst y
      refine ⟨.inl x, by simp [matching, within], ?_⟩
      intro s hs
      cases s with
      | inl a =>
        by_cases hxa : x = a
        · simp [hxa]
        · cases b <;> simp [matching, within, hxa] at hs
      | inr d =>
        have heq := congrArg Prod.snd hs
        cases b <;> simp [matching, between] at heq
        all_goals
          have hd : d.val = 0 := by linear_combination heq
          exact False.elim (d.property hd)
    · let d : F := if b then x - y else y - x
      have hd : d ≠ 0 := by
        have hyx : y ≠ x := fun he => hxy he.symm
        cases b <;> simp [d, sub_eq_zero, hxy, hyx]
      refine ⟨.inr ⟨d, hd⟩, ?_, ?_⟩
      · cases b <;> simp [matching, between, d] <;> ring
      · intro s hs
        cases s with
        | inl a =>
          by_cases hxa : x = a
          · subst a
            exact False.elim (hxy (by simpa [matching, within] using hs))
          · cases b <;> simp [matching, within, hxa] at hs
        | inr g =>
          have hval := congrArg Prod.snd hs
          congr 1
          apply Subtype.ext
          cases b <;> simp [matching, between, d] at hval ⊢
          · linear_combination hval
          · linear_combination -hval

private abbrev Moves {F : Type} [Field F] [DecidableEq F] (a b : Color F)
    (u v : Bool × F) : Prop := matching a u = v ∨ matching b u = v

private theorem reverse_moves {F : Type} [Field F] [DecidableEq F] (a b : Color F) :
    Std.Symm (Moves a b) := by
  constructor
  intro u v h
  rcases h with he | he
  · exact Or.inl (he ▸ matching_involutive a u)
  · exact Or.inr (he ▸ matching_involutive b u)

private theorem translate_all {p : ℕ} [Fact (Nat.Prime p)] {R : (Bool × ZMod p) → _ → Prop}
    {d : ZMod p} (hd : d ≠ 0) (b : Bool)
    (step : ∀ x, Relation.ReflTransGen R (b, x) (b, x + d)) (x y : ZMod p) :
    Relation.ReflTransGen R (b, x) (b, y) := by
  have iterate (k : ℕ) : Relation.ReflTransGen R (b, x) (b, x + (k : ZMod p) * d) := by
    induction k with
    | zero => simpa using (Relation.ReflTransGen.refl : Relation.ReflTransGen R (b, x) (b, x))
    | succ k ih =>
      convert ih.trans (step (x + (k : ZMod p) * d)) using 2
      rw [Nat.cast_succ]
      ring
  let z := (y - x) / d
  have h := iterate z.val
  rw [ZMod.natCast_zmod_val] at h
  have hz : x + z * d = y := by
    rw [show z = (y - x) / d from rfl, div_mul_cancel₀ _ hd]
    ring
  rwa [hz] at h

private theorem connected_within_within {p : ℕ} [Fact (Nat.Prime p)] (h₂ : (2 : ZMod p) ≠ 0)
    {a b : ZMod p} (hab : a ≠ b) (u v : Bool × ZMod p) :
    Relation.ReflTransGen (Moves (.inl a) (.inl b)) u v := by
  have shift (layer : Bool) (x : ZMod p) :
      Relation.ReflTransGen (Moves (.inl a) (.inl b)) (layer, x) (layer, x + 2 * (a - b)) := by
    by_cases h : x = b
    · subst x
      apply Relation.ReflTransGen.single
      left
      simp [matching, within, hab.symm]
      ring
    · by_cases he : 2 * b - x = a
      · apply Relation.ReflTransGen.single
        right
        simp [matching, within, h]
        linear_combination 2 * he
      · refine (Relation.ReflTransGen.single
          (show Moves (.inl a) (.inl b) (layer, x) (layer, 2 * b - x) from
            Or.inr (by simp [matching, within, h]))).tail ?_
        left
        simp [matching, within, he]
        ring
  have hz : 2 * (a - b) ≠ 0 := mul_ne_zero h₂ (sub_ne_zero.mpr hab)
  obtain ⟨l, x⟩ := u
  obtain ⟨m, y⟩ := v
  have first := translate_all hz l (shift l) x a
  have last := translate_all hz m (shift m) a y
  by_cases h : l = m
  · exact first.trans (by simpa only [← h] using last)
  · have h' : (!l) = m := by cases l <;> cases m <;> simp_all
    exact (first.tail (Or.inl (by simp [matching, within, h']))).trans last

private theorem connected_between_between {p : ℕ} [Fact (Nat.Prime p)]
    {a b : {d : ZMod p // d ≠ 0}} (hab : a ≠ b) (u v : Bool × ZMod p) :
    Relation.ReflTransGen (Moves (.inr a) (.inr b)) u v := by
  have hd : a.val - b.val ≠ 0 := sub_ne_zero.mpr (fun h => hab (Subtype.ext h))
  have shift (x : ZMod p) : Relation.ReflTransGen (Moves (.inr a) (.inr b))
      (false, x) (false, x + (a.val - b.val)) := by
    refine (Relation.ReflTransGen.single
      (show Moves (.inr a) (.inr b) (false, x) (true, x + a.val) from Or.inl rfl)).tail ?_
    right
    simp [matching, between]
    ring
  let root : Bool × ZMod p := (false, 0)
  have from_root (w : Bool × ZMod p) : Relation.ReflTransGen (Moves (.inr a) (.inr b)) root w := by
    rcases w with ⟨layer, x⟩
    cases layer
    · exact translate_all hd false shift 0 x
    · refine (translate_all hd false shift 0 (x - a.val)).tail (Or.inl ?_)
      simp [matching, between]
  letI := reverse_moves (Sum.inr a) (Sum.inr b)
  exact (symm (from_root u)).trans (from_root v)

private theorem connected_mixed {p : ℕ} [Fact (Nat.Prime p)] (hp₂ : 2 < p)
    (h₂ : (2 : ZMod p) ≠ 0) (c : ZMod p) (d : {d : ZMod p // d ≠ 0})
    (u v : Bool × ZMod p) : Relation.ReflTransGen (Moves (.inl c) (.inr d)) u v := by
  let Δ : ZMod p := 2 * d.val
  have hΔ : Δ ≠ 0 := mul_ne_zero h₂ d.property
  have shift (x : ZMod p) (hx : x ≠ c - d.val) :
      Relation.ReflTransGen (Moves (.inl c) (.inr d)) (false, x) (false, x + Δ) := by
    have hc : x + d.val ≠ c := fun h => hx (by linear_combination h)
    have h₁ : Relation.ReflTransGen (Moves (.inl c) (.inr d)) (false, x) (true, x + d.val) :=
      .single (Or.inr rfl)
    have h₂' : Moves (.inl c) (.inr d) (true, x + d.val) (true, 2 * c - (x + d.val)) :=
      Or.inl (by simp [matching, within, hc])
    have h₃ : Relation.ReflTransGen (Moves (.inl c) (.inr d)) (false, x)
        (false, 2 * c - (x + d.val) - d.val) :=
      (h₁.tail h₂').tail (Or.inr rfl)
    by_cases he : 2 * c - (x + d.val) - d.val = c
    · convert h₃ using 2
      dsimp [Δ]
      linear_combination -2 * he
    · refine h₃.tail (Or.inl ?_)
      simp [matching, within, he, Δ]
      ring
  let root : Bool × ZMod p := (false, c + d.val)
  have iterate (k : ℕ) (hk : k < p) :
      Relation.ReflTransGen (Moves (.inl c) (.inr d)) root (false, c + d.val + (k : ZMod p) * Δ) := by
    induction k with
    | zero => simpa [root] using (Relation.ReflTransGen.refl :
        Relation.ReflTransGen (Moves (.inl c) (.inr d)) root root)
    | succ k ih =>
      have hk0 : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro he
        exact (not_le.mpr hk) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp he))
      have hx : c + d.val + (k : ZMod p) * Δ ≠ c - d.val := by
        intro he
        have hz : ((k + 1 : ℕ) : ZMod p) * Δ = 0 := by
          rw [Nat.cast_succ]
          dsimp [Δ] at *
          linear_combination he
        exact (mul_ne_zero hk0 hΔ) hz
      convert (ih (by omega)).trans (shift _ hx) using 2
      rw [Nat.cast_succ]
      ring
  have top (x : ZMod p) : Relation.ReflTransGen (Moves (.inl c) (.inr d)) root (false, x) := by
    let z := (x - (c + d.val)) / Δ
    have h := iterate z.val (ZMod.val_lt z)
    rw [ZMod.natCast_zmod_val] at h
    have hz : c + d.val + z * Δ = x := by
      rw [show z = (x - (c + d.val)) / Δ from rfl, div_mul_cancel₀ _ hΔ]
      ring
    rwa [hz] at h
  have from_root (w : Bool × ZMod p) : Relation.ReflTransGen (Moves (.inl c) (.inr d)) root w := by
    rcases w with ⟨layer, x⟩
    cases layer
    · exact top x
    · exact (top (x - d.val)).tail (Or.inr (by simp [matching, between]))
  letI := reverse_moves (Sum.inl c) (Sum.inr d)
  exact (symm (from_root u)).trans (from_root v)

theorem n_odd_prime_anderson_p1f_ok : OddPrimeNHalfVerticesAndersonEliminatorSpec := by
  classical
  intro n hn hp
  letI : Fact (Nat.Prime n) := ⟨hp⟩
  have h₂ : (2 : ZMod n) ≠ 0 := by
    intro h
    exact (by omega : ¬ n ≤ 2) (Nat.le_of_dvd (by decide)
      ((ZMod.natCast_eq_zero_iff 2 n).mp h))
  have count_nonzero : Fintype.card {d : ZMod n // d ≠ 0} = n - 1 := by
    rw [Fintype.card_subtype_compl (fun x : ZMod n => x = 0), ZMod.card]
    have hc : Fintype.card {x : ZMod n // x = 0} = 1 := Fintype.card_unique
    rw [hc]
  let colors : Fin (2 * n - 1) ≃ Color (ZMod n) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_sum, ZMod.card, count_nonzero]; omega)).symm
  let vertices : Fin (2 * n) ≃ Bool × ZMod n :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_prod, ZMod.card])).symm
  let σ (c : Fin (2 * n - 1)) : Equiv.Perm (Fin (2 * n)) :=
    vertices.trans ((Function.Involutive.toPerm _ (matching_involutive (colors c))).trans vertices.symm)
  have action (c : Fin (2 * n - 1)) (u : Fin (2 * n)) :
      vertices (σ c u) = matching (colors c) (vertices u) := by simp [σ]
  refine ⟨σ, ?_, ?_, ?_⟩
  · intro c u
    constructor
    · intro h
      exact matching_no_fixed h₂ (colors c) (vertices u) ((action c u).symm.trans (congrArg vertices h))
    · apply vertices.injective
      rw [action, action]
      exact matching_involutive _ _
  · intro u v huv
    obtain ⟨c, hc, hu⟩ := exactly_one_color h₂ (fun h => huv (vertices.injective h))
    refine ⟨colors.symm c, vertices.injective (by rw [action, Equiv.apply_symm_apply, hc]), ?_⟩
    intro c' hc'
    apply colors.injective
    rw [Equiv.apply_symm_apply]
    exact hu _ ((action c' u).symm.trans (congrArg vertices hc'))
  · intro a b hab u v
    have hne : colors a ≠ colors b := fun h => hab (colors.injective h)
    have hc : Relation.ReflTransGen (Moves (colors a) (colors b)) (vertices u) (vertices v) := by
      cases ha : colors a <;> cases hb : colors b
      · exact connected_within_within h₂ (by simpa [ha, hb] using hne) _ _
      · exact connected_mixed (by omega) h₂ _ _ _ _
      · rename_i d c
        have swap : Moves (.inl c) (.inr d) ≤ Moves (.inr d) (.inl c) :=
          fun _ _ h => h.elim Or.inr Or.inl
        exact Relation.ReflTransGen.mono swap _ _ (connected_mixed (by omega) h₂ c d _ _)
      · exact connected_between_between (by simpa [ha, hb] using hne) _ _
    have lift_edge {x y : Bool × ZMod n} (he : Moves (colors a) (colors b) x y) :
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
      hc.lift vertices.symm (fun _ _ he => lift_edge he)
    simpa only [Equiv.symm_apply_apply] using lifted

#print axioms n_odd_prime_anderson_p1f_ok

end KotzigPerfect1factorDag.OddPrimeNHalfVerticesAndersonEliminator

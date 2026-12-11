import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — 3D Affine Cap-Set Maximum in 𝔽₃³ (Maximum 3-AP-Free Subset Size = 9, Pellegrino 1971) (`f3-cube-cap-set-exact-max`):
    Exact maximum cardinality 9 of an affine-line-free subset of 𝔽₃³ (Bose 1947 / Pellegrino 1971). -/
def target_prop (C : ℝ) : Prop :=
  (∀ A : Finset (Fin 3 → ZMod 3),
    (∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, x + y + z = 0 → x = y) →
    (A.card : ℝ) ≤ C) ∧
  (9 : ℝ) ≤ C

end SharpBounds

namespace SharpBounds
private def code (x : Fin 3 → ZMod 3) : ℕ :=
  (x 0).val + 3 * (x 1).val + 9 * (x 2).val

private def decode (v : ℕ) (i : Fin 3) : ZMod 3 :=
  (v / 3 ^ i.val : ℕ)

private theorem decode_code (x : Fin 3 → ZMod 3) : decode (code x) = x := by
  have h₀ := (x 0).val_lt
  have h₁ := (x 1).val_lt
  have h₂ := (x 2).val_lt
  funext i
  unfold decode
  rw [← ZMod.natCast_zmod_val (x i), ZMod.natCast_eq_natCast_iff']
  fin_cases i <;> norm_num [code] <;> omega

private theorem code_lt (x : Fin 3 → ZMod 3) : code x < 27 := by
  have h₀ := (x 0).val_lt
  have h₁ := (x 1).val_lt
  have h₂ := (x 2).val_lt
  unfold code
  omega

private def line (a b c : ℕ) : Bool :=
  ((a + b + c) % 3 == 0) &&
  ((a / 3 + b / 3 + c / 3) % 3 == 0) &&
  ((a / 9 + b / 9 + c / 9) % 3 == 0)

private theorem decode_line {a b c : ℕ} (h : line a b c = true) :
    decode a + decode b + decode c = 0 := by
  simp only [line, Bool.and_eq_true, beq_iff_eq] at h
  funext i
  simp only [Pi.add_apply, Pi.zero_apply, decode, ← Nat.cast_add, ZMod.natCast_eq_zero_iff,
    Nat.dvd_iff_mod_eq_zero]
  fin_cases i <;> norm_num <;> tauto

private def keepVertex (s : List ℕ) (v c : ℕ) : Bool :=
  !(s.any fun a => line v a c)

private def capSearch (fuel : ℕ) (selected candidates : List ℕ) : Bool :=
  if selected.length + candidates.length < 10 then true
  else match fuel, candidates with
    | k + 1, v :: rest =>
      capSearch k selected rest &&
        capSearch k (v :: selected) (rest.filter (keepVertex selected v))
    | _, _ => false

private theorem card_le_of_cover (A : Finset ℕ) (selected candidates : List ℕ)
    (bound : selected.length + candidates.length < 10)
    (cover : ∀ a ∈ A, a ∈ selected ∨ a ∈ candidates) : A.card ≤ 9 := by
  have subset : A ⊆ selected.toFinset ∪ candidates.toFinset := by
    intro a ha
    simpa using cover a ha
  have size := (Finset.card_le_card subset).trans (Finset.card_union_le _ _)
  have hs := List.toFinset_card_le selected
  have ht := List.toFinset_card_le candidates
  omega

private theorem capSearch_sound (A : Finset ℕ)
    (cap : ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, line a b c = true → a = b)
    (fuel : ℕ) (selected candidates : List ℕ)
    (h : capSearch fuel selected candidates = true)
    (sel : ∀ a ∈ selected, a ∈ A)
    (sep : ∀ a ∈ selected, a ∉ candidates)
    (unique : candidates.Nodup)
    (cover : ∀ a ∈ A, a ∈ selected ∨ a ∈ candidates) : A.card ≤ 9 := by
  induction fuel generalizing selected candidates with
  | zero =>
    have hlt : selected.length + candidates.length < 10 := by
      simpa [capSearch] using h
    exact card_le_of_cover A selected candidates hlt cover
  | succ fuel ih =>
    by_cases hlt : selected.length + candidates.length < 10
    · exact card_le_of_cover A selected candidates hlt cover
    · cases candidates with
      | nil =>
        have hnil : ¬ selected.length < 10 := by simpa using hlt
        simp [capSearch, hnil] at h
      | cons v rest =>
        simp only [capSearch, hlt, ite_false, Bool.and_eq_true] at h
        obtain ⟨hvrest, hrest⟩ := List.nodup_cons.mp unique
        by_cases hv : v ∈ A
        · refine ih _ _ h.2 ?_ ?_ (hrest.filter _) ?_
          · intro a ha
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hv
            · exact sel a ha
          · intro a ha hc
            have hm := (List.mem_filter.mp hc).1
            rcases List.mem_cons.mp ha with rfl | ha
            · exact hvrest hm
            · exact sep a ha (List.mem_cons_of_mem _ hm)
          · intro a ha
            rcases cover a ha with hs | hc
            · exact Or.inl (List.mem_cons_of_mem _ hs)
            rcases List.mem_cons.mp hc with rfl | hc
            · exact Or.inl List.mem_cons_self
            refine Or.inr (List.mem_filter.mpr ⟨hc, ?_⟩)
            rw [keepVertex, Bool.not_eq_true', List.any_eq_false]
            intro b hb hline
            have he := cap v hv b (sel b hb) a ha hline
            exact sep b hb (by simp [← he])
        · refine ih _ _ h.1 sel ?_ hrest ?_
          · exact fun a ha hm => sep a ha (List.mem_cons_of_mem _ hm)
          · intro a ha
            rcases cover a ha with hs | hc
            · exact Or.inl hs
            rcases List.mem_cons.mp hc with rfl | hc
            · exact (hv ha).elim
            · exact Or.inr hc

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3200000 in
private theorem cubeSearch : capSearch 27 [] (List.range 27) = true := by
  rfl

theorem target_bound : target_prop (9) := by
  refine ⟨?_, le_rfl⟩
  intro A hA
  let enc : (Fin 3 → ZMod 3) ↪ ℕ := ⟨code, Function.LeftInverse.injective decode_code⟩
  have hcap : ∀ a ∈ A.map enc, ∀ b ∈ A.map enc, ∀ c ∈ A.map enc,
      line a b c = true → a = b := by
    intro a ha b hb c hc hline
    obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
    obtain ⟨z, hz, rfl⟩ := Finset.mem_map.mp hc
    change line (code x) (code y) (code z) = true at hline
    have hzsum : x + y + z = 0 := by
      simpa only [decode_code] using decode_line hline
    exact congrArg enc (hA x hx y hy z hz hzsum)
  have hsize := capSearch_sound (A.map enc) hcap 27 [] (List.range 27)
    cubeSearch (by simp) (by simp) (List.nodup_range) (by
      intro a ha
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp ha
      exact Or.inr (List.mem_range.mpr (code_lt x)))
  rw [Finset.card_map] at hsize
  exact_mod_cast hsize
end SharpBounds

#print axioms SharpBounds.target_bound

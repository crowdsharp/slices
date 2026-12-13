import MerkleDamgardDag.Specs
namespace MerkleDamgardDag.EqualLengthCollisionWitness
open MerkleDamgardDag.Specs

private theorem chainCollision {D : Type} (f : D → ℕ → D)
    (xs ys : List ℕ) (x y : D) (hlen : xs.length = ys.length)
    (hdistinct : x ≠ y ∨ xs ≠ ys) (hchain : mdChain f x xs = mdChain f y ys) :
    ∃ (h₁ h₂ : D) (b₁ b₂ : ℕ), (h₁ ≠ h₂ ∨ b₁ ≠ b₂) ∧ f h₁ b₁ = f h₂ b₂ := by
  induction xs generalizing ys x y with
  | nil =>
    cases ys with
    | nil => exact False.elim (hdistinct.elim (fun h => h hchain) (fun h => h rfl))
    | cons b ys => simp at hlen
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      have htail : xs.length = ys.length := by simpa using hlen
      change mdChain f (f x a) xs = mdChain f (f y b) ys at hchain
      by_cases hstates : f x a = f y b
      · by_cases hinput : x = y ∧ a = b
        · have hne : xs ≠ ys := by
            intro h
            exact hdistinct.elim (fun hx => hx hinput.1) (fun hl => hl (by simp [hinput.2, h]))
          exact ih ys (f x a) (f y b) htail (Or.inr hne) hchain
        · have hne : x ≠ y ∨ a ≠ b := by
            by_cases hxy : x = y
            · exact Or.inr (fun hab => hinput ⟨hxy, hab⟩)
            · exact Or.inl hxy
          exact ⟨x, y, a, b, hne, hstates⟩
      · exact ih ys (f x a) (f y b) htail (Or.inl hstates) hchain

theorem equal_length_collision_ok : EqualLengthChainCollisionWitnessSpec := by
  intro D f iv xs ys hlen hne hchain
  exact chainCollision f xs ys iv iv hlen (Or.inr hne) hchain
#print axioms equal_length_collision_ok
end MerkleDamgardDag.EqualLengthCollisionWitness

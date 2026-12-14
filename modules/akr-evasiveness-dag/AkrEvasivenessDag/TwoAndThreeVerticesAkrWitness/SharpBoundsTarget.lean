import AkrEvasivenessDag.Specs
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Equiv.Basic
import Mathlib.Tactic.FinCases

namespace AkrEvasivenessDag.TwoAndThreeVerticesAkrWitness

private def edgeQuery (u v : Fin 3) : Option (Fin 3) :=
  if u = v then none
  else if (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) then some 0
  else if (u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0) then some 1
  else some 2

private def readEdge (a : Fin 3 → Bool) : Option (Fin 3) → Bool
  | none => false
  | some i => a i

private def graph (a : Fin 3 → Bool) (u v : Fin 3) : Bool := readEdge a (edgeQuery u v)

private def bits (x y z : Bool) (i : Fin 3) : Bool :=
  if i = 0 then x else if i = 1 then y else z

private theorem graph_simple (a : Fin 3 → Bool) : Specs.IsSimpleBoolGraph 3 (graph a) := by
  intro u v
  fin_cases u <;> fin_cases v <;> exact ⟨rfl, rfl⟩

private theorem graph_mono {a b : Fin 3 → Bool} (h : ∀ i, a i = true → b i = true) :
    ∀ u v, graph a u v = true → graph b u v = true := by
  intro u v hab
  unfold graph at *
  cases he : edgeQuery u v with
  | none => rw [he] at hab; exact hab
  | some i => rw [he] at hab; exact h i hab

private def threshold (k : Fin 3) (a : Fin 3 → Bool) : Bool :=
  decide (k.val + 1 ≤ (a 0).toNat + (a 1).toNat + (a 2).toNat)

private theorem threshold_rep (P : (Fin 3 → Fin 3 → Bool) → Bool)
    (hnon : ∃ G₀ G₁, Specs.IsSimpleBoolGraph 3 G₀ ∧ Specs.IsSimpleBoolGraph 3 G₁ ∧
      P G₀ = false ∧ P G₁ = true)
    (hm : ∀ G H, (∀ u v, G u v = true → H u v = true) → P G = true → P H = true)
    (hs : ∀ G (σ : Equiv.Perm (Fin 3)), P (fun u v => G (σ u) (σ v)) = P G) :
    ∃ k, ∀ a, P (graph a) = threshold k a := by
  obtain ⟨G₀, G₁, _, hG₁, h₀, h₁⟩ := hnon
  have h000 : P (graph (bits false false false)) = false := by
    cases hP : P (graph (bits false false false))
    · rfl
    · have hf u v : graph (bits false false false) u v = true → G₀ u v = true := by
        fin_cases u <;> fin_cases v <;> intro h <;> cases h
      exact (Bool.false_ne_true (h₀.symm.trans (hm _ _ hf hP))).elim
  have h111 : P (graph (bits true true true)) = true := by
    refine hm _ _ ?_ h₁
    intro u v huv
    by_cases he : u = v
    · subst v
      exact (Bool.false_ne_true ((hG₁ u u).1.symm.trans huv)).elim
    · fin_cases u <;> fin_cases v <;> first | exact (he rfl).elim | rfl
  have hswap12 (x y z : Bool) : P (graph (bits y x z)) = P (graph (bits x y z)) := by
    have h : (fun u v => graph (bits x y z) (Equiv.swap (1 : Fin 3) 2 u)
         (Equiv.swap (1 : Fin 3) 2 v)) = graph (bits y x z) := by
      funext u v
      fin_cases u <;> fin_cases v <;> rfl
    rw [← h]
    exact hs _ _
  have hswap01 (x y z : Bool) : P (graph (bits x z y)) = P (graph (bits x y z)) := by
    have h : (fun u v => graph (bits x y z) (Equiv.swap (0 : Fin 3) 1 u)
         (Equiv.swap (0 : Fin 3) 1 v)) = graph (bits x z y) := by
      funext u v
      fin_cases u <;> fin_cases v <;> rfl
    rw [← h]
    exact hs _ _
  have hmono : P (graph (bits true false false)) = true → P (graph (bits true true false)) = true :=
    hm _ _ (graph_mono (by intro i; fin_cases i <;> decide))
  have h010 := hswap12 true false false
  have h001 := (hswap01 false true false).trans h010
  have h101 := hswap01 true true false
  have h011 := (hswap12 true false true).trans h101
  suffices ∃ k, ∀ x y z, P (graph (bits x y z)) = threshold k (bits x y z) by
    obtain ⟨k, hk⟩ := this
    refine ⟨k, fun a => ?_⟩
    have he : bits (a 0) (a 1) (a 2) = a := by funext i; fin_cases i <;> rfl
    rw [← he]
    exact hk _ _ _
  cases h100 : P (graph (bits true false false))
  · cases h110 : P (graph (bits true true false))
    · refine ⟨2, fun x y z => ?_⟩
      cases x <;> cases y <;> cases z <;>
        first | exact h000 | exact h001.trans h100 | exact h010.trans h100 |
          exact h011.trans h110 | exact h100 | exact h101.trans h110 | exact h110 | exact h111
    · refine ⟨1, fun x y z => ?_⟩
      cases x <;> cases y <;> cases z <;>
        first | exact h000 | exact h001.trans h100 | exact h010.trans h100 |
          exact h011.trans h110 | exact h100 | exact h101.trans h110 | exact h110 | exact h111
  · have h110 := hmono h100
    refine ⟨0, fun x y z => ?_⟩
    cases x <;> cases y <;> cases z <;>
      first | exact h000 | exact h001.trans h100 | exact h010.trans h100 |
        exact h011.trans h110 | exact h100 | exact h101.trans h110 | exact h110 | exact h111

-- The second edge may depend on the first answer. Diagonal queries always return false.
private theorem two_queries (k : Fin 3) (q₀ : Option (Fin 3)) :
    ∃ b : Bool, ∀ q₁ : Option (Fin 3), ∃ lo hi : Fin 3 → Bool,
      readEdge lo q₀ = b ∧ readEdge hi q₀ = b ∧ readEdge lo q₁ = readEdge hi q₁ ∧
      threshold k lo = false ∧ threshold k hi = true := by
  fin_cases k <;> fin_cases q₀ <;> decide

theorem two_three_vertices_akr_ok : Specs.TwoAndThreeVerticesAkrWitnessSpec := by
  intro n P hn hn' hnon hm hs d hd q verdict hcorrect
  have horder : n = 2 ∨ n = 3 := by omega
  rcases horder with rfl | rfl
  · change d < 1 at hd
    have hzero : d = 0 := by omega
    subst d
    obtain ⟨G₀,G₁,hG₀,hG₁,h₀,h₁⟩ := hnon
    have hv₀ : verdict [] = false := (hcorrect G₀ hG₀).trans h₀
    have hv₁ : verdict [] = true := (hcorrect G₁ hG₁).trans h₁
    exact Bool.false_ne_true (hv₀.symm.trans hv₁)
  · obtain ⟨k, hk⟩ := threshold_rep P hnon hm hs
    let e (hist : List Bool) := edgeQuery (q hist).1 (q hist).2
    obtain ⟨b, hb⟩ := two_queries k (e [])
    obtain ⟨lo, hi, hl, hh, he, hlow, hhigh⟩ := hb (e [b])
    have hov : P (graph lo) = false := (hk lo).trans hlow
    have hiv : P (graph hi) = true := (hk hi).trans hhigh
    change d < 3 at hd
    have hdepth : d = 0 ∨ d = 1 ∨ d = 2 := by omega
    have ht : ((fun hist : List Bool => hist ++ [graph lo (q hist).1 (q hist).2])^[d]) [] =
        ((fun hist : List Bool => hist ++ [graph hi (q hist).1 (q hist).2])^[d]) [] := by
      rcases hdepth with rfl | rfl | rfl
      · rfl
      · change [readEdge lo (e [])] = [readEdge hi (e [])]
        rw [hl, hh]
      · change [readEdge lo (e [])] ++ [readEdge lo (e [readEdge lo (e [])])] =
          [readEdge hi (e [])] ++ [readEdge hi (e [readEdge hi (e [])])]
        rw [hl, hh, he]
    exact Bool.false_ne_true (hov.symm.trans
      ((hcorrect _ (graph_simple lo)).symm.trans ((congrArg verdict ht).trans
        ((hcorrect _ (graph_simple hi)).trans hiv))))

end AkrEvasivenessDag.TwoAndThreeVerticesAkrWitness

import Mathlib.Basic.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped Classical

namespace SharpBounds

/-- Modular Non-Mathlib Component Constant — Exact Minimum Kakeya Set Size in 𝔽₃² (min |K| = 6) (`planar-f3-kakeya-min-points`):
    Exact lower bound C = 6 on the cardinality of any Kakeya set in 𝔽₃². -/
def PlanarF3KakeyaMinPointsBound (C : ℝ) : Prop :=
  0 < C ∧
  ∀ K : Finset (Fin 2 → ZMod 3),
    (∀ v : Fin 2 → ZMod 3, (v 0 ≠ 0 ∨ v 1 ≠ 0) →
      ∃ a : Fin 2 → ZMod 3, ∀ t : ZMod 3, (fun i => a i + t * v i) ∈ K) →
    C ≤ (K.card : ℝ)

end SharpBounds

namespace SharpBounds
private theorem affineLines {p : ℕ} [Fact (Nat.Prime p)] (K : Finset (Fin 2 → ZMod p))
    (hk : ∀ v : Fin 2 → ZMod p, (v 0≠0 ∨ v 1≠0) → ∃ a : Fin 2 → ZMod p,∀ t : ZMod p,(fun i => a i+t*v i)∈K) :
    ∃ b : ZMod p → ZMod p, ∀ s x, ![x,x*s+b s]∈K := by
  classical
  have one (s : ZMod p) : ∃ b : ZMod p,∀ x : ZMod p, ![x,x*s+b]∈K := by
    obtain ⟨a,ha⟩ := hk ![1,s] (.inl (by simp))
    refine ⟨a 1-a 0*s,?_⟩
    intro x
    convert ha (x-a 0) using 1
    funext i
    fin_cases i <;> simp <;> ring
  choose b h using one
  exact ⟨b,h⟩
theorem target_bound : PlanarF3KakeyaMinPointsBound (7) := by
  classical
  refine ⟨by norm_num,?_⟩
  intro K hk
  obtain ⟨b,bs⟩ := affineLines K hk
  obtain ⟨a,ha⟩ := hk ![0,1] (.inr (by decide))
  let union (b : ZMod 3 → ZMod 3) (c : ZMod 3) := Finset.univ.filter
    (fun w : Fin 2 → ZMod 3 => w 0=c ∨ ∃ s : ZMod 3,w 1=w 0*s+b s)
  have seven : ∀ (b : ZMod 3 → ZMod 3) (c : ZMod 3),7≤(union b c).card := by
    set_option maxRecDepth 8192 in decide
  have sub : union b (a 0) ⊆ K := by
    intro w hw
    rcases (Finset.mem_filter.mp hw).2 with hv|⟨s,hs⟩
    · convert ha (w 1-a 1) using 1
      funext i
      fin_cases i <;> simp [hv]
    · convert bs s (w 0) using 1
      funext i
      fin_cases i <;> simp [hs]
  exact_mod_cast (seven b (a 0)).trans (Finset.card_le_card sub)
end SharpBounds

#print axioms SharpBounds.target_bound

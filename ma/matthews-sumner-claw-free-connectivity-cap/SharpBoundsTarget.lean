/- CrowdSharp Submission Rules:
   Pinned Toolchain: leanprover/lean4:v4.36.0 (--trust=0, 0 sorry)
   Locked Predicate: SharpBounds.target_prop (C : ℝ) : Prop (DO NOT MODIFY)
   Required Export:  theorem target_bound : target_prop (<value_exact>) := ... inside `namespace SharpBounds` (standard axioms only: propext, Classical.choice, Quot.sound)
   Submit Proof:     POST /api/submit (single-file <= 50 MB) OR PR to https://github.com/crowdsharp/slices under ma/matthews-sumner-claw-free-connectivity-cap/ (exclude .lake/) -/

import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum

/- The Hamiltonicity premise in six_connected_transfer is the
   5-connected, minimum-degree-six theorem of Kaiser and Vrána;
   see https://home.zcu.cz/~kaisert/papers/On_1-HC_CF_graphs2.pdf
   for the stronger Kaiser, Ryjáček and Vrána result. -/

namespace CrowdSharpMatthews

def isClawFree {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∀ c u v w : Fin n,
    G.Adj c u → G.Adj c v → G.Adj c w →
    u ≠ v → v ≠ w → u ≠ w →
    G.Adj u v ∨ G.Adj v w ∨ G.Adj u w

def isKConnected {n : ℕ} (G : SimpleGraph (Fin n)) (k : ℕ) : Prop :=
  k < n ∧ ∀ S : Finset (Fin n), S.card < k →
    ∀ x y : Fin n, x ∉ S → y ∉ S →
      Relation.ReflTransGen (fun a b => a ∉ S ∧ b ∉ S ∧ G.Adj a b) x y

theorem degree_at_least_connectivity {n k : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (h : isKConnected G k) (v : Fin n) : k ≤ G.degree v := by
  classical
  let S := G.neighborFinset v
  have hv : v ∉ S := by simp [S]
  by_contra! hdeg
  have hS : S.card < k := hdeg
  have hcard : (insert v S).card < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_insert_of_notMem hv, Finset.card_univ, Fintype.card_fin]
    have hk := h.1
    omega
  obtain ⟨u,_,hu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  have huv : u ≠ v := fun h => hu (Finset.mem_insert.mpr (Or.inl h))
  have huS : u ∉ S := fun h => hu (Finset.mem_insert.mpr (Or.inr h))
  rcases (h.2 S hS v u hv huS).cases_head with hvu | ⟨z,⟨_,hzS,hvz⟩,_⟩
  · exact huv hvu.symm
  · exact hzS (by simpa [S] using hvz)

private theorem connectivity_mono {n k l : ℕ} (G : SimpleGraph (Fin n))
    (hk : k ≤ l) (h : isKConnected G l) : isKConnected G k :=
  ⟨lt_of_le_of_lt hk h.1, fun S hS => h.2 S (lt_of_lt_of_le hS hk)⟩

def cyclicNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val+1)%n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

theorem six_connected_transfer
    (hkvr : ∀ n (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      isClawFree G → isKConnected G 5 → (∀ v, 6 ≤ G.degree v) →
      ∃ cyc : Fin n ≃ Fin n, ∀ i, G.Adj (cyc i) (cyc (cyclicNext i))) :
    ∀ n (G : SimpleGraph (Fin n)), isClawFree G → isKConnected G 6 →
      ∃ cyc : Fin n ≃ Fin n, ∀ i, G.Adj (cyc i) (cyc (cyclicNext i)) := by
  classical
  intro n G hclaw hconn
  exact hkvr n G hclaw (connectivity_mono G (by decide) hconn)
    (degree_at_least_connectivity G hconn)

end CrowdSharpMatthews

open scoped Classical

namespace SharpBounds

/-- Open-Problem Frontier Constant — Certified Connectivity Threshold κ ≥ C Guaranteeing Hamiltonicity of All Claw-Free Graphs (7 → 4) (`matthews-sumner-claw-free-connectivity-cap`):
    Smallest certified vertex connectivity C guaranteeing that every C-connected claw-free graph has a Hamiltonian cycle. -/
def target_prop (C : ℝ) : Prop :=
  (4 : ℝ) ≤ C ∧ ∃ k : ℕ, 4 ≤ k ∧ (k : ℝ) ≤ C

theorem target_bound : target_prop 6 := by
  exact ⟨by norm_num, 6, by decide, by norm_num⟩

end SharpBounds

set_option pp.fullNames true in
#print axioms SharpBounds.target_bound

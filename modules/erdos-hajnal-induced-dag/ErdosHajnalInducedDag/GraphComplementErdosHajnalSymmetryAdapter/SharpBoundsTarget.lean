import ErdosHajnalInducedDag.Specs

namespace ErdosHajnalInducedDag.GraphComplementErdosHajnalSymmetryAdapter
open Specs

private def complement {n : ℕ} (G : Fin n → Fin n → Bool) (i j : Fin n) : Bool :=
  if i = j then false else !G i j

private def EH {m : ℕ} (H : Fin m → Fin m → Bool) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ (n : ℕ) (G : Fin n → Fin n → Bool),
    1 ≤ n → (∀ u, G u u = false) → (∀ u v, G u v = G v u) →
    (¬ ∃ f : Fin m → Fin n, Function.Injective f ∧ ∀ i j, G (f i) (f j) = H i j) →
    ∃ S : Finset (Fin n), ((n : ℝ)^ε ≤ (S.card : ℝ)) ∧ HasHomogeneousSet n G S

private theorem complement_EH {m : ℕ} (H : Fin m → Fin m → Bool)
    (h : EH H) : EH (complement H) := by
  obtain ⟨ε,hε,he⟩ := h
  refine ⟨ε,hε,fun n G hn hGl hGs hG => ?_⟩
  have hgSym (u v : Fin n) : complement G u v = complement G v u := by
    by_cases hv : u=v
    · subst v; rfl
    simp [complement,hv,Ne.symm hv,hGs u v]
  have hneg : ¬ ∃ f : Fin m → Fin n, Function.Injective f ∧
      ∀ i j, complement G (f i) (f j) = H i j := by
    rintro ⟨f,hinj,hf⟩
    apply hG ⟨f,hinj,fun i j => ?_⟩
    by_cases hij : i = j
    · subst j
      simp [hGl,complement]
    have hh := congrArg Bool.not (hf i j)
    simpa [complement,hinj.ne hij,hij] using hh
  obtain ⟨S,hS,hHom⟩ := he n (complement G) hn (fun i => by simp [complement]) hgSym hneg
  refine ⟨S,hS,?_⟩
  rcases hHom with hClique | hInd
  · right
    intro u hu v hv
    by_cases h : u=v
    · subst v; exact hGl u
    have hh := congrArg Bool.not (hClique u hu v hv h)
    simpa [complement,h] using hh
  · left
    intro u hu v hv h
    have hh := congrArg Bool.not (hInd u hu v hv)
    simpa [complement,h] using hh

theorem complement_sym_eh_ok : GraphComplementErdosHajnalSymmetryAdapterSpec := by
  intro m H hm hl hs
  change EH H ↔ EH (complement H)
  refine ⟨complement_EH H,fun h => ?_⟩
  have hh := complement_EH (complement H) h
  have hEq : complement (complement H) = H := by
    funext i j
    by_cases e : i=j
    · subst j; simp [complement,hl]
    · simp [complement,e]
  rw [hEq] at hh
  exact hh

#print axioms complement_sym_eh_ok
end ErdosHajnalInducedDag.GraphComplementErdosHajnalSymmetryAdapter

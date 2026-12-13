import ReedColoringDag.Specs

open scoped Classical

namespace ReedColoringDag.MaxDegreeUpToTwoReedEliminator

private theorem greedyColor (n Δ : ℕ) (adj : Fin n → Fin n → Bool)
    (hloop : ∀ u, adj u u = false) (hsym : ∀ u v, adj u v = adj v u)
    (hdeg : ∀ u, (Finset.univ.filter (fun v => adj u v = true)).card ≤ Δ) :
    ∃ c : Fin n → Fin (Δ + 1), ∀ u v, adj u v = true → c u ≠ c v := by
  classical
  induction n with
  | zero => exact ⟨Fin.elim0, fun u => Fin.elim0 u⟩
  | succ n ih =>
    let oldAdj (u v : Fin n) := adj u.castSucc v.castSucc
    have oldDeg (u : Fin n) : (Finset.univ.filter (fun v => oldAdj u v = true)).card ≤ Δ := by
      apply le_trans _ (hdeg u.castSucc)
      apply Finset.card_le_card_of_injOn Fin.castSucc
      · intro v hv
        simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv ⊢
        exact hv
      · exact (Fin.castSucc_injective n).injOn
    obtain ⟨c, hc⟩ := ih oldAdj (fun u => hloop u.castSucc) (fun u v => hsym u.castSucc v.castSucc) oldDeg
    let neighbors := Finset.univ.filter (fun v : Fin n => adj (Fin.last n) v.castSucc = true)
    have hneighbors : neighbors.card ≤ Δ := by
      apply le_trans _ (hdeg (Fin.last n))
      apply Finset.card_le_card_of_injOn Fin.castSucc
      · intro v hv
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
      · exact (Fin.castSucc_injective n).injOn
    have hcolors : (neighbors.image c).card < (Finset.univ : Finset (Fin (Δ + 1))).card := by
      simpa using Nat.lt_succ_of_le (Finset.card_image_le.trans hneighbors)
    obtain ⟨d, _, hd⟩ := Finset.exists_mem_notMem_of_card_lt_card hcolors
    refine ⟨Fin.lastCases d c, ?_⟩
    intro u
    refine Fin.lastCases ?_ (fun i => ?_) u
    · intro v
      refine Fin.lastCases ?_ (fun j => ?_) v
      · simp [hloop]
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        intro h hj
        exact hd (Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩, hj.symm⟩)
    · intro v
      refine Fin.lastCases ?_ (fun j => ?_) v
      · simp only [Fin.lastCases_last, Fin.lastCases_castSucc]
        intro h hj
        exact hd (Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hsym _ _).symm.trans h⟩, hj⟩)
      · simpa [oldAdj] using hc i j
theorem max_deg_two_reed_ok : ReedColoringDag.Specs.MaxDegreeUpToTwoReedEliminatorSpec := by
  intro n Δ ω adj _ hω hΔ hG
  obtain ⟨hloop, hsym, hdeg, hclique⟩ := hG
  by_cases hΔω : Δ ≤ ω
  · obtain ⟨c, hc⟩ := greedyColor n Δ adj hloop hsym hdeg
    exact ⟨fun v => Fin.castLE (by omega) (c v),
      fun u v huv h => hc u v huv (Fin.castLE_inj.mp h)⟩
  · refine ⟨fun _ => ⟨0, by omega⟩, ?_⟩
    intro u v ha
    exfalso
    have huv : u ≠ v := by
      rintro rfl
      simp [hloop] at ha
    have htwo := hclique {u,v} (by
      intro x hx y hy hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact (hne rfl).elim
      · exact ha
      · exact (hsym _ _).trans ha
      · exact (hne rfl).elim)
    simp [huv] at htwo
    omega

end ReedColoringDag.MaxDegreeUpToTwoReedEliminator

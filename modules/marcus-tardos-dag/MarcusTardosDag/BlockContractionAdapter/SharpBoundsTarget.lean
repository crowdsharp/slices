import MarcusTardosDag.Specs
namespace MarcusTardosDag.BlockContractionAdapter
open MarcusTardosDag.Specs
theorem block_contraction_ok : BlockContractionAdapterSpec := by
  intro n m b k π A _ hav
  rintro ⟨rb, cb, hr, hc, hentry⟩
  have hex (i : Fin k) : ∃ p : Fin n × Fin n,
      p.1.val / b = (rb i).val ∧ p.2.val / b = (cb (π i)).val ∧ A p.1 p.2 = true :=
    of_decide_eq_true (hentry i)
  let point := fun i => Classical.choose (hex i)
  have hpoint (i : Fin k) :
      (point i).1.val / b = (rb i).val ∧ (point i).2.val / b = (cb (π i)).val ∧
        A (point i).1 (point i).2 = true := Classical.choose_spec (hex i)
  let row := fun i => (point i).1
  let col := fun j => (point (π.symm j)).2
  have hrow (i : Fin k) : (row i).val / b = (rb i).val := (hpoint i).1
  have hcol (j : Fin k) : (col j).val / b = (cb j).val := by
    simpa only [col, Equiv.apply_symm_apply] using (hpoint (π.symm j)).2.1
  have monoOfDiv (f : Fin k → Fin n) (g : Fin k → Fin m) (hg : StrictMono g)
      (hs : ∀ i : Fin k, (f i).val / b = (g i).val) : StrictMono f := by
    intro i j hij
    apply lt_of_not_ge
    intro hn
    have h : (f j).val / b ≤ (f i).val / b := Nat.div_le_div_right hn
    rw [hs j, hs i] at h
    exact (not_le_of_gt (show (g i).val < (g j).val from hg hij)) h
  refine hav ⟨row, col, monoOfDiv row rb hr hrow, monoOfDiv col cb hc hcol, ?_⟩
  intro i
  simpa only [row, col, Equiv.symm_apply_apply] using (hpoint i).2.2
#print axioms block_contraction_ok
end MarcusTardosDag.BlockContractionAdapter

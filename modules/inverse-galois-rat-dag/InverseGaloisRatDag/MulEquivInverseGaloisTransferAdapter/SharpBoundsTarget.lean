import InverseGaloisRatDag.Specs

namespace InverseGaloisRatDag.MulEquivInverseGaloisTransferAdapter

theorem mulequiv_inv_galois_transfer_ok : Specs.MulEquivInverseGaloisTransferAdapterSpec := by
  intro G₁ G₂ _ _ _ _ ⟨e⟩ ⟨P, hP, ⟨f⟩⟩
  exact ⟨P, hP, ⟨f.trans e⟩⟩

#print axioms mulequiv_inv_galois_transfer_ok
end InverseGaloisRatDag.MulEquivInverseGaloisTransferAdapter

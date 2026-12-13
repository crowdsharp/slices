import LeftoverHashExtractorDag.Specs

namespace LeftoverHashExtractorDag.SingleBucketM1ZeroTvEliminator

theorem single_bucket_m1_tv_ok : Specs.SingleBucketM1ZeroTvEliminatorSpec := by
  classical
  intro S U H P _ hP
  have h (s : Fin S) (y : Fin 1) :
      (Finset.univ.filter fun x : Fin U => H s x = y) = Finset.univ := by
    ext x
    simp [Subsingleton.elim (H s x) y]
  simp [h, hP]

#print axioms single_bucket_m1_tv_ok
end LeftoverHashExtractorDag.SingleBucketM1ZeroTvEliminator

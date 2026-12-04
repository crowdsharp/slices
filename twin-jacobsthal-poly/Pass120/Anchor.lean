import Pass120.RawPath
import Pass112.Band879528
namespace Subcubic.Pass120
open Pass110 Pass111 Pass112 Oppermann
theorem ledger_of_path {a b : ℕ} {s t : Raw112.State} (path : CheckedPath a s b t)
    (initial : FineValid a (lift s)) : FineValid b (lift t) := by
  induction path with
  | refl => exact initial
  | extend _ step ha hb ih => exact raw_advance step ha hb ih
theorem ledger1010600 : FineValid 1010600 ⟨40606366317964401,40606366821537285,13826054724600985434,13826054810327407171,561441442751452469519248949919401640,true⟩ :=
  ledger_of_path path1010600 Pass112.ledger895912
end Subcubic.Pass120

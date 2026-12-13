import KobonTenLinesDag.Specs

open scoped Classical

namespace KobonTenLinesDag.NonParallelTenLinesKobon25Gate


theorem nonparallel_kobon10_gate_ok : KobonTenLinesDag.Specs.NonParallelTenLinesKobon25GateSpec := by
  intro _ _ parallel nonparallel
  rintro ⟨a, b, c, tri, inPt, h⟩
  by_cases hp : ∃ i j : Fin 10, i ≠ j ∧ a i * b j = a j * b i
  · exact parallel a b c tri inPt hp h
  · exact nonparallel a b c tri inPt (fun i j hij he => hp ⟨i, j, hij, he⟩) h

end KobonTenLinesDag.NonParallelTenLinesKobon25Gate

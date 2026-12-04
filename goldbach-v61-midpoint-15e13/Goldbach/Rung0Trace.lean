import Goldbach.Rung0Rows
import Goldbach.GridPrefixCheck

set_option Elab.async false
set_option maxHeartbeats 16000000
set_option maxRecDepth 100000
namespace Goldbach
namespace LogGridDP
namespace Rung0
open InPlaceDP LogDP

attribute [local irreducible] sweep

private theorem initial_rows : initial scale (capacity+1) = lowerRow0 ∧ initial scale (capacity+1) = upperRow0 := by
  constructor <;> exact initial_list scale capacity

private theorem lower_step0 : sweep false ⟨primeHigh 5,2,((5:ℕ):ℤ)-2⟩ lowerRow0 = lowerRow1 := by
  exact sweep_of_list_check false ⟨primeHigh 5,2,((5:ℕ):ℤ)-2⟩ lowerData0 lowerData1 (by rw [five_indices.2]; decide +kernel)

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checked lower prime 5"
  out.flush

private theorem lower_step1 : sweep false ⟨primeHigh 7,2,((7:ℕ):ℤ)-2⟩ lowerRow1 = lowerRow2 := by
  exact sweep_of_list_check false ⟨primeHigh 7,2,((7:ℕ):ℤ)-2⟩ lowerData1 lowerData2 (by rw [seven_indices.2]; decide +kernel)

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checked lower prime 7"
  out.flush

theorem lowerArray_eq : LogGridDP.lowerArray scale capacity primes = lowerRow2 := by
  have h := foldl_cons_of_step lower_step0 (foldl_cons_of_step (fs := []) lower_step1 rfl)
  have hi := congrArg (fun a => (factors primes primeHigh (fun _ => 2) (fun p => (p : ℤ)-2)).foldl (fun a f => sweep false f a) a) initial_rows.1
  exact hi.trans h

theorem lower_prefix35 : prefixSum (LogGridDP.lowerArray scale capacity primes) 592 = 2066666666666666 := by
  rw [lowerArray_eq]
  exact prefix_of_list_check lowerData2 592 2066666666666666 (by decide +kernel) (by decide +kernel)

theorem lower_prefix36 : prefixSum (LogGridDP.lowerArray scale capacity primes) 597 = 2333333333333332 := by
  rw [lowerArray_eq]
  exact prefix_of_list_check lowerData2 597 2333333333333332 (by decide +kernel) (by decide +kernel)

private theorem upper_step0 : sweep true ⟨primeLow 5,2*(((5:ℕ):ℤ)+1),((5:ℕ):ℤ)-2⟩ upperRow0 = upperRow1 := by
  exact sweep_of_list_check true ⟨primeLow 5,2*(((5:ℕ):ℤ)+1),((5:ℕ):ℤ)-2⟩ upperData0 upperData1 (by rw [five_indices.1]; decide +kernel)

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checked upper prime 5"
  out.flush

private theorem upper_step1 : sweep true ⟨primeLow 7,2*(((7:ℕ):ℤ)+1),((7:ℕ):ℤ)-2⟩ upperRow1 = upperRow2 := by
  exact sweep_of_list_check true ⟨primeLow 7,2*(((7:ℕ):ℤ)+1),((7:ℕ):ℤ)-2⟩ upperData1 upperData2 (by rw [seven_indices.1]; decide +kernel)

run_cmd do
  let out ← IO.getStdout
  out.putStrLn "Checked upper prime 7"
  out.flush

theorem upperArray_eq : LogGridDP.upperArray scale capacity primes = upperRow2 := by
  have h := foldl_cons_of_step upper_step0 (foldl_cons_of_step (fs := []) upper_step1 rfl)
  have hi := congrArg (fun a => (factors primes primeLow (fun p => 2*((p : ℤ)+1)) (fun p => (p : ℤ)-2)).foldl (fun a f => sweep true f a) a) initial_rows.2
  exact hi.trans h

theorem upper_prefix35 : prefixSum (LogGridDP.upperArray scale capacity primes) 593 = 21000000000000000 := by
  rw [upperArray_eq]
  exact prefix_of_list_check upperData2 593 21000000000000000 (by decide +kernel) (by decide +kernel)

theorem upper_prefix36 : prefixSum (LogGridDP.upperArray scale capacity primes) 598 = 21000000000000000 := by
  rw [upperArray_eq]
  exact prefix_of_list_check upperData2 598 21000000000000000 (by decide +kernel) (by decide +kernel)


end Rung0
end LogGridDP
end Goldbach

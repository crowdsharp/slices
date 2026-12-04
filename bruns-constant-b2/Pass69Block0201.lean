import Pass69Join

namespace TwinBrunSieve.Certificate69
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkedCredit_201_25 : blockSum checkedCredit 201 25 = 28238327 := by decide +kernel
private theorem checkedCredit_226_25 : blockSum checkedCredit 226 25 = 13780250 := by decide +kernel
private theorem checkedCredit_201_50 : blockSum checkedCredit 201 50 = 42018577 := 
  joinBlocks checkedCredit 201 226 25 25 50 28238327 13780250 42018577 rfl rfl rfl checkedCredit_201_25 checkedCredit_226_25
private theorem checkedCredit_251_25 : blockSum checkedCredit 251 25 = 15888076 := by decide +kernel
private theorem checkedCredit_276_25 : blockSum checkedCredit 276 25 = 13106617 := by decide +kernel
private theorem checkedCredit_251_50 : blockSum checkedCredit 251 50 = 28994693 := 
  joinBlocks checkedCredit 251 276 25 25 50 15888076 13106617 28994693 rfl rfl rfl checkedCredit_251_25 checkedCredit_276_25
private theorem checkedCredit_201_100 : blockSum checkedCredit 201 100 = 71013270 := 
  joinBlocks checkedCredit 201 251 50 50 100 42018577 28994693 71013270 rfl rfl rfl checkedCredit_201_50 checkedCredit_251_50
private theorem checkedCredit_301_25 : blockSum checkedCredit 301 25 = 14624691 := by decide +kernel
private theorem checkedCredit_326_25 : blockSum checkedCredit 326 25 = 11281936 := by decide +kernel
private theorem checkedCredit_301_50 : blockSum checkedCredit 301 50 = 25906627 := 
  joinBlocks checkedCredit 301 326 25 25 50 14624691 11281936 25906627 rfl rfl rfl checkedCredit_301_25 checkedCredit_326_25
private theorem checkedCredit_351_25 : blockSum checkedCredit 351 25 = 11092297 := by decide +kernel
private theorem checkedCredit_376_25 : blockSum checkedCredit 376 25 = 18031769 := by decide +kernel
private theorem checkedCredit_351_50 : blockSum checkedCredit 351 50 = 29124066 := 
  joinBlocks checkedCredit 351 376 25 25 50 11092297 18031769 29124066 rfl rfl rfl checkedCredit_351_25 checkedCredit_376_25
private theorem checkedCredit_301_100 : blockSum checkedCredit 301 100 = 55030693 := 
  joinBlocks checkedCredit 301 351 50 50 100 25906627 29124066 55030693 rfl rfl rfl checkedCredit_301_50 checkedCredit_351_50
theorem checkedCredit_201_200 : blockSum checkedCredit 201 200 = 126043963 := 
  joinBlocks checkedCredit 201 301 100 100 200 71013270 55030693 126043963 rfl rfl rfl checkedCredit_201_100 checkedCredit_301_100
private theorem trialTwin_201_25 : blockSum trialTwin 201 25 = 0 := by decide +kernel
private theorem trialTwin_226_25 : blockSum trialTwin 226 25 = 2 := by decide +kernel
private theorem trialTwin_201_50 : blockSum trialTwin 201 50 = 2 := 
  joinBlocks trialTwin 201 226 25 25 50 0 2 2 rfl rfl rfl trialTwin_201_25 trialTwin_226_25
private theorem trialTwin_251_25 : blockSum trialTwin 251 25 = 1 := by decide +kernel
private theorem trialTwin_276_25 : blockSum trialTwin 276 25 = 1 := by decide +kernel
private theorem trialTwin_251_50 : blockSum trialTwin 251 50 = 2 := 
  joinBlocks trialTwin 251 276 25 25 50 1 1 2 rfl rfl rfl trialTwin_251_25 trialTwin_276_25
private theorem trialTwin_201_100 : blockSum trialTwin 201 100 = 4 := 
  joinBlocks trialTwin 201 251 50 50 100 2 2 4 rfl rfl rfl trialTwin_201_50 trialTwin_251_50
private theorem trialTwin_301_25 : blockSum trialTwin 301 25 = 1 := by decide +kernel
private theorem trialTwin_326_25 : blockSum trialTwin 326 25 = 1 := by decide +kernel
private theorem trialTwin_301_50 : blockSum trialTwin 301 50 = 2 := 
  joinBlocks trialTwin 301 326 25 25 50 1 1 2 rfl rfl rfl trialTwin_301_25 trialTwin_326_25
private theorem trialTwin_351_25 : blockSum trialTwin 351 25 = 0 := by decide +kernel
private theorem trialTwin_376_25 : blockSum trialTwin 376 25 = 0 := by decide +kernel
private theorem trialTwin_351_50 : blockSum trialTwin 351 50 = 0 := 
  joinBlocks trialTwin 351 376 25 25 50 0 0 0 rfl rfl rfl trialTwin_351_25 trialTwin_376_25
private theorem trialTwin_301_100 : blockSum trialTwin 301 100 = 2 := 
  joinBlocks trialTwin 301 351 50 50 100 2 0 2 rfl rfl rfl trialTwin_301_50 trialTwin_351_50
theorem trialTwin_201_200 : blockSum trialTwin 201 200 = 6 := 
  joinBlocks trialTwin 201 301 100 100 200 4 2 6 rfl rfl rfl trialTwin_201_100 trialTwin_301_100
end TwinBrunSieve.Certificate69

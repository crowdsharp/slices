import Pass69Join

namespace TwinBrunSieve.Certificate69
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkedCredit_1201_25 : blockSum checkedCredit 1201 25 = 3510299 := by decide +kernel
private theorem checkedCredit_1226_25 : blockSum checkedCredit 1226 25 = 4605292 := by decide +kernel
private theorem checkedCredit_1201_50 : blockSum checkedCredit 1201 50 = 8115591 := 
  joinBlocks checkedCredit 1201 1226 25 25 50 3510299 4605292 8115591 rfl rfl rfl checkedCredit_1201_25 checkedCredit_1226_25
private theorem checkedCredit_1251_25 : blockSum checkedCredit 1251 25 = 5879676 := by decide +kernel
private theorem checkedCredit_1276_25 : blockSum checkedCredit 1276 25 = 4269167 := by decide +kernel
private theorem checkedCredit_1251_50 : blockSum checkedCredit 1251 50 = 10148843 := 
  joinBlocks checkedCredit 1251 1276 25 25 50 5879676 4269167 10148843 rfl rfl rfl checkedCredit_1251_25 checkedCredit_1276_25
private theorem checkedCredit_1201_100 : blockSum checkedCredit 1201 100 = 18264434 := 
  joinBlocks checkedCredit 1201 1251 50 50 100 8115591 10148843 18264434 rfl rfl rfl checkedCredit_1201_50 checkedCredit_1251_50
private theorem checkedCredit_1301_25 : blockSum checkedCredit 1301 25 = 4047007 := by decide +kernel
private theorem checkedCredit_1326_25 : blockSum checkedCredit 1326 25 = 3513925 := by decide +kernel
private theorem checkedCredit_1301_50 : blockSum checkedCredit 1301 50 = 7560932 := 
  joinBlocks checkedCredit 1301 1326 25 25 50 4047007 3513925 7560932 rfl rfl rfl checkedCredit_1301_25 checkedCredit_1326_25
private theorem checkedCredit_1351_25 : blockSum checkedCredit 1351 25 = 2883336 := by decide +kernel
private theorem checkedCredit_1376_25 : blockSum checkedCredit 1376 25 = 3744931 := by decide +kernel
private theorem checkedCredit_1351_50 : blockSum checkedCredit 1351 50 = 6628267 := 
  joinBlocks checkedCredit 1351 1376 25 25 50 2883336 3744931 6628267 rfl rfl rfl checkedCredit_1351_25 checkedCredit_1376_25
private theorem checkedCredit_1301_100 : blockSum checkedCredit 1301 100 = 14189199 := 
  joinBlocks checkedCredit 1301 1351 50 50 100 7560932 6628267 14189199 rfl rfl rfl checkedCredit_1301_50 checkedCredit_1351_50
theorem checkedCredit_1201_200 : blockSum checkedCredit 1201 200 = 32453633 := 
  joinBlocks checkedCredit 1201 1301 100 100 200 18264434 14189199 32453633 rfl rfl rfl checkedCredit_1201_100 checkedCredit_1301_100
private theorem trialTwin_1201_25 : blockSum trialTwin 1201 25 = 0 := by decide +kernel
private theorem trialTwin_1226_25 : blockSum trialTwin 1226 25 = 1 := by decide +kernel
private theorem trialTwin_1201_50 : blockSum trialTwin 1201 50 = 1 := 
  joinBlocks trialTwin 1201 1226 25 25 50 0 1 1 rfl rfl rfl trialTwin_1201_25 trialTwin_1226_25
private theorem trialTwin_1251_25 : blockSum trialTwin 1251 25 = 0 := by decide +kernel
private theorem trialTwin_1276_25 : blockSum trialTwin 1276 25 = 2 := by decide +kernel
private theorem trialTwin_1251_50 : blockSum trialTwin 1251 50 = 2 := 
  joinBlocks trialTwin 1251 1276 25 25 50 0 2 2 rfl rfl rfl trialTwin_1251_25 trialTwin_1276_25
private theorem trialTwin_1201_100 : blockSum trialTwin 1201 100 = 3 := 
  joinBlocks trialTwin 1201 1251 50 50 100 1 2 3 rfl rfl rfl trialTwin_1201_50 trialTwin_1251_50
private theorem trialTwin_1301_25 : blockSum trialTwin 1301 25 = 2 := by decide +kernel
private theorem trialTwin_1326_25 : blockSum trialTwin 1326 25 = 0 := by decide +kernel
private theorem trialTwin_1301_50 : blockSum trialTwin 1301 50 = 2 := 
  joinBlocks trialTwin 1301 1326 25 25 50 2 0 2 rfl rfl rfl trialTwin_1301_25 trialTwin_1326_25
private theorem trialTwin_1351_25 : blockSum trialTwin 1351 25 = 0 := by decide +kernel
private theorem trialTwin_1376_25 : blockSum trialTwin 1376 25 = 0 := by decide +kernel
private theorem trialTwin_1351_50 : blockSum trialTwin 1351 50 = 0 := 
  joinBlocks trialTwin 1351 1376 25 25 50 0 0 0 rfl rfl rfl trialTwin_1351_25 trialTwin_1376_25
private theorem trialTwin_1301_100 : blockSum trialTwin 1301 100 = 2 := 
  joinBlocks trialTwin 1301 1351 50 50 100 2 0 2 rfl rfl rfl trialTwin_1301_50 trialTwin_1351_50
theorem trialTwin_1201_200 : blockSum trialTwin 1201 200 = 5 := 
  joinBlocks trialTwin 1201 1301 100 100 200 3 2 5 rfl rfl rfl trialTwin_1201_100 trialTwin_1301_100
end TwinBrunSieve.Certificate69

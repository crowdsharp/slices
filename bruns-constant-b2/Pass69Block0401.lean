import Pass69Join

namespace TwinBrunSieve.Certificate69
set_option maxHeartbeats 0
set_option maxRecDepth 100000

private theorem checkedCredit_401_25 : blockSum checkedCredit 401 25 = 10977265 := by decide +kernel
private theorem checkedCredit_426_25 : blockSum checkedCredit 426 25 = 9185489 := by decide +kernel
private theorem checkedCredit_401_50 : blockSum checkedCredit 401 50 = 20162754 := 
  joinBlocks checkedCredit 401 426 25 25 50 10977265 9185489 20162754 rfl rfl rfl checkedCredit_401_25 checkedCredit_426_25
private theorem checkedCredit_451_25 : blockSum checkedCredit 451 25 = 14641324 := by decide +kernel
private theorem checkedCredit_476_25 : blockSum checkedCredit 476 25 = 9082603 := by decide +kernel
private theorem checkedCredit_451_50 : blockSum checkedCredit 451 50 = 23723927 := 
  joinBlocks checkedCredit 451 476 25 25 50 14641324 9082603 23723927 rfl rfl rfl checkedCredit_451_25 checkedCredit_476_25
private theorem checkedCredit_401_100 : blockSum checkedCredit 401 100 = 43886681 := 
  joinBlocks checkedCredit 401 451 50 50 100 20162754 23723927 43886681 rfl rfl rfl checkedCredit_401_50 checkedCredit_451_50
private theorem checkedCredit_501_25 : blockSum checkedCredit 501 25 = 9241609 := by decide +kernel
private theorem checkedCredit_526_25 : blockSum checkedCredit 526 25 = 7434541 := by decide +kernel
private theorem checkedCredit_501_50 : blockSum checkedCredit 501 50 = 16676150 := 
  joinBlocks checkedCredit 501 526 25 25 50 9241609 7434541 16676150 rfl rfl rfl checkedCredit_501_25 checkedCredit_526_25
private theorem checkedCredit_551_25 : blockSum checkedCredit 551 25 = 7888209 := by decide +kernel
private theorem checkedCredit_576_25 : blockSum checkedCredit 576 25 = 11039888 := by decide +kernel
private theorem checkedCredit_551_50 : blockSum checkedCredit 551 50 = 18928097 := 
  joinBlocks checkedCredit 551 576 25 25 50 7888209 11039888 18928097 rfl rfl rfl checkedCredit_551_25 checkedCredit_576_25
private theorem checkedCredit_501_100 : blockSum checkedCredit 501 100 = 35604247 := 
  joinBlocks checkedCredit 501 551 50 50 100 16676150 18928097 35604247 rfl rfl rfl checkedCredit_501_50 checkedCredit_551_50
theorem checkedCredit_401_200 : blockSum checkedCredit 401 200 = 79490928 := 
  joinBlocks checkedCredit 401 501 100 100 200 43886681 35604247 79490928 rfl rfl rfl checkedCredit_401_100 checkedCredit_501_100
private theorem trialTwin_401_25 : blockSum trialTwin 401 25 = 1 := by decide +kernel
private theorem trialTwin_426_25 : blockSum trialTwin 426 25 = 1 := by decide +kernel
private theorem trialTwin_401_50 : blockSum trialTwin 401 50 = 2 := 
  joinBlocks trialTwin 401 426 25 25 50 1 1 2 rfl rfl rfl trialTwin_401_25 trialTwin_426_25
private theorem trialTwin_451_25 : blockSum trialTwin 451 25 = 1 := by decide +kernel
private theorem trialTwin_476_25 : blockSum trialTwin 476 25 = 0 := by decide +kernel
private theorem trialTwin_451_50 : blockSum trialTwin 451 50 = 1 := 
  joinBlocks trialTwin 451 476 25 25 50 1 0 1 rfl rfl rfl trialTwin_451_25 trialTwin_476_25
private theorem trialTwin_401_100 : blockSum trialTwin 401 100 = 3 := 
  joinBlocks trialTwin 401 451 50 50 100 2 1 3 rfl rfl rfl trialTwin_401_50 trialTwin_451_50
private theorem trialTwin_501_25 : blockSum trialTwin 501 25 = 1 := by decide +kernel
private theorem trialTwin_526_25 : blockSum trialTwin 526 25 = 0 := by decide +kernel
private theorem trialTwin_501_50 : blockSum trialTwin 501 50 = 1 := 
  joinBlocks trialTwin 501 526 25 25 50 1 0 1 rfl rfl rfl trialTwin_501_25 trialTwin_526_25
private theorem trialTwin_551_25 : blockSum trialTwin 551 25 = 1 := by decide +kernel
private theorem trialTwin_576_25 : blockSum trialTwin 576 25 = 1 := by decide +kernel
private theorem trialTwin_551_50 : blockSum trialTwin 551 50 = 2 := 
  joinBlocks trialTwin 551 576 25 25 50 1 1 2 rfl rfl rfl trialTwin_551_25 trialTwin_576_25
private theorem trialTwin_501_100 : blockSum trialTwin 501 100 = 3 := 
  joinBlocks trialTwin 501 551 50 50 100 1 2 3 rfl rfl rfl trialTwin_501_50 trialTwin_551_50
theorem trialTwin_401_200 : blockSum trialTwin 401 200 = 6 := 
  joinBlocks trialTwin 401 501 100 100 200 3 3 6 rfl rfl rfl trialTwin_401_100 trialTwin_501_100
end TwinBrunSieve.Certificate69

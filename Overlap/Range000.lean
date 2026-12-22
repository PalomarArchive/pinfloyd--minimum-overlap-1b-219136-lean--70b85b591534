module

public import Overlap.Block79

@[expose] public section

open Erdos36UpperBound Erdos36UpperBound.Direct Coefficients Coefficient79
namespace Complete
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem ok0 : checkTree (sliceBlockZip 258048 A B 0) 126 cap 11 = true := by
  decide +kernel

theorem ok1 : checkTree (sliceBlockZip 258048 A B 1) 126 cap 11 = true := by
  decide +kernel

theorem ok2 : checkTree (sliceBlockZip 258048 A B 2) 126 cap 11 = true := by
  decide +kernel

theorem ok3 : checkTree (sliceBlockZip 258048 A B 3) 126 cap 11 = true := by
  decide +kernel

theorem ok4 : checkTree (sliceBlockZip 258048 A B 4) 126 cap 11 = true := by
  decide +kernel

theorem ok5 : checkTree (sliceBlockZip 258048 A B 5) 126 cap 11 = true := by
  decide +kernel

theorem ok6 : checkTree (sliceBlockZip 258048 A B 6) 126 cap 11 = true := by
  decide +kernel

theorem ok7 : checkTree (sliceBlockZip 258048 A B 7) 126 cap 11 = true := by
  decide +kernel

theorem ok8 : checkTree (sliceBlockZip 258048 A B 8) 126 cap 11 = true := by
  decide +kernel

theorem ok9 : checkTree (sliceBlockZip 258048 A B 9) 126 cap 11 = true := by
  decide +kernel

theorem ok10 : checkTree (sliceBlockZip 258048 A B 10) 126 cap 11 = true := by
  decide +kernel
end Complete

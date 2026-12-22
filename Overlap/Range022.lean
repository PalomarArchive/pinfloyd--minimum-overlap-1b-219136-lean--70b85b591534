module

public import Overlap.Block79
import Overlap.Range011

@[expose] public section

open Erdos36UpperBound Erdos36UpperBound.Direct Coefficients Coefficient79
namespace Complete
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem ok22 : checkTree (sliceBlockZip 258048 A B 22) 126 cap 11 = true := by
  decide +kernel

theorem ok23 : checkTree (sliceBlockZip 258048 A B 23) 126 cap 11 = true := by
  decide +kernel

theorem ok24 : checkTree (sliceBlockZip 258048 A B 24) 126 cap 11 = true := by
  decide +kernel

theorem ok25 : checkTree (sliceBlockZip 258048 A B 25) 126 cap 11 = true := by
  decide +kernel

theorem ok26 : checkTree (sliceBlockZip 258048 A B 26) 126 cap 11 = true := by
  decide +kernel

theorem ok27 : checkTree (sliceBlockZip 258048 A B 27) 126 cap 11 = true := by
  decide +kernel

theorem ok28 : checkTree (sliceBlockZip 258048 A B 28) 126 cap 11 = true := by
  decide +kernel

theorem ok29 : checkTree (sliceBlockZip 258048 A B 29) 126 cap 11 = true := by
  decide +kernel

theorem ok30 : checkTree (sliceBlockZip 258048 A B 30) 126 cap 11 = true := by
  decide +kernel

theorem ok31 : checkTree (sliceBlockZip 258048 A B 31) 126 cap 11 = true := by
  decide +kernel

theorem ok32 : checkTree (sliceBlockZip 258048 A B 32) 126 cap 11 = true := by
  decide +kernel
end Complete

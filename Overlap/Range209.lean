module

public import Overlap.Block79
import Overlap.Range198

@[expose] public section

open Erdos36UpperBound Erdos36UpperBound.Direct Coefficients Coefficient79
namespace Complete
set_option Elab.async false
set_option maxHeartbeats 1000000000
set_option maxRecDepth 100000

theorem ok209 : checkTree (sliceBlockZip 258048 A B 209) 126 cap 11 = true := by
  decide +kernel

theorem ok210 : checkTree (sliceBlockZip 258048 A B 210) 126 cap 11 = true := by
  decide +kernel

theorem ok211 : checkTree (sliceBlockZip 258048 A B 211) 126 cap 11 = true := by
  decide +kernel

theorem ok212 : checkTree (sliceBlockZip 258048 A B 212) 126 cap 11 = true := by
  decide +kernel

theorem ok213 : checkTree (sliceBlockZip 258048 A B 213) 126 cap 11 = true := by
  decide +kernel
end Complete

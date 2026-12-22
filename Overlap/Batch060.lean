module

public import Overlap.Batch050

@[expose] public section
noncomputable section
namespace InputRows
open Coefficients
set_option maxHeartbeats 1000000000
set_option Elab.async false
set_option maxRecDepth 12000

theorem checked60 : summarize (row a60) = ⟨2048, true, 17132456275689021131, a60, b46⟩ :=
  certified a60 b46 17132456275689021131 (by decide +kernel)

theorem checked61 : summarize (row a61) = ⟨2048, true, 13436403895109277270, a61, b45⟩ :=
  certified a61 b45 13436403895109277270 (by decide +kernel)

theorem checked62 : summarize (row a62) = ⟨2048, true, 16399356565827135383, a62, b44⟩ :=
  certified a62 b44 16399356565827135383 (by decide +kernel)

theorem checked63 : summarize (row a63) = ⟨2048, true, 12249455365997492358, a63, b43⟩ :=
  certified a63 b43 12249455365997492358 (by decide +kernel)

theorem checked64 : summarize (row a64) = ⟨2048, true, 12311738029134338716, a64, b42⟩ :=
  certified a64 b42 12311738029134338716 (by decide +kernel)

theorem checked65 : summarize (row a65) = ⟨2048, true, 16331245372755485984, a65, b41⟩ :=
  certified a65 b41 16331245372755485984 (by decide +kernel)

theorem checked66 : summarize (row a66) = ⟨2048, true, 13755810476586069820, a66, b40⟩ :=
  certified a66 b40 13755810476586069820 (by decide +kernel)

theorem checked67 : summarize (row a67) = ⟨2048, true, 13517943326143169966, a67, b39⟩ :=
  certified a67 b39 13517943326143169966 (by decide +kernel)

theorem checked68 : summarize (row a68) = ⟨2048, true, 13046540641717059268, a68, b38⟩ :=
  certified a68 b38 13046540641717059268 (by decide +kernel)

theorem checked69 : summarize (row a69) = ⟨2048, true, 14890695852703264063, a69, b37⟩ :=
  certified a69 b37 14890695852703264063 (by decide +kernel)

end InputRows

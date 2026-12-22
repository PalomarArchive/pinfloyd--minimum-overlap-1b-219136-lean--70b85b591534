module

public import Overlap.Batch010

@[expose] public section
noncomputable section
namespace InputRows
open Coefficients
set_option maxHeartbeats 1000000000
set_option Elab.async false
set_option maxRecDepth 12000

theorem checked20 : summarize (row a20) = ⟨2048, true, 303722052992886162, a20, b86⟩ :=
  certified a20 b86 303722052992886162 (by decide +kernel)

theorem checked21 : summarize (row a21) = ⟨2048, true, 297465441214791412, a21, b85⟩ :=
  certified a21 b85 297465441214791412 (by decide +kernel)

theorem checked22 : summarize (row a22) = ⟨2048, true, 40287462991624482, a22, b84⟩ :=
  certified a22 b84 40287462991624482 (by decide +kernel)

theorem checked23 : summarize (row a23) = ⟨2048, true, 7698223771143038471, a23, b83⟩ :=
  certified a23 b83 7698223771143038471 (by decide +kernel)

theorem checked24 : summarize (row a24) = ⟨2048, true, 18022579345530121104, a24, b82⟩ :=
  certified a24 b82 18022579345530121104 (by decide +kernel)

theorem checked25 : summarize (row a25) = ⟨2048, true, 18446744073702511946, a25, b81⟩ :=
  certified a25 b81 18446744073702511946 (by decide +kernel)

theorem checked26 : summarize (row a26) = ⟨2048, true, 6708539976245027837, a26, b80⟩ :=
  certified a26 b80 6708539976245027837 (by decide +kernel)

theorem checked27 : summarize (row a27) = ⟨2048, true, 2648258195540104114, a27, b79⟩ :=
  certified a27 b79 2648258195540104114 (by decide +kernel)

theorem checked28 : summarize (row a28) = ⟨2048, true, 9293237125826144822, a28, b78⟩ :=
  certified a28 b78 9293237125826144822 (by decide +kernel)

theorem checked29 : summarize (row a29) = ⟨2048, true, 15618711220221209021, a29, b77⟩ :=
  certified a29 b77 15618711220221209021 (by decide +kernel)

end InputRows

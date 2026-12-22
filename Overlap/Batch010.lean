module

public import Overlap.Batch000

@[expose] public section
noncomputable section
namespace InputRows
open Coefficients
set_option maxHeartbeats 1000000000
set_option Elab.async false
set_option maxRecDepth 12000

theorem checked10 : summarize (row a10) = ⟨2048, true, 13170, a10, b96⟩ :=
  certified a10 b96 13170 (by decide +kernel)

theorem checked11 : summarize (row a11) = ⟨2048, true, 288877613728752236, a11, b95⟩ :=
  certified a11 b95 288877613728752236 (by decide +kernel)

theorem checked12 : summarize (row a12) = ⟨2048, true, 4119413364804176396, a12, b94⟩ :=
  certified a12 b94 4119413364804176396 (by decide +kernel)

theorem checked13 : summarize (row a13) = ⟨2048, true, 11266376579842111961, a13, b93⟩ :=
  certified a13 b93 11266376579842111961 (by decide +kernel)

theorem checked14 : summarize (row a14) = ⟨2048, true, 9739864307251455399, a14, b92⟩ :=
  certified a14 b92 9739864307251455399 (by decide +kernel)

theorem checked15 : summarize (row a15) = ⟨2048, true, 18119099572734916856, a15, b91⟩ :=
  certified a15 b91 18119099572734916856 (by decide +kernel)

theorem checked16 : summarize (row a16) = ⟨2048, true, 16742153163743300222, a16, b90⟩ :=
  certified a16 b90 16742153163743300222 (by decide +kernel)

theorem checked17 : summarize (row a17) = ⟨2048, true, 14575484980842243608, a17, b89⟩ :=
  certified a17 b89 14575484980842243608 (by decide +kernel)

theorem checked18 : summarize (row a18) = ⟨2048, true, 12813607340526052971, a18, b88⟩ :=
  certified a18 b88 12813607340526052971 (by decide +kernel)

theorem checked19 : summarize (row a19) = ⟨2048, true, 3452583668695561159, a19, b87⟩ :=
  certified a19 b87 3452583668695561159 (by decide +kernel)

end InputRows

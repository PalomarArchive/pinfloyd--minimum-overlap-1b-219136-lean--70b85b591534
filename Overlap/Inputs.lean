module

public import Overlap.Batch100

@[expose] public section
noncomputable section
namespace InputRows
open Coefficients
set_option maxHeartbeats 1000000000
set_option Elab.async false
set_option maxRecDepth 12000

noncomputable def table : List Summary :=
  [⟨2048, true, 0, a0, b106⟩,
   ⟨2048, true, 0, a1, b105⟩,
   ⟨2048, true, 0, a2, b104⟩,
   ⟨2048, true, 0, a3, b103⟩,
   ⟨2048, true, 0, a4, b102⟩,
   ⟨2048, true, 0, a5, b101⟩,
   ⟨2048, true, 0, a6, b100⟩,
   ⟨2048, true, 3786712, a7, b99⟩,
   ⟨2048, true, 0, a8, b98⟩,
   ⟨2048, true, 108, a9, b97⟩,
   ⟨2048, true, 13170, a10, b96⟩,
   ⟨2048, true, 288877613728752236, a11, b95⟩,
   ⟨2048, true, 4119413364804176396, a12, b94⟩,
   ⟨2048, true, 11266376579842111961, a13, b93⟩,
   ⟨2048, true, 9739864307251455399, a14, b92⟩,
   ⟨2048, true, 18119099572734916856, a15, b91⟩,
   ⟨2048, true, 16742153163743300222, a16, b90⟩,
   ⟨2048, true, 14575484980842243608, a17, b89⟩,
   ⟨2048, true, 12813607340526052971, a18, b88⟩,
   ⟨2048, true, 3452583668695561159, a19, b87⟩,
   ⟨2048, true, 303722052992886162, a20, b86⟩,
   ⟨2048, true, 297465441214791412, a21, b85⟩,
   ⟨2048, true, 40287462991624482, a22, b84⟩,
   ⟨2048, true, 7698223771143038471, a23, b83⟩,
   ⟨2048, true, 18022579345530121104, a24, b82⟩,
   ⟨2048, true, 18446744073702511946, a25, b81⟩,
   ⟨2048, true, 6708539976245027837, a26, b80⟩,
   ⟨2048, true, 2648258195540104114, a27, b79⟩,
   ⟨2048, true, 9293237125826144822, a28, b78⟩,
   ⟨2048, true, 15618711220221209021, a29, b77⟩,
   ⟨2048, true, 18098007440226805540, a30, b76⟩,
   ⟨2048, true, 9753499317478778051, a31, b75⟩,
   ⟨2048, true, 6864925302934821553, a32, b74⟩,
   ⟨2048, true, 9084221305917564003, a33, b73⟩,
   ⟨2048, true, 8854897431425446670, a34, b72⟩,
   ⟨2048, true, 8337860825362037337, a35, b71⟩,
   ⟨2048, true, 9921271198338922094, a36, b70⟩,
   ⟨2048, true, 14892888816797548669, a37, b69⟩,
   ⟨2048, true, 13035970068003261559, a38, b68⟩,
   ⟨2048, true, 13515533919399225139, a39, b67⟩,
   ⟨2048, true, 13766610352032712977, a40, b66⟩,
   ⟨2048, true, 15816363741396298270, a41, b65⟩,
   ⟨2048, true, 12842348500553046944, a42, b64⟩,
   ⟨2048, true, 12221445716231468084, a43, b63⟩,
   ⟨2048, true, 16169856287455706625, a44, b62⟩,
   ⟨2048, true, 15424704914005046624, a45, b61⟩,
   ⟨2048, true, 9508055902490232484, a46, b60⟩,
   ⟨2048, true, 17650415610699384754, a47, b59⟩,
   ⟨2048, true, 18265828368415279132, a48, b58⟩,
   ⟨2048, true, 18391330554003479673, a49, b57⟩,
   ⟨2048, true, 16503376481731450078, a50, b56⟩,
   ⟨2048, true, 18446744073705926612, a51, b55⟩,
   ⟨2048, true, 18446744073708510629, a52, b54⟩,
   ⟨2048, true, 18446743716773969695, a53, b53⟩,
   ⟨2048, true, 18446744073708858942, a54, b52⟩,
   ⟨2048, true, 18446744073707262246, a55, b51⟩,
   ⟨2048, true, 11047351846759725828, a56, b50⟩,
   ⟨2048, true, 15116545041688318418, a57, b49⟩,
   ⟨2048, true, 18323697325237221699, a58, b48⟩,
   ⟨2048, true, 16883281665548210385, a59, b47⟩,
   ⟨2048, true, 17132456275689021131, a60, b46⟩,
   ⟨2048, true, 13436403895109277270, a61, b45⟩,
   ⟨2048, true, 16399356565827135383, a62, b44⟩,
   ⟨2048, true, 12249455365997492358, a63, b43⟩,
   ⟨2048, true, 12311738029134338716, a64, b42⟩,
   ⟨2048, true, 16331245372755485984, a65, b41⟩,
   ⟨2048, true, 13755810476586069820, a66, b40⟩,
   ⟨2048, true, 13517943326143169966, a67, b39⟩,
   ⟨2048, true, 13046540641717059268, a68, b38⟩,
   ⟨2048, true, 14890695852703264063, a69, b37⟩,
   ⟨2048, true, 9921284057555887498, a70, b36⟩,
   ⟨2048, true, 8292327293780405971, a71, b35⟩,
   ⟨2048, true, 8900430963148789487, a72, b34⟩,
   ⟨2048, true, 9084221305796467002, a73, b33⟩,
   ⟨2048, true, 6864925302909658377, a74, b32⟩,
   ⟨2048, true, 9753499317448417226, a75, b31⟩,
   ⟨2048, true, 18098007440264549961, a76, b30⟩,
   ⟨2048, true, 15618711220232284355, a77, b29⟩,
   ⟨2048, true, 9293237125818318249, a78, b28⟩,
   ⟨2048, true, 2648258195542061925, a79, b27⟩,
   ⟨2048, true, 6708539976238168064, a80, b26⟩,
   ⟨2048, true, 18446744073704028992, a81, b25⟩,
   ⟨2048, true, 18022579345528814113, a82, b24⟩,
   ⟨2048, true, 7698223771141207100, a83, b23⟩,
   ⟨2048, true, 40287462986492171, a84, b22⟩,
   ⟨2048, true, 297465441223128696, a85, b21⟩,
   ⟨2048, true, 303722053019656603, a86, b20⟩,
   ⟨2048, true, 3452852723248553286, a87, b19⟩,
   ⟨2048, true, 12813338285948500549, a88, b18⟩,
   ⟨2048, true, 14575484980843372510, a89, b17⟩,
   ⟨2048, true, 16742153163741835500, a90, b16⟩,
   ⟨2048, true, 18119099572771513677, a91, b15⟩,
   ⟨2048, true, 9739864307194720032, a92, b14⟩,
   ⟨2048, true, 11266376579843826316, a93, b13⟩,
   ⟨2048, true, 4121052138151018374, a94, b12⟩,
   ⟨2048, true, 287238840396483525, a95, b11⟩,
   ⟨2048, true, 517724, a96, b10⟩,
   ⟨2048, true, 128, a97, b9⟩,
   ⟨2048, true, 1363, a98, b8⟩,
   ⟨2048, true, 3666041, a99, b7⟩,
   ⟨2048, true, 1799, a100, b6⟩,
   ⟨2048, true, 0, a101, b5⟩,
   ⟨2048, true, 0, a102, b4⟩,
   ⟨2048, true, 0, a103, b3⟩,
   ⟨2048, true, 0, a104, b2⟩,
   ⟨2048, true, 0, a105, b1⟩,
   ⟨2048, true, 0, a106, b0⟩]

theorem summaries : rows.map summarize = table := by
  simp only [rows, A, List.map_cons, List.map_nil, checked0, checked1, checked2, checked3, checked4, checked5, checked6, checked7, checked8, checked9, checked10, checked11, checked12, checked13, checked14, checked15, checked16, checked17, checked18, checked19, checked20, checked21, checked22, checked23, checked24, checked25, checked26, checked27, checked28, checked29, checked30, checked31, checked32, checked33, checked34, checked35, checked36, checked37, checked38, checked39, checked40, checked41, checked42, checked43, checked44, checked45, checked46, checked47, checked48, checked49, checked50, checked51, checked52, checked53, checked54, checked55, checked56, checked57, checked58, checked59, checked60, checked61, checked62, checked63, checked64, checked65, checked66, checked67, checked68, checked69, checked70, checked71, checked72, checked73, checked74, checked75, checked76, checked77, checked78, checked79, checked80, checked81, checked82, checked83, checked84, checked85, checked86, checked87, checked88, checked89, checked90, checked91, checked92, checked93, checked94, checked95, checked96, checked97, checked98, checked99, checked100, checked101, checked102, checked103, checked104, checked105, checked106]
  rfl

theorem lengths : rows.map List.length = List.replicate 107 2048 := by
  have h := congrArg (List.map Summary.count) summaries
  rw [List.map_map] at h
  exact h

theorem a_ok : rows.map front = A := by
  have h := congrArg (List.map Summary.left) summaries
  rw [List.map_map] at h
  exact h

theorem b_ok : (rows.map back).reverse = B := by
  have h := congrArg (List.map Summary.right) summaries
  rw [List.map_map] at h
  exact congrArg List.reverse h

end InputRows

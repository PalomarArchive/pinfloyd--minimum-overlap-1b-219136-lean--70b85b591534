module
import all Init.Prelude
import all Init.Data.Repr
import all Init.Data.List.Basic

public import Overlap.TextPart00
public import Overlap.TextPart01
public import Overlap.TextPart02
public import Overlap.TextPart03
public import Overlap.TextPart04
public import Overlap.TextPart05
public import Overlap.TextPart06
public import Overlap.TextPart07
public import Overlap.TextPart08
public import Overlap.TextPart09
public import Overlap.TextPart10
public import Overlap.TextPart11
public import Overlap.TextPart12
public import Overlap.TextPart13
public import Overlap.TextPart14
public import Overlap.TextPart15
public import Overlap.TextPart16
public import Overlap.TextPart17
public import Overlap.TextPart18
public import Overlap.TextPart19
public import Overlap.TextPart20
public import Overlap.TextPart21
public import Overlap.TextPart22
public import Overlap.TextPart23
public import Overlap.TextPart24
public import Overlap.TextPart25
public import Overlap.TextPart26

@[expose] public section

open DecimalProof
noncomputable section
set_option maxRecDepth 16000000
set_option maxHeartbeats 1000000000
set_option linter.unusedVariables false
namespace TextFull
def inputText : String := include_str "../heights.txt"
def ns34 : List Nat := TextPart01.ns8192_16384 ++ TextPart02.ns16384_24576
def cs34 : List Char → List Char := fun t => TextPart01.cs8192_16384 (TextPart02.cs16384_24576 t)
theorem ok34 : Good ns34 cs34 16384 := pair TextPart01.ok8192_16384 TextPart02.ok16384_24576
def ns37 : List Nat := TextPart00.ns0_8192 ++ ns34
def cs37 : List Char → List Char := fun t => TextPart00.cs0_8192 (cs34 t)
theorem ok37 : Good ns37 cs37 24576 := pair TextPart00.ok0_8192 ok34
def ns40 : List Nat := TextPart04.ns32768_40960 ++ TextPart05.ns40960_49152
def cs40 : List Char → List Char := fun t => TextPart04.cs32768_40960 (TextPart05.cs40960_49152 t)
theorem ok40 : Good ns40 cs40 16384 := pair TextPart04.ok32768_40960 TextPart05.ok40960_49152
def ns43 : List Nat := TextPart03.ns24576_32768 ++ ns40
def cs43 : List Char → List Char := fun t => TextPart03.cs24576_32768 (cs40 t)
theorem ok43 : Good ns43 cs43 24576 := pair TextPart03.ok24576_32768 ok40
def ns46 : List Nat := ns37 ++ ns43
def cs46 : List Char → List Char := fun t => cs37 (cs43 t)
theorem ok46 : Good ns46 cs46 49152 := pair ok37 ok43
def ns49 : List Nat := TextPart07.ns57344_65536 ++ TextPart08.ns65536_73728
def cs49 : List Char → List Char := fun t => TextPart07.cs57344_65536 (TextPart08.cs65536_73728 t)
theorem ok49 : Good ns49 cs49 16384 := pair TextPart07.ok57344_65536 TextPart08.ok65536_73728
def ns52 : List Nat := TextPart06.ns49152_57344 ++ ns49
def cs52 : List Char → List Char := fun t => TextPart06.cs49152_57344 (cs49 t)
theorem ok52 : Good ns52 cs52 24576 := pair TextPart06.ok49152_57344 ok49
def ns55 : List Nat := TextPart09.ns73728_81920 ++ TextPart10.ns81920_90112
def cs55 : List Char → List Char := fun t => TextPart09.cs73728_81920 (TextPart10.cs81920_90112 t)
theorem ok55 : Good ns55 cs55 16384 := pair TextPart09.ok73728_81920 TextPart10.ok81920_90112
def ns58 : List Nat := TextPart11.ns90112_98304 ++ TextPart12.ns98304_106496
def cs58 : List Char → List Char := fun t => TextPart11.cs90112_98304 (TextPart12.cs98304_106496 t)
theorem ok58 : Good ns58 cs58 16384 := pair TextPart11.ok90112_98304 TextPart12.ok98304_106496
def ns61 : List Nat := ns55 ++ ns58
def cs61 : List Char → List Char := fun t => cs55 (cs58 t)
theorem ok61 : Good ns61 cs61 32768 := pair ok55 ok58
def ns64 : List Nat := ns52 ++ ns61
def cs64 : List Char → List Char := fun t => cs52 (cs61 t)
theorem ok64 : Good ns64 cs64 57344 := pair ok52 ok61
def ns67 : List Nat := ns46 ++ ns64
def cs67 : List Char → List Char := fun t => cs46 (cs64 t)
theorem ok67 : Good ns67 cs67 106496 := pair ok46 ok64
def ns70 : List Nat := TextPart14.ns114688_122880 ++ TextPart15.ns122880_131072
def cs70 : List Char → List Char := fun t => TextPart14.cs114688_122880 (TextPart15.cs122880_131072 t)
theorem ok70 : Good ns70 cs70 16384 := pair TextPart14.ok114688_122880 TextPart15.ok122880_131072
def ns73 : List Nat := TextPart13.ns106496_114688 ++ ns70
def cs73 : List Char → List Char := fun t => TextPart13.cs106496_114688 (cs70 t)
theorem ok73 : Good ns73 cs73 24576 := pair TextPart13.ok106496_114688 ok70
def ns76 : List Nat := TextPart16.ns131072_139264 ++ TextPart17.ns139264_147456
def cs76 : List Char → List Char := fun t => TextPart16.cs131072_139264 (TextPart17.cs139264_147456 t)
theorem ok76 : Good ns76 cs76 16384 := pair TextPart16.ok131072_139264 TextPart17.ok139264_147456
def ns79 : List Nat := TextPart18.ns147456_155648 ++ TextPart19.ns155648_163840
def cs79 : List Char → List Char := fun t => TextPart18.cs147456_155648 (TextPart19.cs155648_163840 t)
theorem ok79 : Good ns79 cs79 16384 := pair TextPart18.ok147456_155648 TextPart19.ok155648_163840
def ns82 : List Nat := ns76 ++ ns79
def cs82 : List Char → List Char := fun t => cs76 (cs79 t)
theorem ok82 : Good ns82 cs82 32768 := pair ok76 ok79
def ns85 : List Nat := ns73 ++ ns82
def cs85 : List Char → List Char := fun t => cs73 (cs82 t)
theorem ok85 : Good ns85 cs85 57344 := pair ok73 ok82
def ns88 : List Nat := TextPart21.ns172032_180224 ++ TextPart22.ns180224_188416
def cs88 : List Char → List Char := fun t => TextPart21.cs172032_180224 (TextPart22.cs180224_188416 t)
theorem ok88 : Good ns88 cs88 16384 := pair TextPart21.ok172032_180224 TextPart22.ok180224_188416
def ns91 : List Nat := TextPart20.ns163840_172032 ++ ns88
def cs91 : List Char → List Char := fun t => TextPart20.cs163840_172032 (cs88 t)
theorem ok91 : Good ns91 cs91 24576 := pair TextPart20.ok163840_172032 ok88
def ns94 : List Nat := TextPart23.ns188416_196608 ++ TextPart24.ns196608_204800
def cs94 : List Char → List Char := fun t => TextPart23.cs188416_196608 (TextPart24.cs196608_204800 t)
theorem ok94 : Good ns94 cs94 16384 := pair TextPart23.ok188416_196608 TextPart24.ok196608_204800
def ns97 : List Nat := TextPart25.ns204800_212992 ++ TextPart26.ns212992_219136
def cs97 : List Char → List Char := fun t => TextPart25.cs204800_212992 (TextPart26.cs212992_219136 t)
theorem ok97 : Good ns97 cs97 14336 := pair TextPart25.ok204800_212992 TextPart26.ok212992_219136
def ns100 : List Nat := ns94 ++ ns97
def cs100 : List Char → List Char := fun t => cs94 (cs97 t)
theorem ok100 : Good ns100 cs100 30720 := pair ok94 ok97
def ns103 : List Nat := ns91 ++ ns100
def cs103 : List Char → List Char := fun t => cs91 (cs100 t)
theorem ok103 : Good ns103 cs103 55296 := pair ok91 ok100
def ns106 : List Nat := ns85 ++ ns103
def cs106 : List Char → List Char := fun t => cs85 (cs103 t)
theorem ok106 : Good ns106 cs106 112640 := pair ok85 ok103
def ns109 : List Nat := ns67 ++ ns106
def cs109 : List Char → List Char := fun t => cs67 (cs106 t)
theorem ok109 : Good ns109 cs109 219136 := pair ok67 ok106
def heights := ns109
theorem all_chars : String.ofList (cs109 []) = inputText := by check_refl
theorem exact_file : ∃ q : Fin 219136 → Nat, List.ofFn q = heights ∧
    String.join ((List.ofFn q).map (fun a => toString a ++ "\n")) = inputText :=
  finish ok109 all_chars
end TextFull
end

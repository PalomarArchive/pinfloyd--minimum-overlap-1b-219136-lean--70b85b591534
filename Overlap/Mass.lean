module
import all Init.Prelude
import all Init.Data.Repr
import all Init.Data.List.Basic

public import Overlap.Inputs
public import Overlap.Statements

@[expose] public section

open InputRows
namespace Complete

set_option maxRecDepth 150000
set_option maxHeartbeats 100000000
def rowGood (xs : List Nat) (s : Nat) : Prop :=
  xs.all (fun v => decide (v ≤ 9007199254740992)) = true ∧ xs.sum = s

theorem plusRow {xs ys : List Nat} {a b : Nat} (p : rowGood xs a) (q : rowGood ys b) :
    rowGood (xs ++ ys) (a+b) := by
  exact ⟨by rw [List.all_append, p.1, q.1]; rfl, by rw [List.sum_append, p.2, q.2]⟩

theorem row0 : rowGood x0 0 := ⟨by check_refl, by check_refl⟩
theorem row1 : rowGood x1 0 := ⟨by check_refl, by check_refl⟩
theorem row2 : rowGood x2 0 := ⟨by check_refl, by check_refl⟩
theorem row3 : rowGood x3 0 := ⟨by check_refl, by check_refl⟩
theorem row4 : rowGood x4 0 := ⟨by check_refl, by check_refl⟩
theorem row5 : rowGood x5 0 := ⟨by check_refl, by check_refl⟩
theorem row6 : rowGood x6 0 := ⟨by check_refl, by check_refl⟩
theorem row7 : rowGood x7 3786712 := ⟨by check_refl, by check_refl⟩
theorem row8 : rowGood x8 0 := ⟨by check_refl, by check_refl⟩
theorem row9 : rowGood x9 108 := ⟨by check_refl, by check_refl⟩
theorem row10 : rowGood x10 13170 := ⟨by check_refl, by check_refl⟩
theorem row11 : rowGood x11 288877613728752236 := ⟨by check_refl, by check_refl⟩
theorem row12 : rowGood x12 4119413364804176396 := ⟨by check_refl, by check_refl⟩
theorem row13 : rowGood x13 11266376579842111961 := ⟨by check_refl, by check_refl⟩
theorem row14 : rowGood x14 9739864307251455399 := ⟨by check_refl, by check_refl⟩
theorem row15 : rowGood x15 18119099572734916856 := ⟨by check_refl, by check_refl⟩
theorem row16 : rowGood x16 16742153163743300222 := ⟨by check_refl, by check_refl⟩
theorem row17 : rowGood x17 14575484980842243608 := ⟨by check_refl, by check_refl⟩
theorem row18 : rowGood x18 12813607340526052971 := ⟨by check_refl, by check_refl⟩
theorem row19 : rowGood x19 3452583668695561159 := ⟨by check_refl, by check_refl⟩
theorem row20 : rowGood x20 303722052992886162 := ⟨by check_refl, by check_refl⟩
theorem row21 : rowGood x21 297465441214791412 := ⟨by check_refl, by check_refl⟩
theorem row22 : rowGood x22 40287462991624482 := ⟨by check_refl, by check_refl⟩
theorem row23 : rowGood x23 7698223771143038471 := ⟨by check_refl, by check_refl⟩
theorem row24 : rowGood x24 18022579345530121104 := ⟨by check_refl, by check_refl⟩
theorem row25 : rowGood x25 18446744073702511946 := ⟨by check_refl, by check_refl⟩
theorem row26 : rowGood x26 6708539976245027837 := ⟨by check_refl, by check_refl⟩
theorem row27 : rowGood x27 2648258195540104114 := ⟨by check_refl, by check_refl⟩
theorem row28 : rowGood x28 9293237125826144822 := ⟨by check_refl, by check_refl⟩
theorem row29 : rowGood x29 15618711220221209021 := ⟨by check_refl, by check_refl⟩
theorem row30 : rowGood x30 18098007440226805540 := ⟨by check_refl, by check_refl⟩
theorem row31 : rowGood x31 9753499317478778051 := ⟨by check_refl, by check_refl⟩
theorem row32 : rowGood x32 6864925302934821553 := ⟨by check_refl, by check_refl⟩
theorem row33 : rowGood x33 9084221305917564003 := ⟨by check_refl, by check_refl⟩
theorem row34 : rowGood x34 8854897431425446670 := ⟨by check_refl, by check_refl⟩
theorem row35 : rowGood x35 8337860825362037337 := ⟨by check_refl, by check_refl⟩
theorem row36 : rowGood x36 9921271198338922094 := ⟨by check_refl, by check_refl⟩
theorem row37 : rowGood x37 14892888816797548669 := ⟨by check_refl, by check_refl⟩
theorem row38 : rowGood x38 13035970068003261559 := ⟨by check_refl, by check_refl⟩
theorem row39 : rowGood x39 13515533919399225139 := ⟨by check_refl, by check_refl⟩
theorem row40 : rowGood x40 13766610352032712977 := ⟨by check_refl, by check_refl⟩
theorem row41 : rowGood x41 15816363741396298270 := ⟨by check_refl, by check_refl⟩
theorem row42 : rowGood x42 12842348500553046944 := ⟨by check_refl, by check_refl⟩
theorem row43 : rowGood x43 12221445716231468084 := ⟨by check_refl, by check_refl⟩
theorem row44 : rowGood x44 16169856287455706625 := ⟨by check_refl, by check_refl⟩
theorem row45 : rowGood x45 15424704914005046624 := ⟨by check_refl, by check_refl⟩
theorem row46 : rowGood x46 9508055902490232484 := ⟨by check_refl, by check_refl⟩
theorem row47 : rowGood x47 17650415610699384754 := ⟨by check_refl, by check_refl⟩
theorem row48 : rowGood x48 18265828368415279132 := ⟨by check_refl, by check_refl⟩
theorem row49 : rowGood x49 18391330554003479673 := ⟨by check_refl, by check_refl⟩
theorem row50 : rowGood x50 16503376481731450078 := ⟨by check_refl, by check_refl⟩
theorem row51 : rowGood x51 18446744073705926612 := ⟨by check_refl, by check_refl⟩
theorem row52 : rowGood x52 18446744073708510629 := ⟨by check_refl, by check_refl⟩
theorem row53 : rowGood x53 18446743716773969695 := ⟨by check_refl, by check_refl⟩
theorem row54 : rowGood x54 18446744073708858942 := ⟨by check_refl, by check_refl⟩
theorem row55 : rowGood x55 18446744073707262246 := ⟨by check_refl, by check_refl⟩
theorem row56 : rowGood x56 11047351846759725828 := ⟨by check_refl, by check_refl⟩
theorem row57 : rowGood x57 15116545041688318418 := ⟨by check_refl, by check_refl⟩
theorem row58 : rowGood x58 18323697325237221699 := ⟨by check_refl, by check_refl⟩
theorem row59 : rowGood x59 16883281665548210385 := ⟨by check_refl, by check_refl⟩
theorem row60 : rowGood x60 17132456275689021131 := ⟨by check_refl, by check_refl⟩
theorem row61 : rowGood x61 13436403895109277270 := ⟨by check_refl, by check_refl⟩
theorem row62 : rowGood x62 16399356565827135383 := ⟨by check_refl, by check_refl⟩
theorem row63 : rowGood x63 12249455365997492358 := ⟨by check_refl, by check_refl⟩
theorem row64 : rowGood x64 12311738029134338716 := ⟨by check_refl, by check_refl⟩
theorem row65 : rowGood x65 16331245372755485984 := ⟨by check_refl, by check_refl⟩
theorem row66 : rowGood x66 13755810476586069820 := ⟨by check_refl, by check_refl⟩
theorem row67 : rowGood x67 13517943326143169966 := ⟨by check_refl, by check_refl⟩
theorem row68 : rowGood x68 13046540641717059268 := ⟨by check_refl, by check_refl⟩
theorem row69 : rowGood x69 14890695852703264063 := ⟨by check_refl, by check_refl⟩
theorem row70 : rowGood x70 9921284057555887498 := ⟨by check_refl, by check_refl⟩
theorem row71 : rowGood x71 8292327293780405971 := ⟨by check_refl, by check_refl⟩
theorem row72 : rowGood x72 8900430963148789487 := ⟨by check_refl, by check_refl⟩
theorem row73 : rowGood x73 9084221305796467002 := ⟨by check_refl, by check_refl⟩
theorem row74 : rowGood x74 6864925302909658377 := ⟨by check_refl, by check_refl⟩
theorem row75 : rowGood x75 9753499317448417226 := ⟨by check_refl, by check_refl⟩
theorem row76 : rowGood x76 18098007440264549961 := ⟨by check_refl, by check_refl⟩
theorem row77 : rowGood x77 15618711220232284355 := ⟨by check_refl, by check_refl⟩
theorem row78 : rowGood x78 9293237125818318249 := ⟨by check_refl, by check_refl⟩
theorem row79 : rowGood x79 2648258195542061925 := ⟨by check_refl, by check_refl⟩
theorem row80 : rowGood x80 6708539976238168064 := ⟨by check_refl, by check_refl⟩
theorem row81 : rowGood x81 18446744073704028992 := ⟨by check_refl, by check_refl⟩
theorem row82 : rowGood x82 18022579345528814113 := ⟨by check_refl, by check_refl⟩
theorem row83 : rowGood x83 7698223771141207100 := ⟨by check_refl, by check_refl⟩
theorem row84 : rowGood x84 40287462986492171 := ⟨by check_refl, by check_refl⟩
theorem row85 : rowGood x85 297465441223128696 := ⟨by check_refl, by check_refl⟩
theorem row86 : rowGood x86 303722053019656603 := ⟨by check_refl, by check_refl⟩
theorem row87 : rowGood x87 3452852723248553286 := ⟨by check_refl, by check_refl⟩
theorem row88 : rowGood x88 12813338285948500549 := ⟨by check_refl, by check_refl⟩
theorem row89 : rowGood x89 14575484980843372510 := ⟨by check_refl, by check_refl⟩
theorem row90 : rowGood x90 16742153163741835500 := ⟨by check_refl, by check_refl⟩
theorem row91 : rowGood x91 18119099572771513677 := ⟨by check_refl, by check_refl⟩
theorem row92 : rowGood x92 9739864307194720032 := ⟨by check_refl, by check_refl⟩
theorem row93 : rowGood x93 11266376579843826316 := ⟨by check_refl, by check_refl⟩
theorem row94 : rowGood x94 4121052138151018374 := ⟨by check_refl, by check_refl⟩
theorem row95 : rowGood x95 287238840396483525 := ⟨by check_refl, by check_refl⟩
theorem row96 : rowGood x96 517724 := ⟨by check_refl, by check_refl⟩
theorem row97 : rowGood x97 128 := ⟨by check_refl, by check_refl⟩
theorem row98 : rowGood x98 1363 := ⟨by check_refl, by check_refl⟩
theorem row99 : rowGood x99 3666041 := ⟨by check_refl, by check_refl⟩
theorem row100 : rowGood x100 1799 := ⟨by check_refl, by check_refl⟩
theorem row101 : rowGood x101 0 := ⟨by check_refl, by check_refl⟩
theorem row102 : rowGood x102 0 := ⟨by check_refl, by check_refl⟩
theorem row103 : rowGood x103 0 := ⟨by check_refl, by check_refl⟩
theorem row104 : rowGood x104 0 := ⟨by check_refl, by check_refl⟩
theorem row105 : rowGood x105 0 := ⟨by check_refl, by check_refl⟩
theorem row106 : rowGood x106 0 := ⟨by check_refl, by check_refl⟩
theorem fullRows : rowGood rows.flatten 986900807943461011456 :=
  plusRow row0 (plusRow row1 (plusRow row2 (plusRow row3 (plusRow row4 (plusRow row5 (plusRow row6 (plusRow row7 (plusRow row8 (plusRow row9 (plusRow row10 (plusRow row11 (plusRow row12 (plusRow row13 (plusRow row14 (plusRow row15 (plusRow row16 (plusRow row17 (plusRow row18 (plusRow row19 (plusRow row20 (plusRow row21 (plusRow row22 (plusRow row23 (plusRow row24 (plusRow row25 (plusRow row26 (plusRow row27 (plusRow row28 (plusRow row29 (plusRow row30 (plusRow row31 (plusRow row32 (plusRow row33 (plusRow row34 (plusRow row35 (plusRow row36 (plusRow row37 (plusRow row38 (plusRow row39 (plusRow row40 (plusRow row41 (plusRow row42 (plusRow row43 (plusRow row44 (plusRow row45 (plusRow row46 (plusRow row47 (plusRow row48 (plusRow row49 (plusRow row50 (plusRow row51 (plusRow row52 (plusRow row53 (plusRow row54 (plusRow row55 (plusRow row56 (plusRow row57 (plusRow row58 (plusRow row59 (plusRow row60 (plusRow row61 (plusRow row62 (plusRow row63 (plusRow row64 (plusRow row65 (plusRow row66 (plusRow row67 (plusRow row68 (plusRow row69 (plusRow row70 (plusRow row71 (plusRow row72 (plusRow row73 (plusRow row74 (plusRow row75 (plusRow row76 (plusRow row77 (plusRow row78 (plusRow row79 (plusRow row80 (plusRow row81 (plusRow row82 (plusRow row83 (plusRow row84 (plusRow row85 (plusRow row86 (plusRow row87 (plusRow row88 (plusRow row89 (plusRow row90 (plusRow row91 (plusRow row92 (plusRow row93 (plusRow row94 (plusRow row95 (plusRow row96 (plusRow row97 (plusRow row98 (plusRow row99 (plusRow row100 (plusRow row101 (plusRow row102 (plusRow row103 (plusRow row104 (plusRow row105 (plusRow row106 (show rowGood [] 0 from ⟨rfl, rfl⟩)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem input_ok (v : Fin 219136 → Nat) (hv : List.ofFn v = rows.flatten) :
    (∀ i, v i ≤ 9007199254740992) ∧ 2 * ∑ i, v i = 219136 * 9007199254740992 := by
  have p := fullRows
  rw [← hv] at p
  constructor
  · intro i
    have hi : v i ∈ List.ofFn v := List.mem_ofFn.mpr ⟨i,rfl⟩
    exact of_decide_eq_true (List.all_eq_true.mp p.1 (v i) hi)
  · rw [← Fin.sum_ofFn, p.2]

end Complete

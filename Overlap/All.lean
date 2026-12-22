module

public import Overlap.Range000
public import Overlap.Range011
public import Overlap.Range022
public import Overlap.Range033
public import Overlap.Range044
public import Overlap.Range055
public import Overlap.Range066
public import Overlap.Range077
public import Overlap.Range088
public import Overlap.Range099
public import Overlap.Range110
public import Overlap.Range121
public import Overlap.Range132
public import Overlap.Range143
public import Overlap.Range154
public import Overlap.Range165
public import Overlap.Range176
public import Overlap.Range187
public import Overlap.Range198
public import Overlap.Range209

@[expose] public section

-- Block 79 also certifies an equality.
namespace Complete
open Erdos36UpperBound Erdos36UpperBound.Direct Coefficients Coefficient79
set_option maxHeartbeats 5000000
set_option maxRecDepth 50000

def test (t : Nat) : Prop := checkTree (sliceBlockZip 258048 A B t) 126 cap 11 = true

theorem extend {n : Nat} (prev : ∀ i < n, test i) (last : test n) : ∀ i < n + 1, test i := by
  intro i h
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with he|hlt
  · exact he.symm ▸ last
  · exact prev i hlt

theorem doneBefore0 : ∀ i < 0, test i := by intro i h; omega
theorem doneBefore1 : ∀ i < 1, test i := extend doneBefore0 ok0
theorem doneBefore2 : ∀ i < 2, test i := extend doneBefore1 ok1
theorem doneBefore3 : ∀ i < 3, test i := extend doneBefore2 ok2
theorem doneBefore4 : ∀ i < 4, test i := extend doneBefore3 ok3
theorem doneBefore5 : ∀ i < 5, test i := extend doneBefore4 ok4
theorem doneBefore6 : ∀ i < 6, test i := extend doneBefore5 ok5
theorem doneBefore7 : ∀ i < 7, test i := extend doneBefore6 ok6
theorem doneBefore8 : ∀ i < 8, test i := extend doneBefore7 ok7
theorem doneBefore9 : ∀ i < 9, test i := extend doneBefore8 ok8
theorem doneBefore10 : ∀ i < 10, test i := extend doneBefore9 ok9
theorem doneBefore11 : ∀ i < 11, test i := extend doneBefore10 ok10
theorem doneBefore12 : ∀ i < 12, test i := extend doneBefore11 ok11
theorem doneBefore13 : ∀ i < 13, test i := extend doneBefore12 ok12
theorem doneBefore14 : ∀ i < 14, test i := extend doneBefore13 ok13
theorem doneBefore15 : ∀ i < 15, test i := extend doneBefore14 ok14
theorem doneBefore16 : ∀ i < 16, test i := extend doneBefore15 ok15
theorem doneBefore17 : ∀ i < 17, test i := extend doneBefore16 ok16
theorem doneBefore18 : ∀ i < 18, test i := extend doneBefore17 ok17
theorem doneBefore19 : ∀ i < 19, test i := extend doneBefore18 ok18
theorem doneBefore20 : ∀ i < 20, test i := extend doneBefore19 ok19
theorem doneBefore21 : ∀ i < 21, test i := extend doneBefore20 ok20
theorem doneBefore22 : ∀ i < 22, test i := extend doneBefore21 ok21
theorem doneBefore23 : ∀ i < 23, test i := extend doneBefore22 ok22
theorem doneBefore24 : ∀ i < 24, test i := extend doneBefore23 ok23
theorem doneBefore25 : ∀ i < 25, test i := extend doneBefore24 ok24
theorem doneBefore26 : ∀ i < 26, test i := extend doneBefore25 ok25
theorem doneBefore27 : ∀ i < 27, test i := extend doneBefore26 ok26
theorem doneBefore28 : ∀ i < 28, test i := extend doneBefore27 ok27
theorem doneBefore29 : ∀ i < 29, test i := extend doneBefore28 ok28
theorem doneBefore30 : ∀ i < 30, test i := extend doneBefore29 ok29
theorem doneBefore31 : ∀ i < 31, test i := extend doneBefore30 ok30
theorem doneBefore32 : ∀ i < 32, test i := extend doneBefore31 ok31
theorem doneBefore33 : ∀ i < 33, test i := extend doneBefore32 ok32
theorem doneBefore34 : ∀ i < 34, test i := extend doneBefore33 ok33
theorem doneBefore35 : ∀ i < 35, test i := extend doneBefore34 ok34
theorem doneBefore36 : ∀ i < 36, test i := extend doneBefore35 ok35
theorem doneBefore37 : ∀ i < 37, test i := extend doneBefore36 ok36
theorem doneBefore38 : ∀ i < 38, test i := extend doneBefore37 ok37
theorem doneBefore39 : ∀ i < 39, test i := extend doneBefore38 ok38
theorem doneBefore40 : ∀ i < 40, test i := extend doneBefore39 ok39
theorem doneBefore41 : ∀ i < 41, test i := extend doneBefore40 ok40
theorem doneBefore42 : ∀ i < 42, test i := extend doneBefore41 ok41
theorem doneBefore43 : ∀ i < 43, test i := extend doneBefore42 ok42
theorem doneBefore44 : ∀ i < 44, test i := extend doneBefore43 ok43
theorem doneBefore45 : ∀ i < 45, test i := extend doneBefore44 ok44
theorem doneBefore46 : ∀ i < 46, test i := extend doneBefore45 ok45
theorem doneBefore47 : ∀ i < 47, test i := extend doneBefore46 ok46
theorem doneBefore48 : ∀ i < 48, test i := extend doneBefore47 ok47
theorem doneBefore49 : ∀ i < 49, test i := extend doneBefore48 ok48
theorem doneBefore50 : ∀ i < 50, test i := extend doneBefore49 ok49
theorem doneBefore51 : ∀ i < 51, test i := extend doneBefore50 ok50
theorem doneBefore52 : ∀ i < 52, test i := extend doneBefore51 ok51
theorem doneBefore53 : ∀ i < 53, test i := extend doneBefore52 ok52
theorem doneBefore54 : ∀ i < 54, test i := extend doneBefore53 ok53
theorem doneBefore55 : ∀ i < 55, test i := extend doneBefore54 ok54
theorem doneBefore56 : ∀ i < 56, test i := extend doneBefore55 ok55
theorem doneBefore57 : ∀ i < 57, test i := extend doneBefore56 ok56
theorem doneBefore58 : ∀ i < 58, test i := extend doneBefore57 ok57
theorem doneBefore59 : ∀ i < 59, test i := extend doneBefore58 ok58
theorem doneBefore60 : ∀ i < 60, test i := extend doneBefore59 ok59
theorem doneBefore61 : ∀ i < 61, test i := extend doneBefore60 ok60
theorem doneBefore62 : ∀ i < 62, test i := extend doneBefore61 ok61
theorem doneBefore63 : ∀ i < 63, test i := extend doneBefore62 ok62
theorem doneBefore64 : ∀ i < 64, test i := extend doneBefore63 ok63
theorem doneBefore65 : ∀ i < 65, test i := extend doneBefore64 ok64
theorem doneBefore66 : ∀ i < 66, test i := extend doneBefore65 ok65
theorem doneBefore67 : ∀ i < 67, test i := extend doneBefore66 ok66
theorem doneBefore68 : ∀ i < 68, test i := extend doneBefore67 ok67
theorem doneBefore69 : ∀ i < 69, test i := extend doneBefore68 ok68
theorem doneBefore70 : ∀ i < 70, test i := extend doneBefore69 ok69
theorem doneBefore71 : ∀ i < 71, test i := extend doneBefore70 ok70
theorem doneBefore72 : ∀ i < 72, test i := extend doneBefore71 ok71
theorem doneBefore73 : ∀ i < 73, test i := extend doneBefore72 ok72
theorem doneBefore74 : ∀ i < 74, test i := extend doneBefore73 ok73
theorem doneBefore75 : ∀ i < 75, test i := extend doneBefore74 ok74
theorem doneBefore76 : ∀ i < 76, test i := extend doneBefore75 ok75
theorem doneBefore77 : ∀ i < 77, test i := extend doneBefore76 ok76
theorem doneBefore78 : ∀ i < 78, test i := extend doneBefore77 ok77
theorem doneBefore79 : ∀ i < 79, test i := extend doneBefore78 ok78
theorem doneBefore80 : ∀ i < 80, test i := extend doneBefore79 Coefficient79.test79.1
theorem doneBefore81 : ∀ i < 81, test i := extend doneBefore80 ok80
theorem doneBefore82 : ∀ i < 82, test i := extend doneBefore81 ok81
theorem doneBefore83 : ∀ i < 83, test i := extend doneBefore82 ok82
theorem doneBefore84 : ∀ i < 84, test i := extend doneBefore83 ok83
theorem doneBefore85 : ∀ i < 85, test i := extend doneBefore84 ok84
theorem doneBefore86 : ∀ i < 86, test i := extend doneBefore85 ok85
theorem doneBefore87 : ∀ i < 87, test i := extend doneBefore86 ok86
theorem doneBefore88 : ∀ i < 88, test i := extend doneBefore87 ok87
theorem doneBefore89 : ∀ i < 89, test i := extend doneBefore88 ok88
theorem doneBefore90 : ∀ i < 90, test i := extend doneBefore89 ok89
theorem doneBefore91 : ∀ i < 91, test i := extend doneBefore90 ok90
theorem doneBefore92 : ∀ i < 92, test i := extend doneBefore91 ok91
theorem doneBefore93 : ∀ i < 93, test i := extend doneBefore92 ok92
theorem doneBefore94 : ∀ i < 94, test i := extend doneBefore93 ok93
theorem doneBefore95 : ∀ i < 95, test i := extend doneBefore94 ok94
theorem doneBefore96 : ∀ i < 96, test i := extend doneBefore95 ok95
theorem doneBefore97 : ∀ i < 97, test i := extend doneBefore96 ok96
theorem doneBefore98 : ∀ i < 98, test i := extend doneBefore97 ok97
theorem doneBefore99 : ∀ i < 99, test i := extend doneBefore98 ok98
theorem doneBefore100 : ∀ i < 100, test i := extend doneBefore99 ok99
theorem doneBefore101 : ∀ i < 101, test i := extend doneBefore100 ok100
theorem doneBefore102 : ∀ i < 102, test i := extend doneBefore101 ok101
theorem doneBefore103 : ∀ i < 103, test i := extend doneBefore102 ok102
theorem doneBefore104 : ∀ i < 104, test i := extend doneBefore103 ok103
theorem doneBefore105 : ∀ i < 105, test i := extend doneBefore104 ok104
theorem doneBefore106 : ∀ i < 106, test i := extend doneBefore105 ok105
theorem doneBefore107 : ∀ i < 107, test i := extend doneBefore106 ok106
theorem doneBefore108 : ∀ i < 108, test i := extend doneBefore107 ok107
theorem doneBefore109 : ∀ i < 109, test i := extend doneBefore108 ok108
theorem doneBefore110 : ∀ i < 110, test i := extend doneBefore109 ok109
theorem doneBefore111 : ∀ i < 111, test i := extend doneBefore110 ok110
theorem doneBefore112 : ∀ i < 112, test i := extend doneBefore111 ok111
theorem doneBefore113 : ∀ i < 113, test i := extend doneBefore112 ok112
theorem doneBefore114 : ∀ i < 114, test i := extend doneBefore113 ok113
theorem doneBefore115 : ∀ i < 115, test i := extend doneBefore114 ok114
theorem doneBefore116 : ∀ i < 116, test i := extend doneBefore115 ok115
theorem doneBefore117 : ∀ i < 117, test i := extend doneBefore116 ok116
theorem doneBefore118 : ∀ i < 118, test i := extend doneBefore117 ok117
theorem doneBefore119 : ∀ i < 119, test i := extend doneBefore118 ok118
theorem doneBefore120 : ∀ i < 120, test i := extend doneBefore119 ok119
theorem doneBefore121 : ∀ i < 121, test i := extend doneBefore120 ok120
theorem doneBefore122 : ∀ i < 122, test i := extend doneBefore121 ok121
theorem doneBefore123 : ∀ i < 123, test i := extend doneBefore122 ok122
theorem doneBefore124 : ∀ i < 124, test i := extend doneBefore123 ok123
theorem doneBefore125 : ∀ i < 125, test i := extend doneBefore124 ok124
theorem doneBefore126 : ∀ i < 126, test i := extend doneBefore125 ok125
theorem doneBefore127 : ∀ i < 127, test i := extend doneBefore126 ok126
theorem doneBefore128 : ∀ i < 128, test i := extend doneBefore127 ok127
theorem doneBefore129 : ∀ i < 129, test i := extend doneBefore128 ok128
theorem doneBefore130 : ∀ i < 130, test i := extend doneBefore129 ok129
theorem doneBefore131 : ∀ i < 131, test i := extend doneBefore130 ok130
theorem doneBefore132 : ∀ i < 132, test i := extend doneBefore131 ok131
theorem doneBefore133 : ∀ i < 133, test i := extend doneBefore132 ok132
theorem doneBefore134 : ∀ i < 134, test i := extend doneBefore133 ok133
theorem doneBefore135 : ∀ i < 135, test i := extend doneBefore134 ok134
theorem doneBefore136 : ∀ i < 136, test i := extend doneBefore135 ok135
theorem doneBefore137 : ∀ i < 137, test i := extend doneBefore136 ok136
theorem doneBefore138 : ∀ i < 138, test i := extend doneBefore137 ok137
theorem doneBefore139 : ∀ i < 139, test i := extend doneBefore138 ok138
theorem doneBefore140 : ∀ i < 140, test i := extend doneBefore139 ok139
theorem doneBefore141 : ∀ i < 141, test i := extend doneBefore140 ok140
theorem doneBefore142 : ∀ i < 142, test i := extend doneBefore141 ok141
theorem doneBefore143 : ∀ i < 143, test i := extend doneBefore142 ok142
theorem doneBefore144 : ∀ i < 144, test i := extend doneBefore143 ok143
theorem doneBefore145 : ∀ i < 145, test i := extend doneBefore144 ok144
theorem doneBefore146 : ∀ i < 146, test i := extend doneBefore145 ok145
theorem doneBefore147 : ∀ i < 147, test i := extend doneBefore146 ok146
theorem doneBefore148 : ∀ i < 148, test i := extend doneBefore147 ok147
theorem doneBefore149 : ∀ i < 149, test i := extend doneBefore148 ok148
theorem doneBefore150 : ∀ i < 150, test i := extend doneBefore149 ok149
theorem doneBefore151 : ∀ i < 151, test i := extend doneBefore150 ok150
theorem doneBefore152 : ∀ i < 152, test i := extend doneBefore151 ok151
theorem doneBefore153 : ∀ i < 153, test i := extend doneBefore152 ok152
theorem doneBefore154 : ∀ i < 154, test i := extend doneBefore153 ok153
theorem doneBefore155 : ∀ i < 155, test i := extend doneBefore154 ok154
theorem doneBefore156 : ∀ i < 156, test i := extend doneBefore155 ok155
theorem doneBefore157 : ∀ i < 157, test i := extend doneBefore156 ok156
theorem doneBefore158 : ∀ i < 158, test i := extend doneBefore157 ok157
theorem doneBefore159 : ∀ i < 159, test i := extend doneBefore158 ok158
theorem doneBefore160 : ∀ i < 160, test i := extend doneBefore159 ok159
theorem doneBefore161 : ∀ i < 161, test i := extend doneBefore160 ok160
theorem doneBefore162 : ∀ i < 162, test i := extend doneBefore161 ok161
theorem doneBefore163 : ∀ i < 163, test i := extend doneBefore162 ok162
theorem doneBefore164 : ∀ i < 164, test i := extend doneBefore163 ok163
theorem doneBefore165 : ∀ i < 165, test i := extend doneBefore164 ok164
theorem doneBefore166 : ∀ i < 166, test i := extend doneBefore165 ok165
theorem doneBefore167 : ∀ i < 167, test i := extend doneBefore166 ok166
theorem doneBefore168 : ∀ i < 168, test i := extend doneBefore167 ok167
theorem doneBefore169 : ∀ i < 169, test i := extend doneBefore168 ok168
theorem doneBefore170 : ∀ i < 170, test i := extend doneBefore169 ok169
theorem doneBefore171 : ∀ i < 171, test i := extend doneBefore170 ok170
theorem doneBefore172 : ∀ i < 172, test i := extend doneBefore171 ok171
theorem doneBefore173 : ∀ i < 173, test i := extend doneBefore172 ok172
theorem doneBefore174 : ∀ i < 174, test i := extend doneBefore173 ok173
theorem doneBefore175 : ∀ i < 175, test i := extend doneBefore174 ok174
theorem doneBefore176 : ∀ i < 176, test i := extend doneBefore175 ok175
theorem doneBefore177 : ∀ i < 177, test i := extend doneBefore176 ok176
theorem doneBefore178 : ∀ i < 178, test i := extend doneBefore177 ok177
theorem doneBefore179 : ∀ i < 179, test i := extend doneBefore178 ok178
theorem doneBefore180 : ∀ i < 180, test i := extend doneBefore179 ok179
theorem doneBefore181 : ∀ i < 181, test i := extend doneBefore180 ok180
theorem doneBefore182 : ∀ i < 182, test i := extend doneBefore181 ok181
theorem doneBefore183 : ∀ i < 183, test i := extend doneBefore182 ok182
theorem doneBefore184 : ∀ i < 184, test i := extend doneBefore183 ok183
theorem doneBefore185 : ∀ i < 185, test i := extend doneBefore184 ok184
theorem doneBefore186 : ∀ i < 186, test i := extend doneBefore185 ok185
theorem doneBefore187 : ∀ i < 187, test i := extend doneBefore186 ok186
theorem doneBefore188 : ∀ i < 188, test i := extend doneBefore187 ok187
theorem doneBefore189 : ∀ i < 189, test i := extend doneBefore188 ok188
theorem doneBefore190 : ∀ i < 190, test i := extend doneBefore189 ok189
theorem doneBefore191 : ∀ i < 191, test i := extend doneBefore190 ok190
theorem doneBefore192 : ∀ i < 192, test i := extend doneBefore191 ok191
theorem doneBefore193 : ∀ i < 193, test i := extend doneBefore192 ok192
theorem doneBefore194 : ∀ i < 194, test i := extend doneBefore193 ok193
theorem doneBefore195 : ∀ i < 195, test i := extend doneBefore194 ok194
theorem doneBefore196 : ∀ i < 196, test i := extend doneBefore195 ok195
theorem doneBefore197 : ∀ i < 197, test i := extend doneBefore196 ok196
theorem doneBefore198 : ∀ i < 198, test i := extend doneBefore197 ok197
theorem doneBefore199 : ∀ i < 199, test i := extend doneBefore198 ok198
theorem doneBefore200 : ∀ i < 200, test i := extend doneBefore199 ok199
theorem doneBefore201 : ∀ i < 201, test i := extend doneBefore200 ok200
theorem doneBefore202 : ∀ i < 202, test i := extend doneBefore201 ok201
theorem doneBefore203 : ∀ i < 203, test i := extend doneBefore202 ok202
theorem doneBefore204 : ∀ i < 204, test i := extend doneBefore203 ok203
theorem doneBefore205 : ∀ i < 205, test i := extend doneBefore204 ok204
theorem doneBefore206 : ∀ i < 206, test i := extend doneBefore205 ok205
theorem doneBefore207 : ∀ i < 207, test i := extend doneBefore206 ok206
theorem doneBefore208 : ∀ i < 208, test i := extend doneBefore207 ok207
theorem doneBefore209 : ∀ i < 209, test i := extend doneBefore208 ok208
theorem doneBefore210 : ∀ i < 210, test i := extend doneBefore209 ok209
theorem doneBefore211 : ∀ i < 211, test i := extend doneBefore210 ok210
theorem doneBefore212 : ∀ i < 212, test i := extend doneBefore211 ok211
theorem doneBefore213 : ∀ i < 213, test i := extend doneBefore212 ok212
theorem doneBefore214 : ∀ i < 214, test i := extend doneBefore213 ok213

theorem slices : ∀ t < 2 * 107, checkTree (sliceBlock (2 ^ (126 * 2 ^ 11)) A B t) 126 cap 11 = true :=
  fun t h => checkSliceZip_sound 258048 126 cap 11 A B t rfl (doneBefore214 t h)
end Complete

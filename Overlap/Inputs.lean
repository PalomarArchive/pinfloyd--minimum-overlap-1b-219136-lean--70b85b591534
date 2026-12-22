module
import all Init.Prelude
import all Init.Data.Repr
import all Init.Data.List.Basic

public import Overlap.TextFull
public import Overlap.Packed

@[expose] public section

noncomputable section
namespace InputRows
open Coefficients
set_option maxRecDepth 16000000
set_option maxHeartbeats 1000000000
set_option linter.unusedVariables false
def front (xs : List Nat) : Nat :=
  xs.foldr (fun x n => x + (n <<< 126)) 0
def back (xs : List Nat) : Nat :=
  xs.foldl (fun n x => (9007199254740992 - x) + (n <<< 126)) 0

def x0 : List Nat := TextPart00.ns0_256 ++ TextPart00.ns256_512 ++ TextPart00.ns512_768 ++ TextPart00.ns768_1024 ++ TextPart00.ns1024_1280 ++ TextPart00.ns1280_1536 ++ TextPart00.ns1536_1792 ++ TextPart00.ns1792_2048
theorem r0 : x0.length = 2048 ∧ front x0 = a0 ∧ back x0 = b106 := ⟨by check_refl, by check_refl, by check_refl⟩
def x1 : List Nat := TextPart00.ns2048_2304 ++ TextPart00.ns2304_2560 ++ TextPart00.ns2560_2816 ++ TextPart00.ns2816_3072 ++ TextPart00.ns3072_3328 ++ TextPart00.ns3328_3584 ++ TextPart00.ns3584_3840 ++ TextPart00.ns3840_4096
theorem r1 : x1.length = 2048 ∧ front x1 = a1 ∧ back x1 = b105 := ⟨by check_refl, by check_refl, by check_refl⟩
def x2 : List Nat := TextPart00.ns4096_4352 ++ TextPart00.ns4352_4608 ++ TextPart00.ns4608_4864 ++ TextPart00.ns4864_5120 ++ TextPart00.ns5120_5376 ++ TextPart00.ns5376_5632 ++ TextPart00.ns5632_5888 ++ TextPart00.ns5888_6144
theorem r2 : x2.length = 2048 ∧ front x2 = a2 ∧ back x2 = b104 := ⟨by check_refl, by check_refl, by check_refl⟩
def x3 : List Nat := TextPart00.ns6144_6400 ++ TextPart00.ns6400_6656 ++ TextPart00.ns6656_6912 ++ TextPart00.ns6912_7168 ++ TextPart00.ns7168_7424 ++ TextPart00.ns7424_7680 ++ TextPart00.ns7680_7936 ++ TextPart00.ns7936_8192
theorem r3 : x3.length = 2048 ∧ front x3 = a3 ∧ back x3 = b103 := ⟨by check_refl, by check_refl, by check_refl⟩
def x4 : List Nat := TextPart01.ns8192_8448 ++ TextPart01.ns8448_8704 ++ TextPart01.ns8704_8960 ++ TextPart01.ns8960_9216 ++ TextPart01.ns9216_9472 ++ TextPart01.ns9472_9728 ++ TextPart01.ns9728_9984 ++ TextPart01.ns9984_10240
theorem r4 : x4.length = 2048 ∧ front x4 = a4 ∧ back x4 = b102 := ⟨by check_refl, by check_refl, by check_refl⟩
def x5 : List Nat := TextPart01.ns10240_10496 ++ TextPart01.ns10496_10752 ++ TextPart01.ns10752_11008 ++ TextPart01.ns11008_11264 ++ TextPart01.ns11264_11520 ++ TextPart01.ns11520_11776 ++ TextPart01.ns11776_12032 ++ TextPart01.ns12032_12288
theorem r5 : x5.length = 2048 ∧ front x5 = a5 ∧ back x5 = b101 := ⟨by check_refl, by check_refl, by check_refl⟩
def x6 : List Nat := TextPart01.ns12288_12544 ++ TextPart01.ns12544_12800 ++ TextPart01.ns12800_13056 ++ TextPart01.ns13056_13312 ++ TextPart01.ns13312_13568 ++ TextPart01.ns13568_13824 ++ TextPart01.ns13824_14080 ++ TextPart01.ns14080_14336
theorem r6 : x6.length = 2048 ∧ front x6 = a6 ∧ back x6 = b100 := ⟨by check_refl, by check_refl, by check_refl⟩
def x7 : List Nat := TextPart01.ns14336_14592 ++ TextPart01.ns14592_14848 ++ TextPart01.ns14848_15104 ++ TextPart01.ns15104_15360 ++ TextPart01.ns15360_15616 ++ TextPart01.ns15616_15872 ++ TextPart01.ns15872_16128 ++ TextPart01.ns16128_16384
theorem r7 : x7.length = 2048 ∧ front x7 = a7 ∧ back x7 = b99 := ⟨by check_refl, by check_refl, by check_refl⟩
def x8 : List Nat := TextPart02.ns16384_16640 ++ TextPart02.ns16640_16896 ++ TextPart02.ns16896_17152 ++ TextPart02.ns17152_17408 ++ TextPart02.ns17408_17664 ++ TextPart02.ns17664_17920 ++ TextPart02.ns17920_18176 ++ TextPart02.ns18176_18432
theorem r8 : x8.length = 2048 ∧ front x8 = a8 ∧ back x8 = b98 := ⟨by check_refl, by check_refl, by check_refl⟩
def x9 : List Nat := TextPart02.ns18432_18688 ++ TextPart02.ns18688_18944 ++ TextPart02.ns18944_19200 ++ TextPart02.ns19200_19456 ++ TextPart02.ns19456_19712 ++ TextPart02.ns19712_19968 ++ TextPart02.ns19968_20224 ++ TextPart02.ns20224_20480
theorem r9 : x9.length = 2048 ∧ front x9 = a9 ∧ back x9 = b97 := ⟨by check_refl, by check_refl, by check_refl⟩
def x10 : List Nat := TextPart02.ns20480_20736 ++ TextPart02.ns20736_20992 ++ TextPart02.ns20992_21248 ++ TextPart02.ns21248_21504 ++ TextPart02.ns21504_21760 ++ TextPart02.ns21760_22016 ++ TextPart02.ns22016_22272 ++ TextPart02.ns22272_22528
theorem r10 : x10.length = 2048 ∧ front x10 = a10 ∧ back x10 = b96 := ⟨by check_refl, by check_refl, by check_refl⟩
def x11 : List Nat := TextPart02.ns22528_22784 ++ TextPart02.ns22784_23040 ++ TextPart02.ns23040_23296 ++ TextPart02.ns23296_23552 ++ TextPart02.ns23552_23808 ++ TextPart02.ns23808_24064 ++ TextPart02.ns24064_24320 ++ TextPart02.ns24320_24576
theorem r11 : x11.length = 2048 ∧ front x11 = a11 ∧ back x11 = b95 := ⟨by check_refl, by check_refl, by check_refl⟩
def x12 : List Nat := TextPart03.ns24576_24832 ++ TextPart03.ns24832_25088 ++ TextPart03.ns25088_25344 ++ TextPart03.ns25344_25600 ++ TextPart03.ns25600_25856 ++ TextPart03.ns25856_26112 ++ TextPart03.ns26112_26368 ++ TextPart03.ns26368_26624
theorem r12 : x12.length = 2048 ∧ front x12 = a12 ∧ back x12 = b94 := ⟨by check_refl, by check_refl, by check_refl⟩
def x13 : List Nat := TextPart03.ns26624_26880 ++ TextPart03.ns26880_27136 ++ TextPart03.ns27136_27392 ++ TextPart03.ns27392_27648 ++ TextPart03.ns27648_27904 ++ TextPart03.ns27904_28160 ++ TextPart03.ns28160_28416 ++ TextPart03.ns28416_28672
theorem r13 : x13.length = 2048 ∧ front x13 = a13 ∧ back x13 = b93 := ⟨by check_refl, by check_refl, by check_refl⟩
def x14 : List Nat := TextPart03.ns28672_28928 ++ TextPart03.ns28928_29184 ++ TextPart03.ns29184_29440 ++ TextPart03.ns29440_29696 ++ TextPart03.ns29696_29952 ++ TextPart03.ns29952_30208 ++ TextPart03.ns30208_30464 ++ TextPart03.ns30464_30720
theorem r14 : x14.length = 2048 ∧ front x14 = a14 ∧ back x14 = b92 := ⟨by check_refl, by check_refl, by check_refl⟩
def x15 : List Nat := TextPart03.ns30720_30976 ++ TextPart03.ns30976_31232 ++ TextPart03.ns31232_31488 ++ TextPart03.ns31488_31744 ++ TextPart03.ns31744_32000 ++ TextPart03.ns32000_32256 ++ TextPart03.ns32256_32512 ++ TextPart03.ns32512_32768
theorem r15 : x15.length = 2048 ∧ front x15 = a15 ∧ back x15 = b91 := ⟨by check_refl, by check_refl, by check_refl⟩
def x16 : List Nat := TextPart04.ns32768_33024 ++ TextPart04.ns33024_33280 ++ TextPart04.ns33280_33536 ++ TextPart04.ns33536_33792 ++ TextPart04.ns33792_34048 ++ TextPart04.ns34048_34304 ++ TextPart04.ns34304_34560 ++ TextPart04.ns34560_34816
theorem r16 : x16.length = 2048 ∧ front x16 = a16 ∧ back x16 = b90 := ⟨by check_refl, by check_refl, by check_refl⟩
def x17 : List Nat := TextPart04.ns34816_35072 ++ TextPart04.ns35072_35328 ++ TextPart04.ns35328_35584 ++ TextPart04.ns35584_35840 ++ TextPart04.ns35840_36096 ++ TextPart04.ns36096_36352 ++ TextPart04.ns36352_36608 ++ TextPart04.ns36608_36864
theorem r17 : x17.length = 2048 ∧ front x17 = a17 ∧ back x17 = b89 := ⟨by check_refl, by check_refl, by check_refl⟩
def x18 : List Nat := TextPart04.ns36864_37120 ++ TextPart04.ns37120_37376 ++ TextPart04.ns37376_37632 ++ TextPart04.ns37632_37888 ++ TextPart04.ns37888_38144 ++ TextPart04.ns38144_38400 ++ TextPart04.ns38400_38656 ++ TextPart04.ns38656_38912
theorem r18 : x18.length = 2048 ∧ front x18 = a18 ∧ back x18 = b88 := ⟨by check_refl, by check_refl, by check_refl⟩
def x19 : List Nat := TextPart04.ns38912_39168 ++ TextPart04.ns39168_39424 ++ TextPart04.ns39424_39680 ++ TextPart04.ns39680_39936 ++ TextPart04.ns39936_40192 ++ TextPart04.ns40192_40448 ++ TextPart04.ns40448_40704 ++ TextPart04.ns40704_40960
theorem r19 : x19.length = 2048 ∧ front x19 = a19 ∧ back x19 = b87 := ⟨by check_refl, by check_refl, by check_refl⟩
def x20 : List Nat := TextPart05.ns40960_41216 ++ TextPart05.ns41216_41472 ++ TextPart05.ns41472_41728 ++ TextPart05.ns41728_41984 ++ TextPart05.ns41984_42240 ++ TextPart05.ns42240_42496 ++ TextPart05.ns42496_42752 ++ TextPart05.ns42752_43008
theorem r20 : x20.length = 2048 ∧ front x20 = a20 ∧ back x20 = b86 := ⟨by check_refl, by check_refl, by check_refl⟩
def x21 : List Nat := TextPart05.ns43008_43264 ++ TextPart05.ns43264_43520 ++ TextPart05.ns43520_43776 ++ TextPart05.ns43776_44032 ++ TextPart05.ns44032_44288 ++ TextPart05.ns44288_44544 ++ TextPart05.ns44544_44800 ++ TextPart05.ns44800_45056
theorem r21 : x21.length = 2048 ∧ front x21 = a21 ∧ back x21 = b85 := ⟨by check_refl, by check_refl, by check_refl⟩
def x22 : List Nat := TextPart05.ns45056_45312 ++ TextPart05.ns45312_45568 ++ TextPart05.ns45568_45824 ++ TextPart05.ns45824_46080 ++ TextPart05.ns46080_46336 ++ TextPart05.ns46336_46592 ++ TextPart05.ns46592_46848 ++ TextPart05.ns46848_47104
theorem r22 : x22.length = 2048 ∧ front x22 = a22 ∧ back x22 = b84 := ⟨by check_refl, by check_refl, by check_refl⟩
def x23 : List Nat := TextPart05.ns47104_47360 ++ TextPart05.ns47360_47616 ++ TextPart05.ns47616_47872 ++ TextPart05.ns47872_48128 ++ TextPart05.ns48128_48384 ++ TextPart05.ns48384_48640 ++ TextPart05.ns48640_48896 ++ TextPart05.ns48896_49152
theorem r23 : x23.length = 2048 ∧ front x23 = a23 ∧ back x23 = b83 := ⟨by check_refl, by check_refl, by check_refl⟩
def x24 : List Nat := TextPart06.ns49152_49408 ++ TextPart06.ns49408_49664 ++ TextPart06.ns49664_49920 ++ TextPart06.ns49920_50176 ++ TextPart06.ns50176_50432 ++ TextPart06.ns50432_50688 ++ TextPart06.ns50688_50944 ++ TextPart06.ns50944_51200
theorem r24 : x24.length = 2048 ∧ front x24 = a24 ∧ back x24 = b82 := ⟨by check_refl, by check_refl, by check_refl⟩
def x25 : List Nat := TextPart06.ns51200_51456 ++ TextPart06.ns51456_51712 ++ TextPart06.ns51712_51968 ++ TextPart06.ns51968_52224 ++ TextPart06.ns52224_52480 ++ TextPart06.ns52480_52736 ++ TextPart06.ns52736_52992 ++ TextPart06.ns52992_53248
theorem r25 : x25.length = 2048 ∧ front x25 = a25 ∧ back x25 = b81 := ⟨by check_refl, by check_refl, by check_refl⟩
def x26 : List Nat := TextPart06.ns53248_53504 ++ TextPart06.ns53504_53760 ++ TextPart06.ns53760_54016 ++ TextPart06.ns54016_54272 ++ TextPart06.ns54272_54528 ++ TextPart06.ns54528_54784 ++ TextPart06.ns54784_55040 ++ TextPart06.ns55040_55296
theorem r26 : x26.length = 2048 ∧ front x26 = a26 ∧ back x26 = b80 := ⟨by check_refl, by check_refl, by check_refl⟩
def x27 : List Nat := TextPart06.ns55296_55552 ++ TextPart06.ns55552_55808 ++ TextPart06.ns55808_56064 ++ TextPart06.ns56064_56320 ++ TextPart06.ns56320_56576 ++ TextPart06.ns56576_56832 ++ TextPart06.ns56832_57088 ++ TextPart06.ns57088_57344
theorem r27 : x27.length = 2048 ∧ front x27 = a27 ∧ back x27 = b79 := ⟨by check_refl, by check_refl, by check_refl⟩
def x28 : List Nat := TextPart07.ns57344_57600 ++ TextPart07.ns57600_57856 ++ TextPart07.ns57856_58112 ++ TextPart07.ns58112_58368 ++ TextPart07.ns58368_58624 ++ TextPart07.ns58624_58880 ++ TextPart07.ns58880_59136 ++ TextPart07.ns59136_59392
theorem r28 : x28.length = 2048 ∧ front x28 = a28 ∧ back x28 = b78 := ⟨by check_refl, by check_refl, by check_refl⟩
def x29 : List Nat := TextPart07.ns59392_59648 ++ TextPart07.ns59648_59904 ++ TextPart07.ns59904_60160 ++ TextPart07.ns60160_60416 ++ TextPart07.ns60416_60672 ++ TextPart07.ns60672_60928 ++ TextPart07.ns60928_61184 ++ TextPart07.ns61184_61440
theorem r29 : x29.length = 2048 ∧ front x29 = a29 ∧ back x29 = b77 := ⟨by check_refl, by check_refl, by check_refl⟩
def x30 : List Nat := TextPart07.ns61440_61696 ++ TextPart07.ns61696_61952 ++ TextPart07.ns61952_62208 ++ TextPart07.ns62208_62464 ++ TextPart07.ns62464_62720 ++ TextPart07.ns62720_62976 ++ TextPart07.ns62976_63232 ++ TextPart07.ns63232_63488
theorem r30 : x30.length = 2048 ∧ front x30 = a30 ∧ back x30 = b76 := ⟨by check_refl, by check_refl, by check_refl⟩
def x31 : List Nat := TextPart07.ns63488_63744 ++ TextPart07.ns63744_64000 ++ TextPart07.ns64000_64256 ++ TextPart07.ns64256_64512 ++ TextPart07.ns64512_64768 ++ TextPart07.ns64768_65024 ++ TextPart07.ns65024_65280 ++ TextPart07.ns65280_65536
theorem r31 : x31.length = 2048 ∧ front x31 = a31 ∧ back x31 = b75 := ⟨by check_refl, by check_refl, by check_refl⟩
def x32 : List Nat := TextPart08.ns65536_65792 ++ TextPart08.ns65792_66048 ++ TextPart08.ns66048_66304 ++ TextPart08.ns66304_66560 ++ TextPart08.ns66560_66816 ++ TextPart08.ns66816_67072 ++ TextPart08.ns67072_67328 ++ TextPart08.ns67328_67584
theorem r32 : x32.length = 2048 ∧ front x32 = a32 ∧ back x32 = b74 := ⟨by check_refl, by check_refl, by check_refl⟩
def x33 : List Nat := TextPart08.ns67584_67840 ++ TextPart08.ns67840_68096 ++ TextPart08.ns68096_68352 ++ TextPart08.ns68352_68608 ++ TextPart08.ns68608_68864 ++ TextPart08.ns68864_69120 ++ TextPart08.ns69120_69376 ++ TextPart08.ns69376_69632
theorem r33 : x33.length = 2048 ∧ front x33 = a33 ∧ back x33 = b73 := ⟨by check_refl, by check_refl, by check_refl⟩
def x34 : List Nat := TextPart08.ns69632_69888 ++ TextPart08.ns69888_70144 ++ TextPart08.ns70144_70400 ++ TextPart08.ns70400_70656 ++ TextPart08.ns70656_70912 ++ TextPart08.ns70912_71168 ++ TextPart08.ns71168_71424 ++ TextPart08.ns71424_71680
theorem r34 : x34.length = 2048 ∧ front x34 = a34 ∧ back x34 = b72 := ⟨by check_refl, by check_refl, by check_refl⟩
def x35 : List Nat := TextPart08.ns71680_71936 ++ TextPart08.ns71936_72192 ++ TextPart08.ns72192_72448 ++ TextPart08.ns72448_72704 ++ TextPart08.ns72704_72960 ++ TextPart08.ns72960_73216 ++ TextPart08.ns73216_73472 ++ TextPart08.ns73472_73728
theorem r35 : x35.length = 2048 ∧ front x35 = a35 ∧ back x35 = b71 := ⟨by check_refl, by check_refl, by check_refl⟩
def x36 : List Nat := TextPart09.ns73728_73984 ++ TextPart09.ns73984_74240 ++ TextPart09.ns74240_74496 ++ TextPart09.ns74496_74752 ++ TextPart09.ns74752_75008 ++ TextPart09.ns75008_75264 ++ TextPart09.ns75264_75520 ++ TextPart09.ns75520_75776
theorem r36 : x36.length = 2048 ∧ front x36 = a36 ∧ back x36 = b70 := ⟨by check_refl, by check_refl, by check_refl⟩
def x37 : List Nat := TextPart09.ns75776_76032 ++ TextPart09.ns76032_76288 ++ TextPart09.ns76288_76544 ++ TextPart09.ns76544_76800 ++ TextPart09.ns76800_77056 ++ TextPart09.ns77056_77312 ++ TextPart09.ns77312_77568 ++ TextPart09.ns77568_77824
theorem r37 : x37.length = 2048 ∧ front x37 = a37 ∧ back x37 = b69 := ⟨by check_refl, by check_refl, by check_refl⟩
def x38 : List Nat := TextPart09.ns77824_78080 ++ TextPart09.ns78080_78336 ++ TextPart09.ns78336_78592 ++ TextPart09.ns78592_78848 ++ TextPart09.ns78848_79104 ++ TextPart09.ns79104_79360 ++ TextPart09.ns79360_79616 ++ TextPart09.ns79616_79872
theorem r38 : x38.length = 2048 ∧ front x38 = a38 ∧ back x38 = b68 := ⟨by check_refl, by check_refl, by check_refl⟩
def x39 : List Nat := TextPart09.ns79872_80128 ++ TextPart09.ns80128_80384 ++ TextPart09.ns80384_80640 ++ TextPart09.ns80640_80896 ++ TextPart09.ns80896_81152 ++ TextPart09.ns81152_81408 ++ TextPart09.ns81408_81664 ++ TextPart09.ns81664_81920
theorem r39 : x39.length = 2048 ∧ front x39 = a39 ∧ back x39 = b67 := ⟨by check_refl, by check_refl, by check_refl⟩
def x40 : List Nat := TextPart10.ns81920_82176 ++ TextPart10.ns82176_82432 ++ TextPart10.ns82432_82688 ++ TextPart10.ns82688_82944 ++ TextPart10.ns82944_83200 ++ TextPart10.ns83200_83456 ++ TextPart10.ns83456_83712 ++ TextPart10.ns83712_83968
theorem r40 : x40.length = 2048 ∧ front x40 = a40 ∧ back x40 = b66 := ⟨by check_refl, by check_refl, by check_refl⟩
def x41 : List Nat := TextPart10.ns83968_84224 ++ TextPart10.ns84224_84480 ++ TextPart10.ns84480_84736 ++ TextPart10.ns84736_84992 ++ TextPart10.ns84992_85248 ++ TextPart10.ns85248_85504 ++ TextPart10.ns85504_85760 ++ TextPart10.ns85760_86016
theorem r41 : x41.length = 2048 ∧ front x41 = a41 ∧ back x41 = b65 := ⟨by check_refl, by check_refl, by check_refl⟩
def x42 : List Nat := TextPart10.ns86016_86272 ++ TextPart10.ns86272_86528 ++ TextPart10.ns86528_86784 ++ TextPart10.ns86784_87040 ++ TextPart10.ns87040_87296 ++ TextPart10.ns87296_87552 ++ TextPart10.ns87552_87808 ++ TextPart10.ns87808_88064
theorem r42 : x42.length = 2048 ∧ front x42 = a42 ∧ back x42 = b64 := ⟨by check_refl, by check_refl, by check_refl⟩
def x43 : List Nat := TextPart10.ns88064_88320 ++ TextPart10.ns88320_88576 ++ TextPart10.ns88576_88832 ++ TextPart10.ns88832_89088 ++ TextPart10.ns89088_89344 ++ TextPart10.ns89344_89600 ++ TextPart10.ns89600_89856 ++ TextPart10.ns89856_90112
theorem r43 : x43.length = 2048 ∧ front x43 = a43 ∧ back x43 = b63 := ⟨by check_refl, by check_refl, by check_refl⟩
def x44 : List Nat := TextPart11.ns90112_90368 ++ TextPart11.ns90368_90624 ++ TextPart11.ns90624_90880 ++ TextPart11.ns90880_91136 ++ TextPart11.ns91136_91392 ++ TextPart11.ns91392_91648 ++ TextPart11.ns91648_91904 ++ TextPart11.ns91904_92160
theorem r44 : x44.length = 2048 ∧ front x44 = a44 ∧ back x44 = b62 := ⟨by check_refl, by check_refl, by check_refl⟩
def x45 : List Nat := TextPart11.ns92160_92416 ++ TextPart11.ns92416_92672 ++ TextPart11.ns92672_92928 ++ TextPart11.ns92928_93184 ++ TextPart11.ns93184_93440 ++ TextPart11.ns93440_93696 ++ TextPart11.ns93696_93952 ++ TextPart11.ns93952_94208
theorem r45 : x45.length = 2048 ∧ front x45 = a45 ∧ back x45 = b61 := ⟨by check_refl, by check_refl, by check_refl⟩
def x46 : List Nat := TextPart11.ns94208_94464 ++ TextPart11.ns94464_94720 ++ TextPart11.ns94720_94976 ++ TextPart11.ns94976_95232 ++ TextPart11.ns95232_95488 ++ TextPart11.ns95488_95744 ++ TextPart11.ns95744_96000 ++ TextPart11.ns96000_96256
theorem r46 : x46.length = 2048 ∧ front x46 = a46 ∧ back x46 = b60 := ⟨by check_refl, by check_refl, by check_refl⟩
def x47 : List Nat := TextPart11.ns96256_96512 ++ TextPart11.ns96512_96768 ++ TextPart11.ns96768_97024 ++ TextPart11.ns97024_97280 ++ TextPart11.ns97280_97536 ++ TextPart11.ns97536_97792 ++ TextPart11.ns97792_98048 ++ TextPart11.ns98048_98304
theorem r47 : x47.length = 2048 ∧ front x47 = a47 ∧ back x47 = b59 := ⟨by check_refl, by check_refl, by check_refl⟩
def x48 : List Nat := TextPart12.ns98304_98560 ++ TextPart12.ns98560_98816 ++ TextPart12.ns98816_99072 ++ TextPart12.ns99072_99328 ++ TextPart12.ns99328_99584 ++ TextPart12.ns99584_99840 ++ TextPart12.ns99840_100096 ++ TextPart12.ns100096_100352
theorem r48 : x48.length = 2048 ∧ front x48 = a48 ∧ back x48 = b58 := ⟨by check_refl, by check_refl, by check_refl⟩
def x49 : List Nat := TextPart12.ns100352_100608 ++ TextPart12.ns100608_100864 ++ TextPart12.ns100864_101120 ++ TextPart12.ns101120_101376 ++ TextPart12.ns101376_101632 ++ TextPart12.ns101632_101888 ++ TextPart12.ns101888_102144 ++ TextPart12.ns102144_102400
theorem r49 : x49.length = 2048 ∧ front x49 = a49 ∧ back x49 = b57 := ⟨by check_refl, by check_refl, by check_refl⟩
def x50 : List Nat := TextPart12.ns102400_102656 ++ TextPart12.ns102656_102912 ++ TextPart12.ns102912_103168 ++ TextPart12.ns103168_103424 ++ TextPart12.ns103424_103680 ++ TextPart12.ns103680_103936 ++ TextPart12.ns103936_104192 ++ TextPart12.ns104192_104448
theorem r50 : x50.length = 2048 ∧ front x50 = a50 ∧ back x50 = b56 := ⟨by check_refl, by check_refl, by check_refl⟩
def x51 : List Nat := TextPart12.ns104448_104704 ++ TextPart12.ns104704_104960 ++ TextPart12.ns104960_105216 ++ TextPart12.ns105216_105472 ++ TextPart12.ns105472_105728 ++ TextPart12.ns105728_105984 ++ TextPart12.ns105984_106240 ++ TextPart12.ns106240_106496
theorem r51 : x51.length = 2048 ∧ front x51 = a51 ∧ back x51 = b55 := ⟨by check_refl, by check_refl, by check_refl⟩
def x52 : List Nat := TextPart13.ns106496_106752 ++ TextPart13.ns106752_107008 ++ TextPart13.ns107008_107264 ++ TextPart13.ns107264_107520 ++ TextPart13.ns107520_107776 ++ TextPart13.ns107776_108032 ++ TextPart13.ns108032_108288 ++ TextPart13.ns108288_108544
theorem r52 : x52.length = 2048 ∧ front x52 = a52 ∧ back x52 = b54 := ⟨by check_refl, by check_refl, by check_refl⟩
def x53 : List Nat := TextPart13.ns108544_108800 ++ TextPart13.ns108800_109056 ++ TextPart13.ns109056_109312 ++ TextPart13.ns109312_109568 ++ TextPart13.ns109568_109824 ++ TextPart13.ns109824_110080 ++ TextPart13.ns110080_110336 ++ TextPart13.ns110336_110592
theorem r53 : x53.length = 2048 ∧ front x53 = a53 ∧ back x53 = b53 := ⟨by check_refl, by check_refl, by check_refl⟩
def x54 : List Nat := TextPart13.ns110592_110848 ++ TextPart13.ns110848_111104 ++ TextPart13.ns111104_111360 ++ TextPart13.ns111360_111616 ++ TextPart13.ns111616_111872 ++ TextPart13.ns111872_112128 ++ TextPart13.ns112128_112384 ++ TextPart13.ns112384_112640
theorem r54 : x54.length = 2048 ∧ front x54 = a54 ∧ back x54 = b52 := ⟨by check_refl, by check_refl, by check_refl⟩
def x55 : List Nat := TextPart13.ns112640_112896 ++ TextPart13.ns112896_113152 ++ TextPart13.ns113152_113408 ++ TextPart13.ns113408_113664 ++ TextPart13.ns113664_113920 ++ TextPart13.ns113920_114176 ++ TextPart13.ns114176_114432 ++ TextPart13.ns114432_114688
theorem r55 : x55.length = 2048 ∧ front x55 = a55 ∧ back x55 = b51 := ⟨by check_refl, by check_refl, by check_refl⟩
def x56 : List Nat := TextPart14.ns114688_114944 ++ TextPart14.ns114944_115200 ++ TextPart14.ns115200_115456 ++ TextPart14.ns115456_115712 ++ TextPart14.ns115712_115968 ++ TextPart14.ns115968_116224 ++ TextPart14.ns116224_116480 ++ TextPart14.ns116480_116736
theorem r56 : x56.length = 2048 ∧ front x56 = a56 ∧ back x56 = b50 := ⟨by check_refl, by check_refl, by check_refl⟩
def x57 : List Nat := TextPart14.ns116736_116992 ++ TextPart14.ns116992_117248 ++ TextPart14.ns117248_117504 ++ TextPart14.ns117504_117760 ++ TextPart14.ns117760_118016 ++ TextPart14.ns118016_118272 ++ TextPart14.ns118272_118528 ++ TextPart14.ns118528_118784
theorem r57 : x57.length = 2048 ∧ front x57 = a57 ∧ back x57 = b49 := ⟨by check_refl, by check_refl, by check_refl⟩
def x58 : List Nat := TextPart14.ns118784_119040 ++ TextPart14.ns119040_119296 ++ TextPart14.ns119296_119552 ++ TextPart14.ns119552_119808 ++ TextPart14.ns119808_120064 ++ TextPart14.ns120064_120320 ++ TextPart14.ns120320_120576 ++ TextPart14.ns120576_120832
theorem r58 : x58.length = 2048 ∧ front x58 = a58 ∧ back x58 = b48 := ⟨by check_refl, by check_refl, by check_refl⟩
def x59 : List Nat := TextPart14.ns120832_121088 ++ TextPart14.ns121088_121344 ++ TextPart14.ns121344_121600 ++ TextPart14.ns121600_121856 ++ TextPart14.ns121856_122112 ++ TextPart14.ns122112_122368 ++ TextPart14.ns122368_122624 ++ TextPart14.ns122624_122880
theorem r59 : x59.length = 2048 ∧ front x59 = a59 ∧ back x59 = b47 := ⟨by check_refl, by check_refl, by check_refl⟩
def x60 : List Nat := TextPart15.ns122880_123136 ++ TextPart15.ns123136_123392 ++ TextPart15.ns123392_123648 ++ TextPart15.ns123648_123904 ++ TextPart15.ns123904_124160 ++ TextPart15.ns124160_124416 ++ TextPart15.ns124416_124672 ++ TextPart15.ns124672_124928
theorem r60 : x60.length = 2048 ∧ front x60 = a60 ∧ back x60 = b46 := ⟨by check_refl, by check_refl, by check_refl⟩
def x61 : List Nat := TextPart15.ns124928_125184 ++ TextPart15.ns125184_125440 ++ TextPart15.ns125440_125696 ++ TextPart15.ns125696_125952 ++ TextPart15.ns125952_126208 ++ TextPart15.ns126208_126464 ++ TextPart15.ns126464_126720 ++ TextPart15.ns126720_126976
theorem r61 : x61.length = 2048 ∧ front x61 = a61 ∧ back x61 = b45 := ⟨by check_refl, by check_refl, by check_refl⟩
def x62 : List Nat := TextPart15.ns126976_127232 ++ TextPart15.ns127232_127488 ++ TextPart15.ns127488_127744 ++ TextPart15.ns127744_128000 ++ TextPart15.ns128000_128256 ++ TextPart15.ns128256_128512 ++ TextPart15.ns128512_128768 ++ TextPart15.ns128768_129024
theorem r62 : x62.length = 2048 ∧ front x62 = a62 ∧ back x62 = b44 := ⟨by check_refl, by check_refl, by check_refl⟩
def x63 : List Nat := TextPart15.ns129024_129280 ++ TextPart15.ns129280_129536 ++ TextPart15.ns129536_129792 ++ TextPart15.ns129792_130048 ++ TextPart15.ns130048_130304 ++ TextPart15.ns130304_130560 ++ TextPart15.ns130560_130816 ++ TextPart15.ns130816_131072
theorem r63 : x63.length = 2048 ∧ front x63 = a63 ∧ back x63 = b43 := ⟨by check_refl, by check_refl, by check_refl⟩
def x64 : List Nat := TextPart16.ns131072_131328 ++ TextPart16.ns131328_131584 ++ TextPart16.ns131584_131840 ++ TextPart16.ns131840_132096 ++ TextPart16.ns132096_132352 ++ TextPart16.ns132352_132608 ++ TextPart16.ns132608_132864 ++ TextPart16.ns132864_133120
theorem r64 : x64.length = 2048 ∧ front x64 = a64 ∧ back x64 = b42 := ⟨by check_refl, by check_refl, by check_refl⟩
def x65 : List Nat := TextPart16.ns133120_133376 ++ TextPart16.ns133376_133632 ++ TextPart16.ns133632_133888 ++ TextPart16.ns133888_134144 ++ TextPart16.ns134144_134400 ++ TextPart16.ns134400_134656 ++ TextPart16.ns134656_134912 ++ TextPart16.ns134912_135168
theorem r65 : x65.length = 2048 ∧ front x65 = a65 ∧ back x65 = b41 := ⟨by check_refl, by check_refl, by check_refl⟩
def x66 : List Nat := TextPart16.ns135168_135424 ++ TextPart16.ns135424_135680 ++ TextPart16.ns135680_135936 ++ TextPart16.ns135936_136192 ++ TextPart16.ns136192_136448 ++ TextPart16.ns136448_136704 ++ TextPart16.ns136704_136960 ++ TextPart16.ns136960_137216
theorem r66 : x66.length = 2048 ∧ front x66 = a66 ∧ back x66 = b40 := ⟨by check_refl, by check_refl, by check_refl⟩
def x67 : List Nat := TextPart16.ns137216_137472 ++ TextPart16.ns137472_137728 ++ TextPart16.ns137728_137984 ++ TextPart16.ns137984_138240 ++ TextPart16.ns138240_138496 ++ TextPart16.ns138496_138752 ++ TextPart16.ns138752_139008 ++ TextPart16.ns139008_139264
theorem r67 : x67.length = 2048 ∧ front x67 = a67 ∧ back x67 = b39 := ⟨by check_refl, by check_refl, by check_refl⟩
def x68 : List Nat := TextPart17.ns139264_139520 ++ TextPart17.ns139520_139776 ++ TextPart17.ns139776_140032 ++ TextPart17.ns140032_140288 ++ TextPart17.ns140288_140544 ++ TextPart17.ns140544_140800 ++ TextPart17.ns140800_141056 ++ TextPart17.ns141056_141312
theorem r68 : x68.length = 2048 ∧ front x68 = a68 ∧ back x68 = b38 := ⟨by check_refl, by check_refl, by check_refl⟩
def x69 : List Nat := TextPart17.ns141312_141568 ++ TextPart17.ns141568_141824 ++ TextPart17.ns141824_142080 ++ TextPart17.ns142080_142336 ++ TextPart17.ns142336_142592 ++ TextPart17.ns142592_142848 ++ TextPart17.ns142848_143104 ++ TextPart17.ns143104_143360
theorem r69 : x69.length = 2048 ∧ front x69 = a69 ∧ back x69 = b37 := ⟨by check_refl, by check_refl, by check_refl⟩
def x70 : List Nat := TextPart17.ns143360_143616 ++ TextPart17.ns143616_143872 ++ TextPart17.ns143872_144128 ++ TextPart17.ns144128_144384 ++ TextPart17.ns144384_144640 ++ TextPart17.ns144640_144896 ++ TextPart17.ns144896_145152 ++ TextPart17.ns145152_145408
theorem r70 : x70.length = 2048 ∧ front x70 = a70 ∧ back x70 = b36 := ⟨by check_refl, by check_refl, by check_refl⟩
def x71 : List Nat := TextPart17.ns145408_145664 ++ TextPart17.ns145664_145920 ++ TextPart17.ns145920_146176 ++ TextPart17.ns146176_146432 ++ TextPart17.ns146432_146688 ++ TextPart17.ns146688_146944 ++ TextPart17.ns146944_147200 ++ TextPart17.ns147200_147456
theorem r71 : x71.length = 2048 ∧ front x71 = a71 ∧ back x71 = b35 := ⟨by check_refl, by check_refl, by check_refl⟩
def x72 : List Nat := TextPart18.ns147456_147712 ++ TextPart18.ns147712_147968 ++ TextPart18.ns147968_148224 ++ TextPart18.ns148224_148480 ++ TextPart18.ns148480_148736 ++ TextPart18.ns148736_148992 ++ TextPart18.ns148992_149248 ++ TextPart18.ns149248_149504
theorem r72 : x72.length = 2048 ∧ front x72 = a72 ∧ back x72 = b34 := ⟨by check_refl, by check_refl, by check_refl⟩
def x73 : List Nat := TextPart18.ns149504_149760 ++ TextPart18.ns149760_150016 ++ TextPart18.ns150016_150272 ++ TextPart18.ns150272_150528 ++ TextPart18.ns150528_150784 ++ TextPart18.ns150784_151040 ++ TextPart18.ns151040_151296 ++ TextPart18.ns151296_151552
theorem r73 : x73.length = 2048 ∧ front x73 = a73 ∧ back x73 = b33 := ⟨by check_refl, by check_refl, by check_refl⟩
def x74 : List Nat := TextPart18.ns151552_151808 ++ TextPart18.ns151808_152064 ++ TextPart18.ns152064_152320 ++ TextPart18.ns152320_152576 ++ TextPart18.ns152576_152832 ++ TextPart18.ns152832_153088 ++ TextPart18.ns153088_153344 ++ TextPart18.ns153344_153600
theorem r74 : x74.length = 2048 ∧ front x74 = a74 ∧ back x74 = b32 := ⟨by check_refl, by check_refl, by check_refl⟩
def x75 : List Nat := TextPart18.ns153600_153856 ++ TextPart18.ns153856_154112 ++ TextPart18.ns154112_154368 ++ TextPart18.ns154368_154624 ++ TextPart18.ns154624_154880 ++ TextPart18.ns154880_155136 ++ TextPart18.ns155136_155392 ++ TextPart18.ns155392_155648
theorem r75 : x75.length = 2048 ∧ front x75 = a75 ∧ back x75 = b31 := ⟨by check_refl, by check_refl, by check_refl⟩
def x76 : List Nat := TextPart19.ns155648_155904 ++ TextPart19.ns155904_156160 ++ TextPart19.ns156160_156416 ++ TextPart19.ns156416_156672 ++ TextPart19.ns156672_156928 ++ TextPart19.ns156928_157184 ++ TextPart19.ns157184_157440 ++ TextPart19.ns157440_157696
theorem r76 : x76.length = 2048 ∧ front x76 = a76 ∧ back x76 = b30 := ⟨by check_refl, by check_refl, by check_refl⟩
def x77 : List Nat := TextPart19.ns157696_157952 ++ TextPart19.ns157952_158208 ++ TextPart19.ns158208_158464 ++ TextPart19.ns158464_158720 ++ TextPart19.ns158720_158976 ++ TextPart19.ns158976_159232 ++ TextPart19.ns159232_159488 ++ TextPart19.ns159488_159744
theorem r77 : x77.length = 2048 ∧ front x77 = a77 ∧ back x77 = b29 := ⟨by check_refl, by check_refl, by check_refl⟩
def x78 : List Nat := TextPart19.ns159744_160000 ++ TextPart19.ns160000_160256 ++ TextPart19.ns160256_160512 ++ TextPart19.ns160512_160768 ++ TextPart19.ns160768_161024 ++ TextPart19.ns161024_161280 ++ TextPart19.ns161280_161536 ++ TextPart19.ns161536_161792
theorem r78 : x78.length = 2048 ∧ front x78 = a78 ∧ back x78 = b28 := ⟨by check_refl, by check_refl, by check_refl⟩
def x79 : List Nat := TextPart19.ns161792_162048 ++ TextPart19.ns162048_162304 ++ TextPart19.ns162304_162560 ++ TextPart19.ns162560_162816 ++ TextPart19.ns162816_163072 ++ TextPart19.ns163072_163328 ++ TextPart19.ns163328_163584 ++ TextPart19.ns163584_163840
theorem r79 : x79.length = 2048 ∧ front x79 = a79 ∧ back x79 = b27 := ⟨by check_refl, by check_refl, by check_refl⟩
def x80 : List Nat := TextPart20.ns163840_164096 ++ TextPart20.ns164096_164352 ++ TextPart20.ns164352_164608 ++ TextPart20.ns164608_164864 ++ TextPart20.ns164864_165120 ++ TextPart20.ns165120_165376 ++ TextPart20.ns165376_165632 ++ TextPart20.ns165632_165888
theorem r80 : x80.length = 2048 ∧ front x80 = a80 ∧ back x80 = b26 := ⟨by check_refl, by check_refl, by check_refl⟩
def x81 : List Nat := TextPart20.ns165888_166144 ++ TextPart20.ns166144_166400 ++ TextPart20.ns166400_166656 ++ TextPart20.ns166656_166912 ++ TextPart20.ns166912_167168 ++ TextPart20.ns167168_167424 ++ TextPart20.ns167424_167680 ++ TextPart20.ns167680_167936
theorem r81 : x81.length = 2048 ∧ front x81 = a81 ∧ back x81 = b25 := ⟨by check_refl, by check_refl, by check_refl⟩
def x82 : List Nat := TextPart20.ns167936_168192 ++ TextPart20.ns168192_168448 ++ TextPart20.ns168448_168704 ++ TextPart20.ns168704_168960 ++ TextPart20.ns168960_169216 ++ TextPart20.ns169216_169472 ++ TextPart20.ns169472_169728 ++ TextPart20.ns169728_169984
theorem r82 : x82.length = 2048 ∧ front x82 = a82 ∧ back x82 = b24 := ⟨by check_refl, by check_refl, by check_refl⟩
def x83 : List Nat := TextPart20.ns169984_170240 ++ TextPart20.ns170240_170496 ++ TextPart20.ns170496_170752 ++ TextPart20.ns170752_171008 ++ TextPart20.ns171008_171264 ++ TextPart20.ns171264_171520 ++ TextPart20.ns171520_171776 ++ TextPart20.ns171776_172032
theorem r83 : x83.length = 2048 ∧ front x83 = a83 ∧ back x83 = b23 := ⟨by check_refl, by check_refl, by check_refl⟩
def x84 : List Nat := TextPart21.ns172032_172288 ++ TextPart21.ns172288_172544 ++ TextPart21.ns172544_172800 ++ TextPart21.ns172800_173056 ++ TextPart21.ns173056_173312 ++ TextPart21.ns173312_173568 ++ TextPart21.ns173568_173824 ++ TextPart21.ns173824_174080
theorem r84 : x84.length = 2048 ∧ front x84 = a84 ∧ back x84 = b22 := ⟨by check_refl, by check_refl, by check_refl⟩
def x85 : List Nat := TextPart21.ns174080_174336 ++ TextPart21.ns174336_174592 ++ TextPart21.ns174592_174848 ++ TextPart21.ns174848_175104 ++ TextPart21.ns175104_175360 ++ TextPart21.ns175360_175616 ++ TextPart21.ns175616_175872 ++ TextPart21.ns175872_176128
theorem r85 : x85.length = 2048 ∧ front x85 = a85 ∧ back x85 = b21 := ⟨by check_refl, by check_refl, by check_refl⟩
def x86 : List Nat := TextPart21.ns176128_176384 ++ TextPart21.ns176384_176640 ++ TextPart21.ns176640_176896 ++ TextPart21.ns176896_177152 ++ TextPart21.ns177152_177408 ++ TextPart21.ns177408_177664 ++ TextPart21.ns177664_177920 ++ TextPart21.ns177920_178176
theorem r86 : x86.length = 2048 ∧ front x86 = a86 ∧ back x86 = b20 := ⟨by check_refl, by check_refl, by check_refl⟩
def x87 : List Nat := TextPart21.ns178176_178432 ++ TextPart21.ns178432_178688 ++ TextPart21.ns178688_178944 ++ TextPart21.ns178944_179200 ++ TextPart21.ns179200_179456 ++ TextPart21.ns179456_179712 ++ TextPart21.ns179712_179968 ++ TextPart21.ns179968_180224
theorem r87 : x87.length = 2048 ∧ front x87 = a87 ∧ back x87 = b19 := ⟨by check_refl, by check_refl, by check_refl⟩
def x88 : List Nat := TextPart22.ns180224_180480 ++ TextPart22.ns180480_180736 ++ TextPart22.ns180736_180992 ++ TextPart22.ns180992_181248 ++ TextPart22.ns181248_181504 ++ TextPart22.ns181504_181760 ++ TextPart22.ns181760_182016 ++ TextPart22.ns182016_182272
theorem r88 : x88.length = 2048 ∧ front x88 = a88 ∧ back x88 = b18 := ⟨by check_refl, by check_refl, by check_refl⟩
def x89 : List Nat := TextPart22.ns182272_182528 ++ TextPart22.ns182528_182784 ++ TextPart22.ns182784_183040 ++ TextPart22.ns183040_183296 ++ TextPart22.ns183296_183552 ++ TextPart22.ns183552_183808 ++ TextPart22.ns183808_184064 ++ TextPart22.ns184064_184320
theorem r89 : x89.length = 2048 ∧ front x89 = a89 ∧ back x89 = b17 := ⟨by check_refl, by check_refl, by check_refl⟩
def x90 : List Nat := TextPart22.ns184320_184576 ++ TextPart22.ns184576_184832 ++ TextPart22.ns184832_185088 ++ TextPart22.ns185088_185344 ++ TextPart22.ns185344_185600 ++ TextPart22.ns185600_185856 ++ TextPart22.ns185856_186112 ++ TextPart22.ns186112_186368
theorem r90 : x90.length = 2048 ∧ front x90 = a90 ∧ back x90 = b16 := ⟨by check_refl, by check_refl, by check_refl⟩
def x91 : List Nat := TextPart22.ns186368_186624 ++ TextPart22.ns186624_186880 ++ TextPart22.ns186880_187136 ++ TextPart22.ns187136_187392 ++ TextPart22.ns187392_187648 ++ TextPart22.ns187648_187904 ++ TextPart22.ns187904_188160 ++ TextPart22.ns188160_188416
theorem r91 : x91.length = 2048 ∧ front x91 = a91 ∧ back x91 = b15 := ⟨by check_refl, by check_refl, by check_refl⟩
def x92 : List Nat := TextPart23.ns188416_188672 ++ TextPart23.ns188672_188928 ++ TextPart23.ns188928_189184 ++ TextPart23.ns189184_189440 ++ TextPart23.ns189440_189696 ++ TextPart23.ns189696_189952 ++ TextPart23.ns189952_190208 ++ TextPart23.ns190208_190464
theorem r92 : x92.length = 2048 ∧ front x92 = a92 ∧ back x92 = b14 := ⟨by check_refl, by check_refl, by check_refl⟩
def x93 : List Nat := TextPart23.ns190464_190720 ++ TextPart23.ns190720_190976 ++ TextPart23.ns190976_191232 ++ TextPart23.ns191232_191488 ++ TextPart23.ns191488_191744 ++ TextPart23.ns191744_192000 ++ TextPart23.ns192000_192256 ++ TextPart23.ns192256_192512
theorem r93 : x93.length = 2048 ∧ front x93 = a93 ∧ back x93 = b13 := ⟨by check_refl, by check_refl, by check_refl⟩
def x94 : List Nat := TextPart23.ns192512_192768 ++ TextPart23.ns192768_193024 ++ TextPart23.ns193024_193280 ++ TextPart23.ns193280_193536 ++ TextPart23.ns193536_193792 ++ TextPart23.ns193792_194048 ++ TextPart23.ns194048_194304 ++ TextPart23.ns194304_194560
theorem r94 : x94.length = 2048 ∧ front x94 = a94 ∧ back x94 = b12 := ⟨by check_refl, by check_refl, by check_refl⟩
def x95 : List Nat := TextPart23.ns194560_194816 ++ TextPart23.ns194816_195072 ++ TextPart23.ns195072_195328 ++ TextPart23.ns195328_195584 ++ TextPart23.ns195584_195840 ++ TextPart23.ns195840_196096 ++ TextPart23.ns196096_196352 ++ TextPart23.ns196352_196608
theorem r95 : x95.length = 2048 ∧ front x95 = a95 ∧ back x95 = b11 := ⟨by check_refl, by check_refl, by check_refl⟩
def x96 : List Nat := TextPart24.ns196608_196864 ++ TextPart24.ns196864_197120 ++ TextPart24.ns197120_197376 ++ TextPart24.ns197376_197632 ++ TextPart24.ns197632_197888 ++ TextPart24.ns197888_198144 ++ TextPart24.ns198144_198400 ++ TextPart24.ns198400_198656
theorem r96 : x96.length = 2048 ∧ front x96 = a96 ∧ back x96 = b10 := ⟨by check_refl, by check_refl, by check_refl⟩
def x97 : List Nat := TextPart24.ns198656_198912 ++ TextPart24.ns198912_199168 ++ TextPart24.ns199168_199424 ++ TextPart24.ns199424_199680 ++ TextPart24.ns199680_199936 ++ TextPart24.ns199936_200192 ++ TextPart24.ns200192_200448 ++ TextPart24.ns200448_200704
theorem r97 : x97.length = 2048 ∧ front x97 = a97 ∧ back x97 = b9 := ⟨by check_refl, by check_refl, by check_refl⟩
def x98 : List Nat := TextPart24.ns200704_200960 ++ TextPart24.ns200960_201216 ++ TextPart24.ns201216_201472 ++ TextPart24.ns201472_201728 ++ TextPart24.ns201728_201984 ++ TextPart24.ns201984_202240 ++ TextPart24.ns202240_202496 ++ TextPart24.ns202496_202752
theorem r98 : x98.length = 2048 ∧ front x98 = a98 ∧ back x98 = b8 := ⟨by check_refl, by check_refl, by check_refl⟩
def x99 : List Nat := TextPart24.ns202752_203008 ++ TextPart24.ns203008_203264 ++ TextPart24.ns203264_203520 ++ TextPart24.ns203520_203776 ++ TextPart24.ns203776_204032 ++ TextPart24.ns204032_204288 ++ TextPart24.ns204288_204544 ++ TextPart24.ns204544_204800
theorem r99 : x99.length = 2048 ∧ front x99 = a99 ∧ back x99 = b7 := ⟨by check_refl, by check_refl, by check_refl⟩
def x100 : List Nat := TextPart25.ns204800_205056 ++ TextPart25.ns205056_205312 ++ TextPart25.ns205312_205568 ++ TextPart25.ns205568_205824 ++ TextPart25.ns205824_206080 ++ TextPart25.ns206080_206336 ++ TextPart25.ns206336_206592 ++ TextPart25.ns206592_206848
theorem r100 : x100.length = 2048 ∧ front x100 = a100 ∧ back x100 = b6 := ⟨by check_refl, by check_refl, by check_refl⟩
def x101 : List Nat := TextPart25.ns206848_207104 ++ TextPart25.ns207104_207360 ++ TextPart25.ns207360_207616 ++ TextPart25.ns207616_207872 ++ TextPart25.ns207872_208128 ++ TextPart25.ns208128_208384 ++ TextPart25.ns208384_208640 ++ TextPart25.ns208640_208896
theorem r101 : x101.length = 2048 ∧ front x101 = a101 ∧ back x101 = b5 := ⟨by check_refl, by check_refl, by check_refl⟩
def x102 : List Nat := TextPart25.ns208896_209152 ++ TextPart25.ns209152_209408 ++ TextPart25.ns209408_209664 ++ TextPart25.ns209664_209920 ++ TextPart25.ns209920_210176 ++ TextPart25.ns210176_210432 ++ TextPart25.ns210432_210688 ++ TextPart25.ns210688_210944
theorem r102 : x102.length = 2048 ∧ front x102 = a102 ∧ back x102 = b4 := ⟨by check_refl, by check_refl, by check_refl⟩
def x103 : List Nat := TextPart25.ns210944_211200 ++ TextPart25.ns211200_211456 ++ TextPart25.ns211456_211712 ++ TextPart25.ns211712_211968 ++ TextPart25.ns211968_212224 ++ TextPart25.ns212224_212480 ++ TextPart25.ns212480_212736 ++ TextPart25.ns212736_212992
theorem r103 : x103.length = 2048 ∧ front x103 = a103 ∧ back x103 = b3 := ⟨by check_refl, by check_refl, by check_refl⟩
def x104 : List Nat := TextPart26.ns212992_213248 ++ TextPart26.ns213248_213504 ++ TextPart26.ns213504_213760 ++ TextPart26.ns213760_214016 ++ TextPart26.ns214016_214272 ++ TextPart26.ns214272_214528 ++ TextPart26.ns214528_214784 ++ TextPart26.ns214784_215040
theorem r104 : x104.length = 2048 ∧ front x104 = a104 ∧ back x104 = b2 := ⟨by check_refl, by check_refl, by check_refl⟩
def x105 : List Nat := TextPart26.ns215040_215296 ++ TextPart26.ns215296_215552 ++ TextPart26.ns215552_215808 ++ TextPart26.ns215808_216064 ++ TextPart26.ns216064_216320 ++ TextPart26.ns216320_216576 ++ TextPart26.ns216576_216832 ++ TextPart26.ns216832_217088
theorem r105 : x105.length = 2048 ∧ front x105 = a105 ∧ back x105 = b1 := ⟨by check_refl, by check_refl, by check_refl⟩
def x106 : List Nat := TextPart26.ns217088_217344 ++ TextPart26.ns217344_217600 ++ TextPart26.ns217600_217856 ++ TextPart26.ns217856_218112 ++ TextPart26.ns218112_218368 ++ TextPart26.ns218368_218624 ++ TextPart26.ns218624_218880 ++ TextPart26.ns218880_219136
theorem r106 : x106.length = 2048 ∧ front x106 = a106 ∧ back x106 = b0 := ⟨by check_refl, by check_refl, by check_refl⟩
def rows : List (List Nat) := [x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106]
theorem text_rows : rows.flatten = TextFull.heights := by check_refl
theorem lengths : rows.map List.length = List.replicate 107 2048 := by
  simp only [rows, List.map_cons, List.map_nil, r0.1, r1.1, r2.1, r3.1, r4.1, r5.1, r6.1, r7.1, r8.1, r9.1, r10.1, r11.1, r12.1, r13.1, r14.1, r15.1, r16.1, r17.1, r18.1, r19.1, r20.1, r21.1, r22.1, r23.1, r24.1, r25.1, r26.1, r27.1, r28.1, r29.1, r30.1, r31.1, r32.1, r33.1, r34.1, r35.1, r36.1, r37.1, r38.1, r39.1, r40.1, r41.1, r42.1, r43.1, r44.1, r45.1, r46.1, r47.1, r48.1, r49.1, r50.1, r51.1, r52.1, r53.1, r54.1, r55.1, r56.1, r57.1, r58.1, r59.1, r60.1, r61.1, r62.1, r63.1, r64.1, r65.1, r66.1, r67.1, r68.1, r69.1, r70.1, r71.1, r72.1, r73.1, r74.1, r75.1, r76.1, r77.1, r78.1, r79.1, r80.1, r81.1, r82.1, r83.1, r84.1, r85.1, r86.1, r87.1, r88.1, r89.1, r90.1, r91.1, r92.1, r93.1, r94.1, r95.1, r96.1, r97.1, r98.1, r99.1, r100.1, r101.1, r102.1, r103.1, r104.1, r105.1, r106.1]
  rfl
theorem a_ok : rows.map front = A := by
  simp only [rows, A, List.map_cons, List.map_nil, r0.2.1, r1.2.1, r2.2.1, r3.2.1, r4.2.1, r5.2.1, r6.2.1, r7.2.1, r8.2.1, r9.2.1, r10.2.1, r11.2.1, r12.2.1, r13.2.1, r14.2.1, r15.2.1, r16.2.1, r17.2.1, r18.2.1, r19.2.1, r20.2.1, r21.2.1, r22.2.1, r23.2.1, r24.2.1, r25.2.1, r26.2.1, r27.2.1, r28.2.1, r29.2.1, r30.2.1, r31.2.1, r32.2.1, r33.2.1, r34.2.1, r35.2.1, r36.2.1, r37.2.1, r38.2.1, r39.2.1, r40.2.1, r41.2.1, r42.2.1, r43.2.1, r44.2.1, r45.2.1, r46.2.1, r47.2.1, r48.2.1, r49.2.1, r50.2.1, r51.2.1, r52.2.1, r53.2.1, r54.2.1, r55.2.1, r56.2.1, r57.2.1, r58.2.1, r59.2.1, r60.2.1, r61.2.1, r62.2.1, r63.2.1, r64.2.1, r65.2.1, r66.2.1, r67.2.1, r68.2.1, r69.2.1, r70.2.1, r71.2.1, r72.2.1, r73.2.1, r74.2.1, r75.2.1, r76.2.1, r77.2.1, r78.2.1, r79.2.1, r80.2.1, r81.2.1, r82.2.1, r83.2.1, r84.2.1, r85.2.1, r86.2.1, r87.2.1, r88.2.1, r89.2.1, r90.2.1, r91.2.1, r92.2.1, r93.2.1, r94.2.1, r95.2.1, r96.2.1, r97.2.1, r98.2.1, r99.2.1, r100.2.1, r101.2.1, r102.2.1, r103.2.1, r104.2.1, r105.2.1, r106.2.1]
theorem b_ok : (rows.map back).reverse = B := by
  simp only [rows, List.map_cons, List.map_nil, r0.2.2, r1.2.2, r2.2.2, r3.2.2, r4.2.2, r5.2.2, r6.2.2, r7.2.2, r8.2.2, r9.2.2, r10.2.2, r11.2.2, r12.2.2, r13.2.2, r14.2.2, r15.2.2, r16.2.2, r17.2.2, r18.2.2, r19.2.2, r20.2.2, r21.2.2, r22.2.2, r23.2.2, r24.2.2, r25.2.2, r26.2.2, r27.2.2, r28.2.2, r29.2.2, r30.2.2, r31.2.2, r32.2.2, r33.2.2, r34.2.2, r35.2.2, r36.2.2, r37.2.2, r38.2.2, r39.2.2, r40.2.2, r41.2.2, r42.2.2, r43.2.2, r44.2.2, r45.2.2, r46.2.2, r47.2.2, r48.2.2, r49.2.2, r50.2.2, r51.2.2, r52.2.2, r53.2.2, r54.2.2, r55.2.2, r56.2.2, r57.2.2, r58.2.2, r59.2.2, r60.2.2, r61.2.2, r62.2.2, r63.2.2, r64.2.2, r65.2.2, r66.2.2, r67.2.2, r68.2.2, r69.2.2, r70.2.2, r71.2.2, r72.2.2, r73.2.2, r74.2.2, r75.2.2, r76.2.2, r77.2.2, r78.2.2, r79.2.2, r80.2.2, r81.2.2, r82.2.2, r83.2.2, r84.2.2, r85.2.2, r86.2.2, r87.2.2, r88.2.2, r89.2.2, r90.2.2, r91.2.2, r92.2.2, r93.2.2, r94.2.2, r95.2.2, r96.2.2, r97.2.2, r98.2.2, r99.2.2, r100.2.2, r101.2.2, r102.2.2, r103.2.2, r104.2.2, r105.2.2, r106.2.2]
  check_refl
theorem from_file :
    ∃ q : Fin 219136 → Nat,
      String.join ((List.ofFn q).map (fun a => toString a ++ "\n")) = TextFull.inputText ∧
      List.ofFn q = rows.flatten ∧
      rows.map List.length = List.replicate 107 2048 ∧
      rows.map front = A ∧ (rows.map back).reverse = B := by
  obtain ⟨q, h, t⟩ := TextFull.exact_file
  exact ⟨q, t, h.trans text_rows.symm, lengths, a_ok, b_ok⟩
end InputRows
end

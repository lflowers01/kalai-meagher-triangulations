/-
Copyright 2026 Lucas Daniel Flowers.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import KalaiMeagher.Defs
import KalaiMeagher.Bridge
import KalaiMeagher.CertDataSmall
import KalaiMeagher.CertDataTenA
import KalaiMeagher.CertDataTenB
import KalaiMeagher.FastSoundness

/-!
# Kernel Certificate Assembly for `4 ≤ n ≤ 10`, Hilton-Milner, and Fractional Cliques

Chains the pre-compiled 60-bit subgoal and stage-chunk theorems from `CertDataSmall`,
`CertDataTenA`, and `CertDataTenB` through `FastSoundness`, and replays the mask-table,
ear-chord, Hilton-Milner witness, and primal/dual fractional-clique checks via `decide +kernel`.
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace KalaiMeagher

private theorem catalan_4_sub_3 : catalan (4 - 3) = 1 := by
  simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

private theorem catalan_5_sub_3 : catalan (5 - 3) = 2 := by
  simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

private theorem catalan_6_sub_3 : catalan (6 - 3) = 5 := by
  simp [catalan_eq_centralBinom_div, Nat.centralBinom, Nat.choose]

private theorem catalan_7_sub_3 : catalan (7 - 3) = 14 := catalan_four
private theorem catalan_8_sub_3 : catalan (8 - 3) = 42 := catalan_five
private theorem catalan_9_sub_3 : catalan (9 - 3) = 132 := catalan_six
private theorem catalan_10_sub_3 : catalan (10 - 3) = 429 := catalan_seven

private theorem masks4Lit_ok : masks4Lit = (triMasks 4).toList.map UInt64.toNat := by decide +kernel
private theorem masks5Lit_ok : masks5Lit = (triMasks 5).toList.map UInt64.toNat := by decide +kernel
private theorem masks6Lit_ok : masks6Lit = (triMasks 6).toList.map UInt64.toNat := by decide +kernel
private theorem masks7Lit_ok : masks7Lit = (triMasks 7).toList.map UInt64.toNat := by decide +kernel
private theorem masks8Lit_ok : masks8Lit = (triMasks 8).toList.map UInt64.toNat := by decide +kernel
private theorem masks9Lit_ok : masks9Lit = (triMasks 9).toList.map UInt64.toNat := by decide +kernel
private theorem masks10Lit_ok : masks10Lit = (triMasks 10).toList.map UInt64.toNat := by decide +kernel

private theorem ekr4_ears : checkEarBits 4 ekrEarBits4 = true := by decide +kernel
private theorem ekr5_ears : checkEarBits 5 ekrEarBits5 = true := by decide +kernel
private theorem ekr6_ears : checkEarBits 6 ekrEarBits6 = true := by decide +kernel
private theorem ekr7_ears : checkEarBits 7 ekrEarBits7 = true := by decide +kernel
private theorem ekr8_ears : checkEarBits 8 ekrEarBits8 = true := by decide +kernel
private theorem ekr9_ears : checkEarBits 9 ekrEarBits9 = true := by decide +kernel
private theorem ekr10_ears : checkEarBits 10 ekrEarBits10 = true := by decide +kernel

private theorem ekr4_sub : EkrSubTable 2 mt4Root ekrEarBits4 1 subSpecT4Root 0 :=
  ekrSubTable_zero 2 mt4Root ekrEarBits4 1 subSpecT4Root

private theorem ekr4_proved :
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 4 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      ℱ.card ≤ catalan (4 - 3)) ∧
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 4 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      (ℱ.card = catalan (4 - 3) ↔ ∃ e, IsEarStar 4 e ℱ)) := by
  have st0 := ekrAvail_init 1 mt4_ok gen4_ok avail4_init_ok
  have st1 := ekrAvail_step st0 ekr4_sub s4_ok_0
  exact ekrAvail_finish (by decide) (by decide) masks4Lit_ok catalan_4_sub_3 ekr4_ears st1 avail4_end_ok

private theorem ekr5_sub : EkrSubTable 5 mt5Root ekrEarBits5 2 subSpecT5Root 0 :=
  ekrSubTable_zero 5 mt5Root ekrEarBits5 2 subSpecT5Root

private theorem ekr5_proved :
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 5 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      ℱ.card ≤ catalan (5 - 3)) ∧
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 5 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      (ℱ.card = catalan (5 - 3) ↔ ∃ e, IsEarStar 5 e ℱ)) := by
  have st0 := ekrAvail_init 2 mt5_ok gen5_ok avail5_init_ok
  have st1 := ekrAvail_step st0 ekr5_sub s5_ok_0
  exact ekrAvail_finish (by decide) (by decide) masks5Lit_ok catalan_5_sub_3 ekr5_ears st1 avail5_end_ok

private theorem ekr6_sub : EkrSubTable 14 mt6Root ekrEarBits6 5 subSpecT6Root 1 := by
  have hlen : masks6Lit.length = 14 := gen_masks_len gen6_ok
  have h0 := ekrSubTable_zero 14 mt6Root ekrEarBits6 5 subSpecT6Root
  have h1 := ekrSubTable_step mt6_ok hlen h0 sub6_ok_0
  exact h1

private theorem ekr6_proved :
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 6 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      ℱ.card ≤ catalan (6 - 3)) ∧
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 6 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      (ℱ.card = catalan (6 - 3) ↔ ∃ e, IsEarStar 6 e ℱ)) := by
  have st0 := ekrAvail_init 5 mt6_ok gen6_ok avail6_init_ok
  have st1 := ekrAvail_step st0 ekr6_sub s6_ok_0
  have st2 := ekrAvail_step st1 ekr6_sub s6_ok_1
  exact ekrAvail_finish (by decide) (by decide) masks6Lit_ok catalan_6_sub_3 ekr6_ears st2 avail6_end_ok

private theorem ekr7_sub : EkrSubTable 42 mt7Root ekrEarBits7 14 subSpecT7Root 2 := by
  have hlen : masks7Lit.length = 42 := gen_masks_len gen7_ok
  have h0 := ekrSubTable_zero 42 mt7Root ekrEarBits7 14 subSpecT7Root
  have h1 := ekrSubTable_step mt7_ok hlen h0 sub7_ok_0
  have h2 := ekrSubTable_step mt7_ok hlen h1 sub7_ok_1
  exact h2

private theorem ekr7_proved :
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 7 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      ℱ.card ≤ catalan (7 - 3)) ∧
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 7 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      (ℱ.card = catalan (7 - 3) ↔ ∃ e, IsEarStar 7 e ℱ)) := by
  have st0 := ekrAvail_init 14 mt7_ok gen7_ok avail7_init_ok
  have st1 := ekrAvail_step st0 ekr7_sub s7_ok_0
  have st2 := ekrAvail_step st1 ekr7_sub s7_ok_1
  exact ekrAvail_finish (by decide) (by decide) masks7Lit_ok catalan_7_sub_3 ekr7_ears st2 avail7_end_ok

private theorem ekr8_sub : EkrSubTable 132 mt8Root ekrEarBits8 42 subSpecT8Root 8 := by
  have hlen : masks8Lit.length = 132 := gen_masks_len gen8_ok
  have h0 := ekrSubTable_zero 132 mt8Root ekrEarBits8 42 subSpecT8Root
  have h1 := ekrSubTable_step mt8_ok hlen h0 sub8_ok_0
  have h2 := ekrSubTable_step mt8_ok hlen h1 sub8_ok_1
  have h3 := ekrSubTable_step mt8_ok hlen h2 sub8_ok_2
  have h4 := ekrSubTable_step mt8_ok hlen h3 sub8_ok_3
  have h5 := ekrSubTable_step mt8_ok hlen h4 sub8_ok_4
  have h6 := ekrSubTable_step mt8_ok hlen h5 sub8_ok_5
  have h7 := ekrSubTable_step mt8_ok hlen h6 sub8_ok_6
  have h8 := ekrSubTable_step mt8_ok hlen h7 sub8_ok_7
  exact h8

private theorem ekr8_proved :
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 8 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      ℱ.card ≤ catalan (8 - 3)) ∧
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 8 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      (ℱ.card = catalan (8 - 3) ↔ ∃ e, IsEarStar 8 e ℱ)) := by
  have st0 := ekrAvail_init 42 mt8_ok gen8_ok avail8_init_ok
  have st1 := ekrAvail_step st0 ekr8_sub s8_ok_0
  have st2 := ekrAvail_step st1 ekr8_sub s8_ok_1
  have st3 := ekrAvail_step st2 ekr8_sub s8_ok_2
  have st4 := ekrAvail_step st3 ekr8_sub s8_ok_3
  have st5 := ekrAvail_step st4 ekr8_sub s8_ok_4
  have st6 := ekrAvail_step st5 ekr8_sub s8_ok_5
  exact ekrAvail_finish (by decide) (by decide) masks8Lit_ok catalan_8_sub_3 ekr8_ears st6 avail8_end_ok

private theorem ekr9_sub : EkrSubTable 429 mt9Root ekrEarBits9 132 subSpecT9Root 36 := by
  have hlen : masks9Lit.length = 429 := gen_masks_len gen9_ok
  have h0 := ekrSubTable_zero 429 mt9Root ekrEarBits9 132 subSpecT9Root
  have h1 := ekrSubTable_step mt9_ok hlen h0 sub9_ok_0
  have h2 := ekrSubTable_step mt9_ok hlen h1 sub9_ok_1
  have h3 := ekrSubTable_step mt9_ok hlen h2 sub9_ok_2
  have h4 := ekrSubTable_step mt9_ok hlen h3 sub9_ok_3
  have h5 := ekrSubTable_step mt9_ok hlen h4 sub9_ok_4
  have h6 := ekrSubTable_step mt9_ok hlen h5 sub9_ok_5
  have h7 := ekrSubTable_step mt9_ok hlen h6 sub9_ok_6
  have h8 := ekrSubTable_step mt9_ok hlen h7 sub9_ok_7
  have h9 := ekrSubTable_step mt9_ok hlen h8 sub9_ok_8
  have h10 := ekrSubTable_step mt9_ok hlen h9 sub9_ok_9
  have h11 := ekrSubTable_step mt9_ok hlen h10 sub9_ok_10
  have h12 := ekrSubTable_step mt9_ok hlen h11 sub9_ok_11
  have h13 := ekrSubTable_step mt9_ok hlen h12 sub9_ok_12
  have h14 := ekrSubTable_step mt9_ok hlen h13 sub9_ok_13
  have h15 := ekrSubTable_step mt9_ok hlen h14 sub9_ok_14
  have h16 := ekrSubTable_step mt9_ok hlen h15 sub9_ok_15
  have h17 := ekrSubTable_step mt9_ok hlen h16 sub9_ok_16
  have h18 := ekrSubTable_step mt9_ok hlen h17 sub9_ok_17
  have h19 := ekrSubTable_step mt9_ok hlen h18 sub9_ok_18
  have h20 := ekrSubTable_step mt9_ok hlen h19 sub9_ok_19
  have h21 := ekrSubTable_step mt9_ok hlen h20 sub9_ok_20
  have h22 := ekrSubTable_step mt9_ok hlen h21 sub9_ok_21
  have h23 := ekrSubTable_step mt9_ok hlen h22 sub9_ok_22
  have h24 := ekrSubTable_step mt9_ok hlen h23 sub9_ok_23
  have h25 := ekrSubTable_step mt9_ok hlen h24 sub9_ok_24
  have h26 := ekrSubTable_step mt9_ok hlen h25 sub9_ok_25
  have h27 := ekrSubTable_step mt9_ok hlen h26 sub9_ok_26
  have h28 := ekrSubTable_step mt9_ok hlen h27 sub9_ok_27
  have h29 := ekrSubTable_step mt9_ok hlen h28 sub9_ok_28
  have h30 := ekrSubTable_step mt9_ok hlen h29 sub9_ok_29
  have h31 := ekrSubTable_step mt9_ok hlen h30 sub9_ok_30
  have h32 := ekrSubTable_step mt9_ok hlen h31 sub9_ok_31
  have h33 := ekrSubTable_step mt9_ok hlen h32 sub9_ok_32
  have h34 := ekrSubTable_step mt9_ok hlen h33 sub9_ok_33
  have h35 := ekrSubTable_step mt9_ok hlen h34 sub9_ok_34
  have h36 := ekrSubTable_step mt9_ok hlen h35 sub9_ok_35
  exact h36

private theorem ekr9_proved :
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 9 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      ℱ.card ≤ catalan (9 - 3)) ∧
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 9 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      (ℱ.card = catalan (9 - 3) ↔ ∃ e, IsEarStar 9 e ℱ)) := by
  have st0 := ekrAvail_init 132 mt9_ok gen9_ok avail9_init_ok
  have st1 := ekrAvail_step st0 ekr9_sub s9_ok_0
  have st2 := ekrAvail_step st1 ekr9_sub s9_ok_1
  have st3 := ekrAvail_step st2 ekr9_sub s9_ok_2
  have st4 := ekrAvail_step st3 ekr9_sub s9_ok_3
  have st5 := ekrAvail_step st4 ekr9_sub s9_ok_4
  have st6 := ekrAvail_step st5 ekr9_sub s9_ok_5
  have st7 := ekrAvail_step st6 ekr9_sub s9_ok_6
  have st8 := ekrAvail_step st7 ekr9_sub s9_ok_7
  have st9 := ekrAvail_step st8 ekr9_sub s9_ok_8
  have st10 := ekrAvail_step st9 ekr9_sub s9_ok_9
  have st11 := ekrAvail_step st10 ekr9_sub s9_ok_10
  have st12 := ekrAvail_step st11 ekr9_sub s9_ok_11
  have st13 := ekrAvail_step st12 ekr9_sub s9_ok_12
  have st14 := ekrAvail_step st13 ekr9_sub s9_ok_13
  have st15 := ekrAvail_step st14 ekr9_sub s9_ok_14
  have st16 := ekrAvail_step st15 ekr9_sub s9_ok_15
  exact ekrAvail_finish (by decide) (by decide) masks9Lit_ok catalan_9_sub_3 ekr9_ears st16 avail9_end_ok

private theorem ekr10_sub : EkrSubTable 1430 mt10Root ekrEarBits10 429 subSpecT10Root 157 := by
  have hlen : masks10Lit.length = 1430 := gen_masks_len gen10_ok
  have h0 := ekrSubTable_zero 1430 mt10Root ekrEarBits10 429 subSpecT10Root
  have h1 := ekrSubTable_step mt10_ok hlen h0 sub10_ok_0
  have h2 := ekrSubTable_step mt10_ok hlen h1 sub10_ok_1
  have h3 := ekrSubTable_step mt10_ok hlen h2 sub10_ok_2
  have h4 := ekrSubTable_step mt10_ok hlen h3 sub10_ok_3
  have h5 := ekrSubTable_step mt10_ok hlen h4 sub10_ok_4
  have h6 := ekrSubTable_step mt10_ok hlen h5 sub10_ok_5
  have h7 := ekrSubTable_step mt10_ok hlen h6 sub10_ok_6
  have h8 := ekrSubTable_step mt10_ok hlen h7 sub10_ok_7
  have h9 := ekrSubTable_step mt10_ok hlen h8 sub10_ok_8
  have h10 := ekrSubTable_step mt10_ok hlen h9 sub10_ok_9
  have h11 := ekrSubTable_step mt10_ok hlen h10 sub10_ok_10
  have h12 := ekrSubTable_step mt10_ok hlen h11 sub10_ok_11
  have h13 := ekrSubTable_step mt10_ok hlen h12 sub10_ok_12
  have h14 := ekrSubTable_step mt10_ok hlen h13 sub10_ok_13
  have h15 := ekrSubTable_step mt10_ok hlen h14 sub10_ok_14
  have h16 := ekrSubTable_step mt10_ok hlen h15 sub10_ok_15
  have h17 := ekrSubTable_step mt10_ok hlen h16 sub10_ok_16
  have h18 := ekrSubTable_step mt10_ok hlen h17 sub10_ok_17
  have h19 := ekrSubTable_step mt10_ok hlen h18 sub10_ok_18
  have h20 := ekrSubTable_step mt10_ok hlen h19 sub10_ok_19
  have h21 := ekrSubTable_step mt10_ok hlen h20 sub10_ok_20
  have h22 := ekrSubTable_step mt10_ok hlen h21 sub10_ok_21
  have h23 := ekrSubTable_step mt10_ok hlen h22 sub10_ok_22
  have h24 := ekrSubTable_step mt10_ok hlen h23 sub10_ok_23
  have h25 := ekrSubTable_step mt10_ok hlen h24 sub10_ok_24
  have h26 := ekrSubTable_step mt10_ok hlen h25 sub10_ok_25
  have h27 := ekrSubTable_step mt10_ok hlen h26 sub10_ok_26
  have h28 := ekrSubTable_step mt10_ok hlen h27 sub10_ok_27
  have h29 := ekrSubTable_step mt10_ok hlen h28 sub10_ok_28
  have h30 := ekrSubTable_step mt10_ok hlen h29 sub10_ok_29
  have h31 := ekrSubTable_step mt10_ok hlen h30 sub10_ok_30
  have h32 := ekrSubTable_step mt10_ok hlen h31 sub10_ok_31
  have h33 := ekrSubTable_step mt10_ok hlen h32 sub10_ok_32
  have h34 := ekrSubTable_step mt10_ok hlen h33 sub10_ok_33
  have h35 := ekrSubTable_step mt10_ok hlen h34 sub10_ok_34
  have h36 := ekrSubTable_step mt10_ok hlen h35 sub10_ok_35
  have h37 := ekrSubTable_step mt10_ok hlen h36 sub10_ok_36
  have h38 := ekrSubTable_step mt10_ok hlen h37 sub10_ok_37
  have h39 := ekrSubTable_step mt10_ok hlen h38 sub10_ok_38
  have h40 := ekrSubTable_step mt10_ok hlen h39 sub10_ok_39
  have h41 := ekrSubTable_step mt10_ok hlen h40 sub10_ok_40
  have h42 := ekrSubTable_step mt10_ok hlen h41 sub10_ok_41
  have h43 := ekrSubTable_step mt10_ok hlen h42 sub10_ok_42
  have h44 := ekrSubTable_step mt10_ok hlen h43 sub10_ok_43
  have h45 := ekrSubTable_step mt10_ok hlen h44 sub10_ok_44
  have h46 := ekrSubTable_step mt10_ok hlen h45 sub10_ok_45
  have h47 := ekrSubTable_step mt10_ok hlen h46 sub10_ok_46
  have h48 := ekrSubTable_step mt10_ok hlen h47 sub10_ok_47
  have h49 := ekrSubTable_step mt10_ok hlen h48 sub10_ok_48
  have h50 := ekrSubTable_step mt10_ok hlen h49 sub10_ok_49
  have h51 := ekrSubTable_step mt10_ok hlen h50 sub10_ok_50
  have h52 := ekrSubTable_step mt10_ok hlen h51 sub10_ok_51
  have h53 := ekrSubTable_step mt10_ok hlen h52 sub10_ok_52
  have h54 := ekrSubTable_step mt10_ok hlen h53 sub10_ok_53
  have h55 := ekrSubTable_step mt10_ok hlen h54 sub10_ok_54
  have h56 := ekrSubTable_step mt10_ok hlen h55 sub10_ok_55
  have h57 := ekrSubTable_step mt10_ok hlen h56 sub10_ok_56
  have h58 := ekrSubTable_step mt10_ok hlen h57 sub10_ok_57
  have h59 := ekrSubTable_step mt10_ok hlen h58 sub10_ok_58
  have h60 := ekrSubTable_step mt10_ok hlen h59 sub10_ok_59
  have h61 := ekrSubTable_step mt10_ok hlen h60 sub10_ok_60
  have h62 := ekrSubTable_step mt10_ok hlen h61 sub10_ok_61
  have h63 := ekrSubTable_step mt10_ok hlen h62 sub10_ok_62
  have h64 := ekrSubTable_step mt10_ok hlen h63 sub10_ok_63
  have h65 := ekrSubTable_step mt10_ok hlen h64 sub10_ok_64
  have h66 := ekrSubTable_step mt10_ok hlen h65 sub10_ok_65
  have h67 := ekrSubTable_step mt10_ok hlen h66 sub10_ok_66
  have h68 := ekrSubTable_step mt10_ok hlen h67 sub10_ok_67
  have h69 := ekrSubTable_step mt10_ok hlen h68 sub10_ok_68
  have h70 := ekrSubTable_step mt10_ok hlen h69 sub10_ok_69
  have h71 := ekrSubTable_step mt10_ok hlen h70 sub10_ok_70
  have h72 := ekrSubTable_step mt10_ok hlen h71 sub10_ok_71
  have h73 := ekrSubTable_step mt10_ok hlen h72 sub10_ok_72
  have h74 := ekrSubTable_step mt10_ok hlen h73 sub10_ok_73
  have h75 := ekrSubTable_step mt10_ok hlen h74 sub10_ok_74
  have h76 := ekrSubTable_step mt10_ok hlen h75 sub10_ok_75
  have h77 := ekrSubTable_step mt10_ok hlen h76 sub10_ok_76
  have h78 := ekrSubTable_step mt10_ok hlen h77 sub10_ok_77
  have h79 := ekrSubTable_step mt10_ok hlen h78 sub10_ok_78
  have h80 := ekrSubTable_step mt10_ok hlen h79 sub10_ok_79
  have h81 := ekrSubTable_step mt10_ok hlen h80 sub10_ok_80
  have h82 := ekrSubTable_step mt10_ok hlen h81 sub10_ok_81
  have h83 := ekrSubTable_step mt10_ok hlen h82 sub10_ok_82
  have h84 := ekrSubTable_step mt10_ok hlen h83 sub10_ok_83
  have h85 := ekrSubTable_step mt10_ok hlen h84 sub10_ok_84
  have h86 := ekrSubTable_step mt10_ok hlen h85 sub10_ok_85
  have h87 := ekrSubTable_step mt10_ok hlen h86 sub10_ok_86
  have h88 := ekrSubTable_step mt10_ok hlen h87 sub10_ok_87
  have h89 := ekrSubTable_step mt10_ok hlen h88 sub10_ok_88
  have h90 := ekrSubTable_step mt10_ok hlen h89 sub10_ok_89
  have h91 := ekrSubTable_step mt10_ok hlen h90 sub10_ok_90
  have h92 := ekrSubTable_step mt10_ok hlen h91 sub10_ok_91
  have h93 := ekrSubTable_step mt10_ok hlen h92 sub10_ok_92
  have h94 := ekrSubTable_step mt10_ok hlen h93 sub10_ok_93
  have h95 := ekrSubTable_step mt10_ok hlen h94 sub10_ok_94
  have h96 := ekrSubTable_step mt10_ok hlen h95 sub10_ok_95
  have h97 := ekrSubTable_step mt10_ok hlen h96 sub10_ok_96
  have h98 := ekrSubTable_step mt10_ok hlen h97 sub10_ok_97
  have h99 := ekrSubTable_step mt10_ok hlen h98 sub10_ok_98
  have h100 := ekrSubTable_step mt10_ok hlen h99 sub10_ok_99
  have h101 := ekrSubTable_step mt10_ok hlen h100 sub10_ok_100
  have h102 := ekrSubTable_step mt10_ok hlen h101 sub10_ok_101
  have h103 := ekrSubTable_step mt10_ok hlen h102 sub10_ok_102
  have h104 := ekrSubTable_step mt10_ok hlen h103 sub10_ok_103
  have h105 := ekrSubTable_step mt10_ok hlen h104 sub10_ok_104
  have h106 := ekrSubTable_step mt10_ok hlen h105 sub10_ok_105
  have h107 := ekrSubTable_step mt10_ok hlen h106 sub10_ok_106
  have h108 := ekrSubTable_step mt10_ok hlen h107 sub10_ok_107
  have h109 := ekrSubTable_step mt10_ok hlen h108 sub10_ok_108
  have h110 := ekrSubTable_step mt10_ok hlen h109 sub10_ok_109
  have h111 := ekrSubTable_step mt10_ok hlen h110 sub10_ok_110
  have h112 := ekrSubTable_step mt10_ok hlen h111 sub10_ok_111
  have h113 := ekrSubTable_step mt10_ok hlen h112 sub10_ok_112
  have h114 := ekrSubTable_step mt10_ok hlen h113 sub10_ok_113
  have h115 := ekrSubTable_step mt10_ok hlen h114 sub10_ok_114
  have h116 := ekrSubTable_step mt10_ok hlen h115 sub10_ok_115
  have h117 := ekrSubTable_step mt10_ok hlen h116 sub10_ok_116
  have h118 := ekrSubTable_step mt10_ok hlen h117 sub10_ok_117
  have h119 := ekrSubTable_step mt10_ok hlen h118 sub10_ok_118
  have h120 := ekrSubTable_step mt10_ok hlen h119 sub10_ok_119
  have h121 := ekrSubTable_step mt10_ok hlen h120 sub10_ok_120
  have h122 := ekrSubTable_step mt10_ok hlen h121 sub10_ok_121
  have h123 := ekrSubTable_step mt10_ok hlen h122 sub10_ok_122
  have h124 := ekrSubTable_step mt10_ok hlen h123 sub10_ok_123
  have h125 := ekrSubTable_step mt10_ok hlen h124 sub10_ok_124
  have h126 := ekrSubTable_step mt10_ok hlen h125 sub10_ok_125
  have h127 := ekrSubTable_step mt10_ok hlen h126 sub10_ok_126
  have h128 := ekrSubTable_step mt10_ok hlen h127 sub10_ok_127
  have h129 := ekrSubTable_step mt10_ok hlen h128 sub10_ok_128
  have h130 := ekrSubTable_step mt10_ok hlen h129 sub10_ok_129
  have h131 := ekrSubTable_step mt10_ok hlen h130 sub10_ok_130
  have h132 := ekrSubTable_step mt10_ok hlen h131 sub10_ok_131
  have h133 := ekrSubTable_step mt10_ok hlen h132 sub10_ok_132
  have h134 := ekrSubTable_step mt10_ok hlen h133 sub10_ok_133
  have h135 := ekrSubTable_step mt10_ok hlen h134 sub10_ok_134
  have h136 := ekrSubTable_step mt10_ok hlen h135 sub10_ok_135
  have h137 := ekrSubTable_step mt10_ok hlen h136 sub10_ok_136
  have h138 := ekrSubTable_step mt10_ok hlen h137 sub10_ok_137
  have h139 := ekrSubTable_step mt10_ok hlen h138 sub10_ok_138
  have h140 := ekrSubTable_step mt10_ok hlen h139 sub10_ok_139
  have h141 := ekrSubTable_step mt10_ok hlen h140 sub10_ok_140
  have h142 := ekrSubTable_step mt10_ok hlen h141 sub10_ok_141
  have h143 := ekrSubTable_step mt10_ok hlen h142 sub10_ok_142
  have h144 := ekrSubTable_step mt10_ok hlen h143 sub10_ok_143
  have h145 := ekrSubTable_step mt10_ok hlen h144 sub10_ok_144
  have h146 := ekrSubTable_step mt10_ok hlen h145 sub10_ok_145
  have h147 := ekrSubTable_step mt10_ok hlen h146 sub10_ok_146
  have h148 := ekrSubTable_step mt10_ok hlen h147 sub10_ok_147
  have h149 := ekrSubTable_step mt10_ok hlen h148 sub10_ok_148
  have h150 := ekrSubTable_step mt10_ok hlen h149 sub10_ok_149
  have h151 := ekrSubTable_step mt10_ok hlen h150 sub10_ok_150
  have h152 := ekrSubTable_step mt10_ok hlen h151 sub10_ok_151
  have h153 := ekrSubTable_step mt10_ok hlen h152 sub10_ok_152
  have h154 := ekrSubTable_step mt10_ok hlen h153 sub10_ok_153
  have h155 := ekrSubTable_step mt10_ok hlen h154 sub10_ok_154
  have h156 := ekrSubTable_step mt10_ok hlen h155 sub10_ok_155
  have h157 := ekrSubTable_step mt10_ok hlen h156 sub10_ok_156
  exact h157

private theorem ekr10_proved :
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 10 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      ℱ.card ≤ catalan (10 - 3)) ∧
    (∀ ℱ : Finset (Finset (ℕ × ℕ)),
      (∀ T ∈ ℱ, IsTriangulation 10 T) →
      (∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) →
      (ℱ.card = catalan (10 - 3) ↔ ∃ e, IsEarStar 10 e ℱ)) := by
  have st0 := ekrAvail_init 429 mt10_ok gen10_ok avail10_init_ok
  have st1 := ekrAvail_step st0 ekr10_sub s10_ok_0
  have st2 := ekrAvail_step st1 ekr10_sub s10_ok_1
  have st3 := ekrAvail_step st2 ekr10_sub s10_ok_2
  have st4 := ekrAvail_step st3 ekr10_sub s10_ok_3
  have st5 := ekrAvail_step st4 ekr10_sub s10_ok_4
  have st6 := ekrAvail_step st5 ekr10_sub s10_ok_5
  have st7 := ekrAvail_step st6 ekr10_sub s10_ok_6
  have st8 := ekrAvail_step st7 ekr10_sub s10_ok_7
  have st9 := ekrAvail_step st8 ekr10_sub s10_ok_8
  have st10 := ekrAvail_step st9 ekr10_sub s10_ok_9
  have st11 := ekrAvail_step st10 ekr10_sub s10_ok_10
  have st12 := ekrAvail_step st11 ekr10_sub s10_ok_11
  have st13 := ekrAvail_step st12 ekr10_sub s10_ok_12
  have st14 := ekrAvail_step st13 ekr10_sub s10_ok_13
  have st15 := ekrAvail_step st14 ekr10_sub s10_ok_14
  have st16 := ekrAvail_step st15 ekr10_sub s10_ok_15
  have st17 := ekrAvail_step st16 ekr10_sub s10_ok_16
  have st18 := ekrAvail_step st17 ekr10_sub s10_ok_17
  have st19 := ekrAvail_step st18 ekr10_sub s10_ok_18
  have st20 := ekrAvail_step st19 ekr10_sub s10_ok_19
  have st21 := ekrAvail_step st20 ekr10_sub s10_ok_20
  have st22 := ekrAvail_step st21 ekr10_sub s10_ok_21
  have st23 := ekrAvail_step st22 ekr10_sub s10_ok_22
  have st24 := ekrAvail_step st23 ekr10_sub s10_ok_23
  have st25 := ekrAvail_step st24 ekr10_sub s10_ok_24
  have st26 := ekrAvail_step st25 ekr10_sub s10_ok_25
  have st27 := ekrAvail_step st26 ekr10_sub s10_ok_26
  have st28 := ekrAvail_step st27 ekr10_sub s10_ok_27
  have st29 := ekrAvail_step st28 ekr10_sub s10_ok_28
  have st30 := ekrAvail_step st29 ekr10_sub s10_ok_29
  have st31 := ekrAvail_step st30 ekr10_sub s10_ok_30
  have st32 := ekrAvail_step st31 ekr10_sub s10_ok_31
  have st33 := ekrAvail_step st32 ekr10_sub s10_ok_32
  have st34 := ekrAvail_step st33 ekr10_sub s10_ok_33
  have st35 := ekrAvail_step st34 ekr10_sub s10_ok_34
  have st36 := ekrAvail_step st35 ekr10_sub s10_ok_35
  have st37 := ekrAvail_step st36 ekr10_sub s10_ok_36
  have st38 := ekrAvail_step st37 ekr10_sub s10_ok_37
  have st39 := ekrAvail_step st38 ekr10_sub s10_ok_38
  have st40 := ekrAvail_step st39 ekr10_sub s10_ok_39
  have st41 := ekrAvail_step st40 ekr10_sub s10_ok_40
  have st42 := ekrAvail_step st41 ekr10_sub s10_ok_41
  have st43 := ekrAvail_step st42 ekr10_sub s10_ok_42
  have st44 := ekrAvail_step st43 ekr10_sub s10_ok_43
  exact ekrAvail_finish (by decide) (by decide) masks10Lit_ok catalan_10_sub_3 ekr10_ears st44 avail10_end_ok

theorem kalai_le_ten_proved (n : ℕ) (hn : 4 ≤ n) (h10 : n ≤ 10)
    (ℱ : Finset (Finset (ℕ × ℕ)))
    (hℱ : ∀ T ∈ ℱ, IsTriangulation n T)
    (hint : ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) :
    ℱ.card ≤ catalan (n - 3) := by
  have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ekr4_proved.1 ℱ hℱ hint
  · exact ekr5_proved.1 ℱ hℱ hint
  · exact ekr6_proved.1 ℱ hℱ hint
  · exact ekr7_proved.1 ℱ hℱ hint
  · exact ekr8_proved.1 ℱ hℱ hint
  · exact ekr9_proved.1 ℱ hℱ hint
  · exact ekr10_proved.1 ℱ hℱ hint

theorem kalai_eq_catalan_iff_proved (n : ℕ) (hn : 4 ≤ n) (h10 : n ≤ 10)
    (ℱ : Finset (Finset (ℕ × ℕ)))
    (hℱ : ∀ T ∈ ℱ, IsTriangulation n T)
    (hint : ∀ T ∈ ℱ, ∀ S ∈ ℱ, (T ∩ S).Nonempty) :
    ℱ.card = catalan (n - 3) ↔ ∃ e, IsEarStar n e ℱ := by
  have hcases : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8 ∨ n = 9 ∨ n = 10 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ekr4_proved.2 ℱ hℱ hint
  · exact ekr5_proved.2 ℱ hℱ hint
  · exact ekr6_proved.2 ℱ hℱ hint
  · exact ekr7_proved.2 ℱ hℱ hint
  · exact ekr8_proved.2 ℱ hℱ hint
  · exact ekr9_proved.2 ℱ hℱ hint
  · exact ekr10_proved.2 ℱ hℱ hint

private theorem hm7_wit : checkHmWitness 7 hmBound7 hmWitnessIndices7 = true := by
  decide +kernel

private theorem hm7_sub : HmSubTable 42 mt7Root 11 hmSpecT7Root 3 := by
  have h0 := hmSubTable_zero 42 mt7Root 11 hmSpecT7Root
  have h1 := hmSubTable_step h0 hmSub7_ok_0
  have h2 := hmSubTable_step h1 hmSub7_ok_1
  have h3 := hmSubTable_step h2 hmSub7_ok_2
  exact h3

theorem hm_seven_proved :
    (∀ ℱ, IsNonTrivialIntersecting 7 ℱ → ℱ.card ≤ 11) ∧
      ∃ ℱ, IsNonTrivialIntersecting 7 ℱ ∧ ℱ.card = 11 := by
  have st0 := hmAvail_init 11 mt7_ok gen7_ok hmAvail7_init_ok
  have st1 := hmAvail_step st0 hm7_sub hmS7_ok_0
  have st2 := hmAvail_step st1 hm7_sub hmS7_ok_1
  exact hmAvail_finish (by decide) masks7Lit_ok st2 hmAvail7_end_ok hm7_wit

private theorem hm8_wit : checkHmWitness 8 hmBound8 hmWitnessIndices8 = true := by
  decide +kernel

private theorem hm8_sub : HmSubTable 132 mt8Root 32 hmSpecT8Root 88 := by
  have h0 := hmSubTable_zero 132 mt8Root 32 hmSpecT8Root
  have h1 := hmSubTable_step h0 hmSub8_ok_0
  have h2 := hmSubTable_step h1 hmSub8_ok_1
  have h3 := hmSubTable_step h2 hmSub8_ok_2
  have h4 := hmSubTable_step h3 hmSub8_ok_3
  have h5 := hmSubTable_step h4 hmSub8_ok_4
  have h6 := hmSubTable_step h5 hmSub8_ok_5
  have h7 := hmSubTable_step h6 hmSub8_ok_6
  have h8 := hmSubTable_step h7 hmSub8_ok_7
  have h9 := hmSubTable_step h8 hmSub8_ok_8
  have h10 := hmSubTable_step h9 hmSub8_ok_9
  have h11 := hmSubTable_step h10 hmSub8_ok_10
  have h12 := hmSubTable_step h11 hmSub8_ok_11
  have h13 := hmSubTable_step h12 hmSub8_ok_12
  have h14 := hmSubTable_step h13 hmSub8_ok_13
  have h15 := hmSubTable_step h14 hmSub8_ok_14
  have h16 := hmSubTable_step h15 hmSub8_ok_15
  have h17 := hmSubTable_step h16 hmSub8_ok_16
  have h18 := hmSubTable_step h17 hmSub8_ok_17
  have h19 := hmSubTable_step h18 hmSub8_ok_18
  have h20 := hmSubTable_step h19 hmSub8_ok_19
  have h21 := hmSubTable_step h20 hmSub8_ok_20
  have h22 := hmSubTable_step h21 hmSub8_ok_21
  have h23 := hmSubTable_step h22 hmSub8_ok_22
  have h24 := hmSubTable_step h23 hmSub8_ok_23
  have h25 := hmSubTable_step h24 hmSub8_ok_24
  have h26 := hmSubTable_step h25 hmSub8_ok_25
  have h27 := hmSubTable_step h26 hmSub8_ok_26
  have h28 := hmSubTable_step h27 hmSub8_ok_27
  have h29 := hmSubTable_step h28 hmSub8_ok_28
  have h30 := hmSubTable_step h29 hmSub8_ok_29
  have h31 := hmSubTable_step h30 hmSub8_ok_30
  have h32 := hmSubTable_step h31 hmSub8_ok_31
  have h33 := hmSubTable_step h32 hmSub8_ok_32
  have h34 := hmSubTable_step h33 hmSub8_ok_33
  have h35 := hmSubTable_step h34 hmSub8_ok_34
  have h36 := hmSubTable_step h35 hmSub8_ok_35
  have h37 := hmSubTable_step h36 hmSub8_ok_36
  have h38 := hmSubTable_step h37 hmSub8_ok_37
  have h39 := hmSubTable_step h38 hmSub8_ok_38
  have h40 := hmSubTable_step h39 hmSub8_ok_39
  have h41 := hmSubTable_step h40 hmSub8_ok_40
  have h42 := hmSubTable_step h41 hmSub8_ok_41
  have h43 := hmSubTable_step h42 hmSub8_ok_42
  have h44 := hmSubTable_step h43 hmSub8_ok_43
  have h45 := hmSubTable_step h44 hmSub8_ok_44
  have h46 := hmSubTable_step h45 hmSub8_ok_45
  have h47 := hmSubTable_step h46 hmSub8_ok_46
  have h48 := hmSubTable_step h47 hmSub8_ok_47
  have h49 := hmSubTable_step h48 hmSub8_ok_48
  have h50 := hmSubTable_step h49 hmSub8_ok_49
  have h51 := hmSubTable_step h50 hmSub8_ok_50
  have h52 := hmSubTable_step h51 hmSub8_ok_51
  have h53 := hmSubTable_step h52 hmSub8_ok_52
  have h54 := hmSubTable_step h53 hmSub8_ok_53
  have h55 := hmSubTable_step h54 hmSub8_ok_54
  have h56 := hmSubTable_step h55 hmSub8_ok_55
  have h57 := hmSubTable_step h56 hmSub8_ok_56
  have h58 := hmSubTable_step h57 hmSub8_ok_57
  have h59 := hmSubTable_step h58 hmSub8_ok_58
  have h60 := hmSubTable_step h59 hmSub8_ok_59
  have h61 := hmSubTable_step h60 hmSub8_ok_60
  have h62 := hmSubTable_step h61 hmSub8_ok_61
  have h63 := hmSubTable_step h62 hmSub8_ok_62
  have h64 := hmSubTable_step h63 hmSub8_ok_63
  have h65 := hmSubTable_step h64 hmSub8_ok_64
  have h66 := hmSubTable_step h65 hmSub8_ok_65
  have h67 := hmSubTable_step h66 hmSub8_ok_66
  have h68 := hmSubTable_step h67 hmSub8_ok_67
  have h69 := hmSubTable_step h68 hmSub8_ok_68
  have h70 := hmSubTable_step h69 hmSub8_ok_69
  have h71 := hmSubTable_step h70 hmSub8_ok_70
  have h72 := hmSubTable_step h71 hmSub8_ok_71
  have h73 := hmSubTable_step h72 hmSub8_ok_72
  have h74 := hmSubTable_step h73 hmSub8_ok_73
  have h75 := hmSubTable_step h74 hmSub8_ok_74
  have h76 := hmSubTable_step h75 hmSub8_ok_75
  have h77 := hmSubTable_step h76 hmSub8_ok_76
  have h78 := hmSubTable_step h77 hmSub8_ok_77
  have h79 := hmSubTable_step h78 hmSub8_ok_78
  have h80 := hmSubTable_step h79 hmSub8_ok_79
  have h81 := hmSubTable_step h80 hmSub8_ok_80
  have h82 := hmSubTable_step h81 hmSub8_ok_81
  have h83 := hmSubTable_step h82 hmSub8_ok_82
  have h84 := hmSubTable_step h83 hmSub8_ok_83
  have h85 := hmSubTable_step h84 hmSub8_ok_84
  have h86 := hmSubTable_step h85 hmSub8_ok_85
  have h87 := hmSubTable_step h86 hmSub8_ok_86
  have h88 := hmSubTable_step h87 hmSub8_ok_87
  exact h88

theorem hm_eight_proved :
    (∀ ℱ, IsNonTrivialIntersecting 8 ℱ → ℱ.card ≤ 32) ∧
      ∃ ℱ, IsNonTrivialIntersecting 8 ℱ ∧ ℱ.card = 32 := by
  have st0 := hmAvail_init 32 mt8_ok gen8_ok hmAvail8_init_ok
  have st1 := hmAvail_step st0 hm8_sub hmS8_ok_0
  have st2 := hmAvail_step st1 hm8_sub hmS8_ok_1
  have st3 := hmAvail_step st2 hm8_sub hmS8_ok_2
  have st4 := hmAvail_step st3 hm8_sub hmS8_ok_3
  have st5 := hmAvail_step st4 hm8_sub hmS8_ok_4
  have st6 := hmAvail_step st5 hm8_sub hmS8_ok_5
  exact hmAvail_finish (by decide) masks8Lit_ok st6 hmAvail8_end_ok hm8_wit

private def lpDualSets6Scaled : List (ℕ × List ℕ) :=
  lpDualSets6.map (fun p => (6 * p.1, p.2))

private def lpDualSets8Scaled : List (ℕ × List ℕ) :=
  lpDualSets8.map (fun p => (4 * p.1, p.2))

private theorem lp5_primal : checkPrimalClique (triMasks 5) lpPrimalW5 5 2 = true := by decide +kernel
private theorem lp5_dual : checkDualCover (triMasks 5) lpDualSets5 5 2 = true := by decide +kernel
private theorem lp6_primal : checkPrimalClique (triMasks 6) lpPrimalW6 36 6 = true := by decide +kernel
private theorem lp6_dual : checkDualCover (triMasks 6) lpDualSets6Scaled 36 6 = true := by decide +kernel
private theorem lp7_primal : checkPrimalClique (triMasks 7) lpPrimalW7 63 4 = true := by decide +kernel
private theorem lp7_dual : checkDualCover (triMasks 7) lpDualSets7 63 4 = true := by decide +kernel
private theorem lp8_primal : checkPrimalClique (triMasks 8) lpPrimalW8 532 12 = true := by decide +kernel
private theorem lp8_dual : checkDualCover (triMasks 8) lpDualSets8Scaled 532 12 = true := by decide +kernel

theorem fractional_clique_proved :
    HasFractionalCliqueNumber 5 (5 / 2) ∧
      HasFractionalCliqueNumber 6 6 ∧
      HasFractionalCliqueNumber 7 (63 / 4) ∧
      HasFractionalCliqueNumber 8 (133 / 3) := by
  have h5 := bridge_fractional_clique 5 5 2 (by decide) lp5_primal lp5_dual
  have h6 := bridge_fractional_clique 6 36 6 (by decide) lp6_primal lp6_dual
  have h7 := bridge_fractional_clique 7 63 4 (by decide) lp7_primal lp7_dual
  have h8 := bridge_fractional_clique 8 532 12 (by decide) lp8_primal lp8_dual
  have hq5 : ((5 : ℕ) : ℚ) / ((2 : ℕ) : ℚ) = 5 / 2 := by decide +kernel
  have hq6 : ((36 : ℕ) : ℚ) / ((6 : ℕ) : ℚ) = 6 := by decide +kernel
  have hq7 : ((63 : ℕ) : ℚ) / ((4 : ℕ) : ℚ) = 63 / 4 := by decide +kernel
  have hq8 : ((532 : ℕ) : ℚ) / ((12 : ℕ) : ℚ) = 133 / 3 := by decide +kernel
  rw [hq5] at h5
  rw [hq6] at h6
  rw [hq7] at h7
  rw [hq8] at h8
  exact ⟨h5, h6, h7, h8⟩

end KalaiMeagher

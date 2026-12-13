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

public import KalaiMeagher.CertDataSmall

/-!
# Mathlib-Free `60`-Bit Scalar Decagon (`n = 10`) Certificate Data and Subgoals `0 .. 79`
-/

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option Elab.async false

namespace KalaiMeagher

def masks10B0 : List Nat := [
    0x7f, 0x40000003f, 0x10000005f, 0x30000001f, 0x60000001f, 0x2000006f,
    0x42000002f, 0x6000004f, 0x14000004f, 0xe000000f, 0x4a000000f, 0x1c000000f,
    0x38000000f, 0x68000000f, 0x2000077, 0x402000037, 0x102000057, 0x302000017,
    0x602000017, 0x6000067, 0x24000067, 0x406000027, 0x424000027, 0xe000047,
    0x10a000047, 0x2c000047, 0x68000047, 0x148000047, 0x1e000007, 0x416000007,
    0x11a000007, 0x312000007, 0x612000007, 0x3c000007, 0x434000007, 0x78000007,
    0x158000007, 0xf0000007, 0x4b0000007, 0x1d0000007, 0x390000007, 0x690000007,
    0x10007b, 0x40010003b, 0x10010005b, 0x30010001b, 0x60010001b, 0x2010006b,
    0x42010002b, 0x6010004b
  ]
def masks10B1 : List Nat := [
    0x14010004b, 0xe010000b, 0x4a010000b, 0x1c010000b, 0x38010000b, 0x68010000b,
    0x300073, 0x2200073, 0x400300033, 0x402200033, 0x100300053, 0x102200053,
    0x300300013, 0x600300013, 0x302200013, 0x602200013, 0x700063, 0x20500063,
    0x2600063, 0x6400063, 0x24400063, 0x400700023, 0x420500023, 0x402600023,
    0x406400023, 0x424400023, 0xf00043, 0x100b00043, 0x20d00043, 0x60900043,
    0x140900043, 0x2e00043, 0x102a00043, 0x6c00043, 0x24c00043, 0xe800043,
    0x10a800043, 0x2c800043, 0x68800043, 0x148800043, 0x1f00003, 0x401700003,
    0x101b00003, 0x301300003, 0x601300003, 0x21d00003, 0x421500003, 0x61900003,
    0x141900003, 0xe1100003
  ]
def masks10B2 : List Nat := [
    0x4a1100003, 0x1c1100003, 0x381100003, 0x681100003, 0x3e00003, 0x403600003,
    0x103a00003, 0x303200003, 0x603200003, 0x7c00003, 0x25c00003, 0x407400003,
    0x425400003, 0xf800003, 0x10b800003, 0x2d800003, 0x69800003, 0x149800003,
    0x1f000003, 0x417000003, 0x11b000003, 0x313000003, 0x613000003, 0x3d000003,
    0x435000003, 0x79000003, 0x159000003, 0xf1000003, 0x4b1000003, 0x1d1000003,
    0x391000003, 0x691000003, 0x407d, 0x40000403d, 0x10000405d, 0x30000401d,
    0x60000401d, 0x2000406d, 0x42000402d, 0x6000404d, 0x14000404d, 0xe000400d,
    0x4a000400d, 0x1c000400d, 0x38000400d, 0x68000400d, 0x2004075, 0x402004035,
    0x102004055, 0x302004015
  ]
def masks10B3 : List Nat := [
    0x602004015, 0x6004065, 0x24004065, 0x406004025, 0x424004025, 0xe004045,
    0x10a004045, 0x2c004045, 0x68004045, 0x148004045, 0x1e004005, 0x416004005,
    0x11a004005, 0x312004005, 0x612004005, 0x3c004005, 0x434004005, 0x78004005,
    0x158004005, 0xf0004005, 0x4b0004005, 0x1d0004005, 0x390004005, 0x690004005,
    0xc079, 0x108079, 0x40000c039, 0x400108039, 0x10000c059, 0x100108059,
    0x30000c019, 0x60000c019, 0x300108019, 0x600108019, 0x2000c069, 0x20108069,
    0x42000c029, 0x420108029, 0x6000c049, 0x14000c049, 0x60108049, 0x140108049,
    0xe000c009, 0x4a000c009, 0x1c000c009, 0x38000c009, 0x68000c009, 0xe0108009,
    0x4a0108009, 0x1c0108009
  ]
def masks10B4 : List Nat := [
    0x380108009, 0x680108009, 0x1c071, 0x2014071, 0x118071, 0x310071,
    0x2210071, 0x40001c031, 0x402014031, 0x400118031, 0x400310031, 0x402210031,
    0x10001c051, 0x102014051, 0x100118051, 0x100310051, 0x102210051, 0x30001c011,
    0x60001c011, 0x302014011, 0x602014011, 0x300118011, 0x600118011, 0x300310011,
    0x600310011, 0x302210011, 0x602210011, 0x3c061, 0x2002c061, 0x2034061,
    0x6024061, 0x24024061, 0x138061, 0x20128061, 0x330061, 0x2230061,
    0x720061, 0x20520061, 0x2620061, 0x6420061, 0x24420061, 0x40003c021,
    0x42002c021, 0x402034021, 0x406024021, 0x424024021, 0x400138021, 0x420128021,
    0x400330021, 0x402230021
  ]
def masks10B5 : List Nat := [
    0x400720021, 0x420520021, 0x402620021, 0x406420021, 0x424420021, 0x7c041,
    0x10005c041, 0x2006c041, 0x6004c041, 0x14004c041, 0x2074041, 0x102054041,
    0x6064041, 0x24064041, 0xe044041, 0x10a044041, 0x2c044041, 0x68044041,
    0x148044041, 0x178041, 0x100158041, 0x20168041, 0x60148041, 0x140148041,
    0x370041, 0x2270041, 0x100350041, 0x102250041, 0x760041, 0x20560041,
    0x2660041, 0x6460041, 0x24460041, 0xf40041, 0x100b40041, 0x20d40041,
    0x60940041, 0x140940041, 0x2e40041, 0x102a40041, 0x6c40041, 0x24c40041,
    0xe840041, 0x10a840041, 0x2c840041, 0x68840041, 0x148840041, 0xfc001,
    0x4000bc001, 0x1000dc001
  ]
def masks10B6 : List Nat := [
    0x30009c001, 0x60009c001, 0x200ec001, 0x4200ac001, 0x600cc001, 0x1400cc001,
    0xe008c001, 0x4a008c001, 0x1c008c001, 0x38008c001, 0x68008c001, 0x20f4001,
    0x4020b4001, 0x1020d4001, 0x302094001, 0x602094001, 0x60e4001, 0x240e4001,
    0x4060a4001, 0x4240a4001, 0xe0c4001, 0x10a0c4001, 0x2c0c4001, 0x680c4001,
    0x1480c4001, 0x1e084001, 0x416084001, 0x11a084001, 0x312084001, 0x612084001,
    0x3c084001, 0x434084001, 0x78084001, 0x158084001, 0xf0084001, 0x4b0084001,
    0x1d0084001, 0x390084001, 0x690084001, 0x1f8001, 0x4001b8001, 0x1001d8001,
    0x300198001, 0x600198001, 0x201e8001, 0x4201a8001, 0x601c8001, 0x1401c8001,
    0xe0188001, 0x4a0188001
  ]
def masks10B7 : List Nat := [
    0x1c0188001, 0x380188001, 0x680188001, 0x3f0001, 0x22f0001, 0x4003b0001,
    0x4022b0001, 0x1003d0001, 0x1022d0001, 0x300390001, 0x600390001, 0x302290001,
    0x602290001, 0x7e0001, 0x205e0001, 0x26e0001, 0x64e0001, 0x244e0001,
    0x4007a0001, 0x4205a0001, 0x4026a0001, 0x4064a0001, 0x4244a0001, 0xfc0001,
    0x100bc0001, 0x20dc0001, 0x609c0001, 0x1409c0001, 0x2ec0001, 0x102ac0001,
    0x6cc0001, 0x24cc0001, 0xe8c0001, 0x10a8c0001, 0x2c8c0001, 0x688c0001,
    0x1488c0001, 0x1f80001, 0x401780001, 0x101b80001, 0x301380001, 0x601380001,
    0x21d80001, 0x421580001, 0x61980001, 0x141980001, 0xe1180001, 0x4a1180001,
    0x1c1180001, 0x381180001
  ]
def masks10B8 : List Nat := [
    0x681180001, 0x3e80001, 0x403680001, 0x103a80001, 0x303280001, 0x603280001,
    0x7c80001, 0x25c80001, 0x407480001, 0x425480001, 0xf880001, 0x10b880001,
    0x2d880001, 0x69880001, 0x149880001, 0x1f080001, 0x417080001, 0x11b080001,
    0x313080001, 0x613080001, 0x3d080001, 0x435080001, 0x79080001, 0x159080001,
    0xf1080001, 0x4b1080001, 0x1d1080001, 0x391080001, 0x691080001, 0xfe,
    0x4000000be, 0x1000000de, 0x30000009e, 0x60000009e, 0x200000ee, 0x4200000ae,
    0x600000ce, 0x1400000ce, 0xe000008e, 0x4a000008e, 0x1c000008e, 0x38000008e,
    0x68000008e, 0x20000f6, 0x4020000b6, 0x1020000d6, 0x302000096, 0x602000096,
    0x60000e6, 0x240000e6
  ]
def masks10B9 : List Nat := [
    0x4060000a6, 0x4240000a6, 0xe0000c6, 0x10a0000c6, 0x2c0000c6, 0x680000c6,
    0x1480000c6, 0x1e000086, 0x416000086, 0x11a000086, 0x312000086, 0x612000086,
    0x3c000086, 0x434000086, 0x78000086, 0x158000086, 0xf0000086, 0x4b0000086,
    0x1d0000086, 0x390000086, 0x690000086, 0x1000fa, 0x4001000ba, 0x1001000da,
    0x30010009a, 0x60010009a, 0x201000ea, 0x4201000aa, 0x601000ca, 0x1401000ca,
    0xe010008a, 0x4a010008a, 0x1c010008a, 0x38010008a, 0x68010008a, 0x3000f2,
    0x22000f2, 0x4003000b2, 0x4022000b2, 0x1003000d2, 0x1022000d2, 0x300300092,
    0x600300092, 0x302200092, 0x602200092, 0x7000e2, 0x205000e2, 0x26000e2,
    0x64000e2, 0x244000e2
  ]
def masks10B10 : List Nat := [
    0x4007000a2, 0x4205000a2, 0x4026000a2, 0x4064000a2, 0x4244000a2, 0xf000c2,
    0x100b000c2, 0x20d000c2, 0x609000c2, 0x1409000c2, 0x2e000c2, 0x102a000c2,
    0x6c000c2, 0x24c000c2, 0xe8000c2, 0x10a8000c2, 0x2c8000c2, 0x688000c2,
    0x1488000c2, 0x1f00082, 0x401700082, 0x101b00082, 0x301300082, 0x601300082,
    0x21d00082, 0x421500082, 0x61900082, 0x141900082, 0xe1100082, 0x4a1100082,
    0x1c1100082, 0x381100082, 0x681100082, 0x3e00082, 0x403600082, 0x103a00082,
    0x303200082, 0x603200082, 0x7c00082, 0x25c00082, 0x407400082, 0x425400082,
    0xf800082, 0x10b800082, 0x2d800082, 0x69800082, 0x149800082, 0x1f000082,
    0x417000082, 0x11b000082
  ]
def masks10B11 : List Nat := [
    0x313000082, 0x613000082, 0x3d000082, 0x435000082, 0x79000082, 0x159000082,
    0xf1000082, 0x4b1000082, 0x1d1000082, 0x391000082, 0x691000082, 0x1fc,
    0x417c, 0x4000001bc, 0x40000413c, 0x1000001dc, 0x10000415c, 0x30000019c,
    0x60000019c, 0x30000411c, 0x60000411c, 0x200001ec, 0x2000416c, 0x4200001ac,
    0x42000412c, 0x600001cc, 0x1400001cc, 0x6000414c, 0x14000414c, 0xe000018c,
    0x4a000018c, 0x1c000018c, 0x38000018c, 0x68000018c, 0xe000410c, 0x4a000410c,
    0x1c000410c, 0x38000410c, 0x68000410c, 0x20001f4, 0x2004174, 0x4020001b4,
    0x402004134, 0x1020001d4, 0x102004154, 0x302000194, 0x602000194, 0x302004114,
    0x602004114, 0x60001e4
  ]
def masks10B12 : List Nat := [
    0x240001e4, 0x6004164, 0x24004164, 0x4060001a4, 0x4240001a4, 0x406004124,
    0x424004124, 0xe0001c4, 0x10a0001c4, 0x2c0001c4, 0x680001c4, 0x1480001c4,
    0xe004144, 0x10a004144, 0x2c004144, 0x68004144, 0x148004144, 0x1e000184,
    0x416000184, 0x11a000184, 0x312000184, 0x612000184, 0x3c000184, 0x434000184,
    0x78000184, 0x158000184, 0xf0000184, 0x4b0000184, 0x1d0000184, 0x390000184,
    0x690000184, 0x1e004104, 0x416004104, 0x11a004104, 0x312004104, 0x612004104,
    0x3c004104, 0x434004104, 0x78004104, 0x158004104, 0xf0004104, 0x4b0004104,
    0x1d0004104, 0x390004104, 0x690004104, 0x3f8, 0x1002f8, 0x4378,
    0xc278, 0x108278
  ]
def masks10B13 : List Nat := [
    0x4000003b8, 0x4001002b8, 0x400004338, 0x40000c238, 0x400108238, 0x1000003d8,
    0x1001002d8, 0x100004358, 0x10000c258, 0x100108258, 0x300000398, 0x600000398,
    0x300100298, 0x600100298, 0x300004318, 0x600004318, 0x30000c218, 0x60000c218,
    0x300108218, 0x600108218, 0x200003e8, 0x201002e8, 0x20004368, 0x2000c268,
    0x20108268, 0x4200003a8, 0x4201002a8, 0x420004328, 0x42000c228, 0x420108228,
    0x600003c8, 0x1400003c8, 0x601002c8, 0x1401002c8, 0x60004348, 0x140004348,
    0x6000c248, 0x14000c248, 0x60108248, 0x140108248, 0xe0000388, 0x4a0000388,
    0x1c0000388, 0x380000388, 0x680000388, 0xe0100288, 0x4a0100288, 0x1c0100288,
    0x380100288, 0x680100288
  ]
def masks10B14 : List Nat := [
    0xe0004308, 0x4a0004308, 0x1c0004308, 0x380004308, 0x680004308, 0xe000c208,
    0x4a000c208, 0x1c000c208, 0x38000c208, 0x68000c208, 0xe0108208, 0x4a0108208,
    0x1c0108208, 0x380108208, 0x680108208, 0x7f0, 0x20005f0, 0x1006f0,
    0x3004f0, 0x22004f0, 0x4770, 0x2004570, 0xc670, 0x108670,
    0x1c470, 0x2014470, 0x118470, 0x310470, 0x2210470, 0x4000007b0,
    0x4020005b0, 0x4001006b0, 0x4003004b0, 0x4022004b0, 0x400004730, 0x402004530,
    0x40000c630, 0x400108630, 0x40001c430, 0x402014430, 0x400118430, 0x400310430,
    0x402210430, 0x1000007d0, 0x1020005d0, 0x1001006d0, 0x1003004d0, 0x1022004d0,
    0x100004750, 0x102004550
  ]
def masks10B15 : List Nat := [
    0x10000c650, 0x100108650, 0x10001c450, 0x102014450, 0x100118450, 0x100310450,
    0x102210450, 0x300000790, 0x600000790, 0x302000590, 0x602000590, 0x300100690,
    0x600100690, 0x300300490, 0x600300490, 0x302200490, 0x602200490, 0x300004710,
    0x600004710, 0x302004510, 0x602004510, 0x30000c610, 0x60000c610, 0x300108610,
    0x600108610, 0x30001c410, 0x60001c410, 0x302014410, 0x602014410, 0x300118410,
    0x600118410, 0x300310410, 0x600310410, 0x302210410, 0x602210410, 0xfe0,
    0x20000be0, 0x2000de0, 0x60009e0, 0x240009e0, 0x100ee0, 0x20100ae0,
    0x300ce0, 0x2200ce0, 0x7008e0, 0x205008e0, 0x26008e0, 0x64008e0,
    0x244008e0, 0x4f60
  ]
def masks10B16 : List Nat := [
    0x20004b60, 0x2004d60, 0x6004960, 0x24004960, 0xce60, 0x108e60,
    0x2000ca60, 0x20108a60, 0x1cc60, 0x2014c60, 0x118c60, 0x310c60,
    0x2210c60, 0x3c860, 0x2002c860, 0x2034860, 0x6024860, 0x24024860,
    0x138860, 0x20128860, 0x330860, 0x2230860, 0x720860, 0x20520860,
    0x2620860, 0x6420860, 0x24420860, 0x400000fa0, 0x420000ba0, 0x402000da0,
    0x4060009a0, 0x4240009a0, 0x400100ea0, 0x420100aa0, 0x400300ca0, 0x402200ca0,
    0x4007008a0, 0x4205008a0, 0x4026008a0, 0x4064008a0, 0x4244008a0, 0x400004f20,
    0x420004b20, 0x402004d20, 0x406004920, 0x424004920, 0x40000ce20, 0x400108e20,
    0x42000ca20, 0x420108a20
  ]
def masks10B17 : List Nat := [
    0x40001cc20, 0x402014c20, 0x400118c20, 0x400310c20, 0x402210c20, 0x40003c820,
    0x42002c820, 0x402034820, 0x406024820, 0x424024820, 0x400138820, 0x420128820,
    0x400330820, 0x402230820, 0x400720820, 0x420520820, 0x402620820, 0x406420820,
    0x424420820, 0x1fc0, 0x1000017c0, 0x20001bc0, 0x600013c0, 0x1400013c0,
    0x2001dc0, 0x1020015c0, 0x60019c0, 0x240019c0, 0xe0011c0, 0x10a0011c0,
    0x2c0011c0, 0x680011c0, 0x1480011c0, 0x101ec0, 0x1001016c0, 0x20101ac0,
    0x601012c0, 0x1401012c0, 0x301cc0, 0x2201cc0, 0x1003014c0, 0x1022014c0,
    0x7018c0, 0x205018c0, 0x26018c0, 0x64018c0, 0x244018c0, 0xf010c0,
    0x100b010c0, 0x20d010c0
  ]
def masks10B18 : List Nat := [
    0x609010c0, 0x1409010c0, 0x2e010c0, 0x102a010c0, 0x6c010c0, 0x24c010c0,
    0xe8010c0, 0x10a8010c0, 0x2c8010c0, 0x688010c0, 0x1488010c0, 0x5f40,
    0x100005740, 0x20005b40, 0x60005340, 0x140005340, 0x2005d40, 0x102005540,
    0x6005940, 0x24005940, 0xe005140, 0x10a005140, 0x2c005140, 0x68005140,
    0x148005140, 0xde40, 0x109e40, 0x10000d640, 0x100109640, 0x2000da40,
    0x20109a40, 0x6000d240, 0x14000d240, 0x60109240, 0x140109240, 0x1dc40,
    0x2015c40, 0x119c40, 0x311c40, 0x2211c40, 0x10001d440, 0x102015440,
    0x100119440, 0x100311440, 0x102211440, 0x3d840, 0x2002d840, 0x2035840,
    0x6025840, 0x24025840
  ]
def masks10B19 : List Nat := [
    0x139840, 0x20129840, 0x331840, 0x2231840, 0x721840, 0x20521840,
    0x2621840, 0x6421840, 0x24421840, 0x7d040, 0x10005d040, 0x2006d040,
    0x6004d040, 0x14004d040, 0x2075040, 0x102055040, 0x6065040, 0x24065040,
    0xe045040, 0x10a045040, 0x2c045040, 0x68045040, 0x148045040, 0x179040,
    0x100159040, 0x20169040, 0x60149040, 0x140149040, 0x371040, 0x2271040,
    0x100351040, 0x102251040, 0x761040, 0x20561040, 0x2661040, 0x6461040,
    0x24461040, 0xf41040, 0x100b41040, 0x20d41040, 0x60941040, 0x140941040,
    0x2e41040, 0x102a41040, 0x6c41040, 0x24c41040, 0xe841040, 0x10a841040,
    0x2c841040, 0x68841040
  ]
def masks10B20 : List Nat := [
    0x148841040, 0x3f80, 0x400002f80, 0x100003780, 0x300002780, 0x600002780,
    0x20003b80, 0x420002b80, 0x60003380, 0x140003380, 0xe0002380, 0x4a0002380,
    0x1c0002380, 0x380002380, 0x680002380, 0x2003d80, 0x402002d80, 0x102003580,
    0x302002580, 0x602002580, 0x6003980, 0x24003980, 0x406002980, 0x424002980,
    0xe003180, 0x10a003180, 0x2c003180, 0x68003180, 0x148003180, 0x1e002180,
    0x416002180, 0x11a002180, 0x312002180, 0x612002180, 0x3c002180, 0x434002180,
    0x78002180, 0x158002180, 0xf0002180, 0x4b0002180, 0x1d0002180, 0x390002180,
    0x690002180, 0x103e80, 0x400102e80, 0x100103680, 0x300102680, 0x600102680,
    0x20103a80, 0x420102a80
  ]
def masks10B21 : List Nat := [
    0x60103280, 0x140103280, 0xe0102280, 0x4a0102280, 0x1c0102280, 0x380102280,
    0x680102280, 0x303c80, 0x2203c80, 0x400302c80, 0x402202c80, 0x100303480,
    0x102203480, 0x300302480, 0x600302480, 0x302202480, 0x602202480, 0x703880,
    0x20503880, 0x2603880, 0x6403880, 0x24403880, 0x400702880, 0x420502880,
    0x402602880, 0x406402880, 0x424402880, 0xf03080, 0x100b03080, 0x20d03080,
    0x60903080, 0x140903080, 0x2e03080, 0x102a03080, 0x6c03080, 0x24c03080,
    0xe803080, 0x10a803080, 0x2c803080, 0x68803080, 0x148803080, 0x1f02080,
    0x401702080, 0x101b02080, 0x301302080, 0x601302080, 0x21d02080, 0x421502080,
    0x61902080, 0x141902080
  ]
def masks10B22 : List Nat := [
    0xe1102080, 0x4a1102080, 0x1c1102080, 0x381102080, 0x681102080, 0x3e02080,
    0x403602080, 0x103a02080, 0x303202080, 0x603202080, 0x7c02080, 0x25c02080,
    0x407402080, 0x425402080, 0xf802080, 0x10b802080, 0x2d802080, 0x69802080,
    0x149802080, 0x1f002080, 0x417002080, 0x11b002080, 0x313002080, 0x613002080,
    0x3d002080, 0x435002080, 0x79002080, 0x159002080, 0xf1002080, 0x4b1002080,
    0x1d1002080, 0x391002080, 0x691002080, 0x7f00, 0x400006f00, 0x100007700,
    0x300006700, 0x600006700, 0x20007b00, 0x420006b00, 0x60007300, 0x140007300,
    0xe0006300, 0x4a0006300, 0x1c0006300, 0x380006300, 0x680006300, 0x2007d00,
    0x402006d00, 0x102007500
  ]
def masks10B23 : List Nat := [
    0x302006500, 0x602006500, 0x6007900, 0x24007900, 0x406006900, 0x424006900,
    0xe007100, 0x10a007100, 0x2c007100, 0x68007100, 0x148007100, 0x1e006100,
    0x416006100, 0x11a006100, 0x312006100, 0x612006100, 0x3c006100, 0x434006100,
    0x78006100, 0x158006100, 0xf0006100, 0x4b0006100, 0x1d0006100, 0x390006100,
    0x690006100, 0xfe00, 0x10be00, 0x40000ee00, 0x40010ae00, 0x10000f600,
    0x10010b600, 0x30000e600, 0x60000e600, 0x30010a600, 0x60010a600, 0x2000fa00,
    0x2010ba00, 0x42000ea00, 0x42010aa00, 0x6000f200, 0x14000f200, 0x6010b200,
    0x14010b200, 0xe000e200, 0x4a000e200, 0x1c000e200, 0x38000e200, 0x68000e200,
    0xe010a200, 0x4a010a200
  ]
def masks10B24 : List Nat := [
    0x1c010a200, 0x38010a200, 0x68010a200, 0x1fc00, 0x2017c00, 0x11bc00,
    0x313c00, 0x2213c00, 0x40001ec00, 0x402016c00, 0x40011ac00, 0x400312c00,
    0x402212c00, 0x10001f400, 0x102017400, 0x10011b400, 0x100313400, 0x102213400,
    0x30001e400, 0x60001e400, 0x302016400, 0x602016400, 0x30011a400, 0x60011a400,
    0x300312400, 0x600312400, 0x302212400, 0x602212400, 0x3f800, 0x2002f800,
    0x2037800, 0x6027800, 0x24027800, 0x13b800, 0x2012b800, 0x333800,
    0x2233800, 0x723800, 0x20523800, 0x2623800, 0x6423800, 0x24423800,
    0x40003e800, 0x42002e800, 0x402036800, 0x406026800, 0x424026800, 0x40013a800,
    0x42012a800, 0x400332800
  ]
def masks10B25 : List Nat := [
    0x402232800, 0x400722800, 0x420522800, 0x402622800, 0x406422800, 0x424422800,
    0x7f000, 0x10005f000, 0x2006f000, 0x6004f000, 0x14004f000, 0x2077000,
    0x102057000, 0x6067000, 0x24067000, 0xe047000, 0x10a047000, 0x2c047000,
    0x68047000, 0x148047000, 0x17b000, 0x10015b000, 0x2016b000, 0x6014b000,
    0x14014b000, 0x373000, 0x2273000, 0x100353000, 0x102253000, 0x763000,
    0x20563000, 0x2663000, 0x6463000, 0x24463000, 0xf43000, 0x100b43000,
    0x20d43000, 0x60943000, 0x140943000, 0x2e43000, 0x102a43000, 0x6c43000,
    0x24c43000, 0xe843000, 0x10a843000, 0x2c843000, 0x68843000, 0x148843000,
    0xfe000, 0x4000be000
  ]
def masks10B26 : List Nat := [
    0x1000de000, 0x30009e000, 0x60009e000, 0x200ee000, 0x4200ae000, 0x600ce000,
    0x1400ce000, 0xe008e000, 0x4a008e000, 0x1c008e000, 0x38008e000, 0x68008e000,
    0x20f6000, 0x4020b6000, 0x1020d6000, 0x302096000, 0x602096000, 0x60e6000,
    0x240e6000, 0x4060a6000, 0x4240a6000, 0xe0c6000, 0x10a0c6000, 0x2c0c6000,
    0x680c6000, 0x1480c6000, 0x1e086000, 0x416086000, 0x11a086000, 0x312086000,
    0x612086000, 0x3c086000, 0x434086000, 0x78086000, 0x158086000, 0xf0086000,
    0x4b0086000, 0x1d0086000, 0x390086000, 0x690086000, 0x1fa000, 0x4001ba000,
    0x1001da000, 0x30019a000, 0x60019a000, 0x201ea000, 0x4201aa000, 0x601ca000,
    0x1401ca000, 0xe018a000
  ]
def masks10B27 : List Nat := [
    0x4a018a000, 0x1c018a000, 0x38018a000, 0x68018a000, 0x3f2000, 0x22f2000,
    0x4003b2000, 0x4022b2000, 0x1003d2000, 0x1022d2000, 0x300392000, 0x600392000,
    0x302292000, 0x602292000, 0x7e2000, 0x205e2000, 0x26e2000, 0x64e2000,
    0x244e2000, 0x4007a2000, 0x4205a2000, 0x4026a2000, 0x4064a2000, 0x4244a2000,
    0xfc2000, 0x100bc2000, 0x20dc2000, 0x609c2000, 0x1409c2000, 0x2ec2000,
    0x102ac2000, 0x6cc2000, 0x24cc2000, 0xe8c2000, 0x10a8c2000, 0x2c8c2000,
    0x688c2000, 0x1488c2000, 0x1f82000, 0x401782000, 0x101b82000, 0x301382000,
    0x601382000, 0x21d82000, 0x421582000, 0x61982000, 0x141982000, 0xe1182000,
    0x4a1182000, 0x1c1182000
  ]
def masks10B28 : List Nat := [
    0x381182000, 0x681182000, 0x3e82000, 0x403682000, 0x103a82000, 0x303282000,
    0x603282000, 0x7c82000, 0x25c82000, 0x407482000, 0x425482000, 0xf882000,
    0x10b882000, 0x2d882000, 0x69882000, 0x149882000, 0x1f082000, 0x417082000,
    0x11b082000, 0x313082000, 0x613082000, 0x3d082000, 0x435082000, 0x79082000,
    0x159082000, 0xf1082000, 0x4b1082000, 0x1d1082000, 0x391082000, 0x691082000
  ]
def masks10Lit : List Nat := concatLists [masks10B0, masks10B1, masks10B2, masks10B3, masks10B4, masks10B5, masks10B6, masks10B7, masks10B8, masks10B9, masks10B10, masks10B11, masks10B12, masks10B13, masks10B14, masks10B15, masks10B16, masks10B17, masks10B18, masks10B19, masks10B20, masks10B21, masks10B22, masks10B23, masks10B24, masks10B25, masks10B26, masks10B27, masks10B28]
def mt10_0 : FastTree (Nat) := (FastTree.node 11 0x1c000000f (FastTree.node 5 0x2000006f (FastTree.node 2 0x10000005f (FastTree.node 1 0x40000003f (FastTree.node 0 0x7f FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 4 0x60000001f (FastTree.node 3 0x30000001f FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 8 0x14000004f (FastTree.node 7 0x6000004f (FastTree.node 6 0x42000002f FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 10 0x4a000000f (FastTree.node 9 0xe000000f FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 17 0x302000017 (FastTree.node 14 0x2000077 (FastTree.node 13 0x68000000f (FastTree.node 12 0x38000000f FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 16 0x102000057 (FastTree.node 15 0x402000037 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 20 0x24000067 (FastTree.node 19 0x6000067 (FastTree.node 18 0x602000017 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 21 0x406000027 FastTree.empty FastTree.empty))))
def mt10_1 : FastTree (Nat) := (FastTree.node 33 0x3c000007 (FastTree.node 28 0x1e000007 (FastTree.node 25 0x2c000047 (FastTree.node 24 0x10a000047 (FastTree.node 23 0xe000047 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 27 0x148000047 (FastTree.node 26 0x68000047 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 31 0x312000007 (FastTree.node 30 0x11a000007 (FastTree.node 29 0x416000007 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 32 0x612000007 FastTree.empty FastTree.empty))) (FastTree.node 39 0x1d0000007 (FastTree.node 36 0x158000007 (FastTree.node 35 0x78000007 (FastTree.node 34 0x434000007 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 38 0x4b0000007 (FastTree.node 37 0xf0000007 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 42 0x10007b (FastTree.node 41 0x690000007 (FastTree.node 40 0x390000007 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 43 0x40010003b FastTree.empty FastTree.empty))))
def mt10_2 : FastTree (Nat) := (FastTree.node 56 0x300073 (FastTree.node 50 0x14010004b (FastTree.node 47 0x2010006b (FastTree.node 46 0x60010001b (FastTree.node 45 0x30010001b FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 49 0x6010004b (FastTree.node 48 0x42010002b FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 53 0x1c010000b (FastTree.node 52 0x4a010000b (FastTree.node 51 0xe010000b FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 55 0x68010000b (FastTree.node 54 0x38010000b FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 62 0x300300013 (FastTree.node 59 0x402200033 (FastTree.node 58 0x400300033 (FastTree.node 57 0x2200073 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 61 0x102200053 (FastTree.node 60 0x100300053 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 65 0x602200013 (FastTree.node 64 0x302200013 (FastTree.node 63 0x600300013 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 66 0x700063 FastTree.empty FastTree.empty))))
def mt10_3 : FastTree (Nat) := (FastTree.node 78 0x20d00043 (FastTree.node 73 0x402600023 (FastTree.node 70 0x24400063 (FastTree.node 69 0x6400063 (FastTree.node 68 0x2600063 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 72 0x420500023 (FastTree.node 71 0x400700023 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 76 0xf00043 (FastTree.node 75 0x424400023 (FastTree.node 74 0x406400023 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 77 0x100b00043 FastTree.empty FastTree.empty))) (FastTree.node 84 0x24c00043 (FastTree.node 81 0x2e00043 (FastTree.node 80 0x140900043 (FastTree.node 79 0x60900043 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 83 0x6c00043 (FastTree.node 82 0x102a00043 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 87 0x2c800043 (FastTree.node 86 0x10a800043 (FastTree.node 85 0xe800043 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 88 0x68800043 FastTree.empty FastTree.empty))))
def mt10_4 : FastTree (Nat) := (FastTree.node 101 0x1c1100003 (FastTree.node 95 0x21d00003 (FastTree.node 92 0x101b00003 (FastTree.node 91 0x401700003 (FastTree.node 90 0x1f00003 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 94 0x601300003 (FastTree.node 93 0x301300003 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 98 0x141900003 (FastTree.node 97 0x61900003 (FastTree.node 96 0x421500003 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 100 0x4a1100003 (FastTree.node 99 0xe1100003 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 107 0x303200003 (FastTree.node 104 0x3e00003 (FastTree.node 103 0x681100003 (FastTree.node 102 0x381100003 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 106 0x103a00003 (FastTree.node 105 0x403600003 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 110 0x25c00003 (FastTree.node 109 0x7c00003 (FastTree.node 108 0x603200003 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 111 0x407400003 FastTree.empty FastTree.empty))))
def mt10_5 : FastTree (Nat) := (FastTree.node 123 0x3d000003 (FastTree.node 118 0x1f000003 (FastTree.node 115 0x2d800003 (FastTree.node 114 0x10b800003 (FastTree.node 113 0xf800003 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 117 0x149800003 (FastTree.node 116 0x69800003 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 121 0x313000003 (FastTree.node 120 0x11b000003 (FastTree.node 119 0x417000003 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 122 0x613000003 FastTree.empty FastTree.empty))) (FastTree.node 129 0x1d1000003 (FastTree.node 126 0x159000003 (FastTree.node 125 0x79000003 (FastTree.node 124 0x435000003 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 128 0x4b1000003 (FastTree.node 127 0xf1000003 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 132 0x407d (FastTree.node 131 0x691000003 (FastTree.node 130 0x391000003 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 133 0x40000403d FastTree.empty FastTree.empty))))
def mt10_6 : FastTree (Nat) := (FastTree.node 145 0x68000400d (FastTree.node 140 0x14000404d (FastTree.node 137 0x2000406d (FastTree.node 136 0x60000401d (FastTree.node 135 0x30000401d FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 139 0x6000404d (FastTree.node 138 0x42000402d FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 143 0x1c000400d (FastTree.node 142 0x4a000400d (FastTree.node 141 0xe000400d FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 144 0x38000400d FastTree.empty FastTree.empty))) (FastTree.node 151 0x6004065 (FastTree.node 148 0x102004055 (FastTree.node 147 0x402004035 (FastTree.node 146 0x2004075 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 150 0x602004015 (FastTree.node 149 0x302004015 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 154 0x424004025 (FastTree.node 153 0x406004025 (FastTree.node 152 0x24004065 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 155 0xe004045 FastTree.empty FastTree.empty))))
def mt10_7 : FastTree (Nat) := (FastTree.node 167 0x78004005 (FastTree.node 162 0x11a004005 (FastTree.node 159 0x148004045 (FastTree.node 158 0x68004045 (FastTree.node 157 0x2c004045 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 161 0x416004005 (FastTree.node 160 0x1e004005 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 165 0x3c004005 (FastTree.node 164 0x612004005 (FastTree.node 163 0x312004005 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 166 0x434004005 FastTree.empty FastTree.empty))) (FastTree.node 173 0x690004005 (FastTree.node 170 0x4b0004005 (FastTree.node 169 0xf0004005 (FastTree.node 168 0x158004005 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 172 0x390004005 (FastTree.node 171 0x1d0004005 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 176 0x40000c039 (FastTree.node 175 0x108079 (FastTree.node 174 0xc079 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 177 0x400108039 FastTree.empty FastTree.empty))))
def mt10_8 : FastTree (Nat) := (FastTree.node 190 0x60108049 (FastTree.node 184 0x2000c069 (FastTree.node 181 0x60000c019 (FastTree.node 180 0x30000c019 (FastTree.node 179 0x100108059 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 183 0x600108019 (FastTree.node 182 0x300108019 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 187 0x420108029 (FastTree.node 186 0x42000c029 (FastTree.node 185 0x20108069 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 189 0x14000c049 (FastTree.node 188 0x6000c049 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 196 0x68000c009 (FastTree.node 193 0x4a000c009 (FastTree.node 192 0xe000c009 (FastTree.node 191 0x140108049 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 195 0x38000c009 (FastTree.node 194 0x1c000c009 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 199 0x1c0108009 (FastTree.node 198 0x4a0108009 (FastTree.node 197 0xe0108009 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 200 0x380108009 FastTree.empty FastTree.empty))))
def mt10_9 : FastTree (Nat) := (FastTree.node 212 0x10001c051 (FastTree.node 207 0x40001c031 (FastTree.node 204 0x118071 (FastTree.node 203 0x2014071 (FastTree.node 202 0x1c071 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 206 0x2210071 (FastTree.node 205 0x310071 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 210 0x400310031 (FastTree.node 209 0x400118031 (FastTree.node 208 0x402014031 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 211 0x402210031 FastTree.empty FastTree.empty))) (FastTree.node 218 0x60001c011 (FastTree.node 215 0x100310051 (FastTree.node 214 0x100118051 (FastTree.node 213 0x102014051 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 217 0x30001c011 (FastTree.node 216 0x102210051 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 221 0x300118011 (FastTree.node 220 0x602014011 (FastTree.node 219 0x302014011 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 222 0x600118011 FastTree.empty FastTree.empty))))
def mt10_10 : FastTree (Nat) := (FastTree.node 235 0x2230061 (FastTree.node 229 0x2034061 (FastTree.node 226 0x602210011 (FastTree.node 225 0x302210011 (FastTree.node 224 0x600310011 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 228 0x2002c061 (FastTree.node 227 0x3c061 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 232 0x138061 (FastTree.node 231 0x24024061 (FastTree.node 230 0x6024061 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 234 0x330061 (FastTree.node 233 0x20128061 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 241 0x40003c021 (FastTree.node 238 0x2620061 (FastTree.node 237 0x20520061 (FastTree.node 236 0x720061 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 240 0x24420061 (FastTree.node 239 0x6420061 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 244 0x406024021 (FastTree.node 243 0x402034021 (FastTree.node 242 0x42002c021 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 245 0x424024021 FastTree.empty FastTree.empty))))
def mt10_11 : FastTree (Nat) := (FastTree.node 257 0x2006c041 (FastTree.node 252 0x402620021 (FastTree.node 249 0x402230021 (FastTree.node 248 0x400330021 (FastTree.node 247 0x420128021 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 251 0x420520021 (FastTree.node 250 0x400720021 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 255 0x7c041 (FastTree.node 254 0x424420021 (FastTree.node 253 0x406420021 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 256 0x10005c041 FastTree.empty FastTree.empty))) (FastTree.node 263 0x24064041 (FastTree.node 260 0x2074041 (FastTree.node 259 0x14004c041 (FastTree.node 258 0x6004c041 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 262 0x6064041 (FastTree.node 261 0x102054041 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 266 0x2c044041 (FastTree.node 265 0x10a044041 (FastTree.node 264 0xe044041 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 267 0x68044041 FastTree.empty FastTree.empty))))
def mt10_12 : FastTree (Nat) := (FastTree.node 280 0x2660041 (FastTree.node 274 0x370041 (FastTree.node 271 0x20168041 (FastTree.node 270 0x100158041 (FastTree.node 269 0x178041 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 273 0x140148041 (FastTree.node 272 0x60148041 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 277 0x102250041 (FastTree.node 276 0x100350041 (FastTree.node 275 0x2270041 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 279 0x20560041 (FastTree.node 278 0x760041 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 286 0x60940041 (FastTree.node 283 0xf40041 (FastTree.node 282 0x24460041 (FastTree.node 281 0x6460041 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 285 0x20d40041 (FastTree.node 284 0x100b40041 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 289 0x102a40041 (FastTree.node 288 0x2e40041 (FastTree.node 287 0x140940041 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 290 0x6c40041 FastTree.empty FastTree.empty))))
def mt10_13 : FastTree (Nat) := (FastTree.node 302 0x200ec001 (FastTree.node 297 0xfc001 (FastTree.node 294 0x2c840041 (FastTree.node 293 0x10a840041 (FastTree.node 292 0xe840041 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 296 0x148840041 (FastTree.node 295 0x68840041 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 300 0x30009c001 (FastTree.node 299 0x1000dc001 (FastTree.node 298 0x4000bc001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 301 0x60009c001 FastTree.empty FastTree.empty))) (FastTree.node 308 0x1c008c001 (FastTree.node 305 0x1400cc001 (FastTree.node 304 0x600cc001 (FastTree.node 303 0x4200ac001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 307 0x4a008c001 (FastTree.node 306 0xe008c001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 311 0x20f4001 (FastTree.node 310 0x68008c001 (FastTree.node 309 0x38008c001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 312 0x4020b4001 FastTree.empty FastTree.empty))))
def mt10_14 : FastTree (Nat) := (FastTree.node 324 0x1480c4001 (FastTree.node 319 0x4240a4001 (FastTree.node 316 0x60e4001 (FastTree.node 315 0x602094001 (FastTree.node 314 0x302094001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 318 0x4060a4001 (FastTree.node 317 0x240e4001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 322 0x2c0c4001 (FastTree.node 321 0x10a0c4001 (FastTree.node 320 0xe0c4001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 323 0x680c4001 FastTree.empty FastTree.empty))) (FastTree.node 330 0x3c084001 (FastTree.node 327 0x11a084001 (FastTree.node 326 0x416084001 (FastTree.node 325 0x1e084001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 329 0x612084001 (FastTree.node 328 0x312084001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 333 0x158084001 (FastTree.node 332 0x78084001 (FastTree.node 331 0x434084001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 334 0xf0084001 FastTree.empty FastTree.empty))))
def mt10_15 : FastTree (Nat) := (FastTree.node 346 0x601c8001 (FastTree.node 341 0x1001d8001 (FastTree.node 338 0x690084001 (FastTree.node 337 0x390084001 (FastTree.node 336 0x1d0084001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 340 0x4001b8001 (FastTree.node 339 0x1f8001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 344 0x201e8001 (FastTree.node 343 0x600198001 (FastTree.node 342 0x300198001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 345 0x4201a8001 FastTree.empty FastTree.empty))) (FastTree.node 352 0x680188001 (FastTree.node 349 0x4a0188001 (FastTree.node 348 0xe0188001 (FastTree.node 347 0x1401c8001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 351 0x380188001 (FastTree.node 350 0x1c0188001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 355 0x4003b0001 (FastTree.node 354 0x22f0001 (FastTree.node 353 0x3f0001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 356 0x4022b0001 FastTree.empty FastTree.empty))))
def mt10_16 : FastTree (Nat) := (FastTree.node 178 0x10000c059 (FastTree.node 89 0x148800043 (FastTree.node 44 0x10010005b (FastTree.node 22 0x424000027 mt10_0 mt10_1) (FastTree.node 67 0x20500063 mt10_2 mt10_3)) (FastTree.node 134 0x10000405d (FastTree.node 112 0x425400003 mt10_4 mt10_5) (FastTree.node 156 0x10a004045 mt10_6 mt10_7))) (FastTree.node 268 0x148044041 (FastTree.node 223 0x300310011 (FastTree.node 201 0x680108009 mt10_8 mt10_9) (FastTree.node 246 0x400138021 mt10_10 mt10_11)) (FastTree.node 313 0x1020d4001 (FastTree.node 291 0x24c40041 mt10_12 mt10_13) (FastTree.node 335 0x4b0084001 mt10_14 mt10_15))))
def mt10_17 : FastTree (Nat) := (FastTree.node 369 0x4205a0001 (FastTree.node 363 0x7e0001 (FastTree.node 360 0x600390001 (FastTree.node 359 0x300390001 (FastTree.node 358 0x1022d0001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 362 0x602290001 (FastTree.node 361 0x302290001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 366 0x64e0001 (FastTree.node 365 0x26e0001 (FastTree.node 364 0x205e0001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 368 0x4007a0001 (FastTree.node 367 0x244e0001 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 375 0x20dc0001 (FastTree.node 372 0x4244a0001 (FastTree.node 371 0x4064a0001 (FastTree.node 370 0x4026a0001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 374 0x100bc0001 (FastTree.node 373 0xfc0001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 378 0x2ec0001 (FastTree.node 377 0x1409c0001 (FastTree.node 376 0x609c0001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 379 0x102ac0001 FastTree.empty FastTree.empty))))
def mt10_18 : FastTree (Nat) := (FastTree.node 391 0x601380001 (FastTree.node 386 0x1488c0001 (FastTree.node 383 0x10a8c0001 (FastTree.node 382 0xe8c0001 (FastTree.node 381 0x24cc0001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 385 0x688c0001 (FastTree.node 384 0x2c8c0001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 389 0x101b80001 (FastTree.node 388 0x401780001 (FastTree.node 387 0x1f80001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 390 0x301380001 FastTree.empty FastTree.empty))) (FastTree.node 397 0x4a1180001 (FastTree.node 394 0x61980001 (FastTree.node 393 0x421580001 (FastTree.node 392 0x21d80001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 396 0xe1180001 (FastTree.node 395 0x141980001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 400 0x681180001 (FastTree.node 399 0x381180001 (FastTree.node 398 0x1c1180001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 401 0x3e80001 FastTree.empty FastTree.empty))))
def mt10_19 : FastTree (Nat) := (FastTree.node 414 0x149880001 (FastTree.node 408 0x407480001 (FastTree.node 405 0x603280001 (FastTree.node 404 0x303280001 (FastTree.node 403 0x103a80001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 407 0x25c80001 (FastTree.node 406 0x7c80001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 411 0x10b880001 (FastTree.node 410 0xf880001 (FastTree.node 409 0x425480001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 413 0x69880001 (FastTree.node 412 0x2d880001 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 420 0x3d080001 (FastTree.node 417 0x11b080001 (FastTree.node 416 0x417080001 (FastTree.node 415 0x1f080001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 419 0x613080001 (FastTree.node 418 0x313080001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 423 0x159080001 (FastTree.node 422 0x79080001 (FastTree.node 421 0x435080001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 424 0xf1080001 FastTree.empty FastTree.empty))))
def mt10_20 : FastTree (Nat) := (FastTree.node 436 0x600000ce (FastTree.node 431 0x1000000de (FastTree.node 428 0x691080001 (FastTree.node 427 0x391080001 (FastTree.node 426 0x1d1080001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 430 0x4000000be (FastTree.node 429 0xfe FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 434 0x200000ee (FastTree.node 433 0x60000009e (FastTree.node 432 0x30000009e FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 435 0x4200000ae FastTree.empty FastTree.empty))) (FastTree.node 442 0x68000008e (FastTree.node 439 0x4a000008e (FastTree.node 438 0xe000008e (FastTree.node 437 0x1400000ce FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 441 0x38000008e (FastTree.node 440 0x1c000008e FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 445 0x1020000d6 (FastTree.node 444 0x4020000b6 (FastTree.node 443 0x20000f6 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 446 0x302000096 FastTree.empty FastTree.empty))))
def mt10_21 : FastTree (Nat) := (FastTree.node 459 0x11a000086 (FastTree.node 453 0x10a0000c6 (FastTree.node 450 0x4060000a6 (FastTree.node 449 0x240000e6 (FastTree.node 448 0x60000e6 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 452 0xe0000c6 (FastTree.node 451 0x4240000a6 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 456 0x1480000c6 (FastTree.node 455 0x680000c6 (FastTree.node 454 0x2c0000c6 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 458 0x416000086 (FastTree.node 457 0x1e000086 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 465 0x158000086 (FastTree.node 462 0x3c000086 (FastTree.node 461 0x612000086 (FastTree.node 460 0x312000086 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 464 0x78000086 (FastTree.node 463 0x434000086 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 468 0x1d0000086 (FastTree.node 467 0x4b0000086 (FastTree.node 466 0xf0000086 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 469 0x390000086 FastTree.empty FastTree.empty))))
def mt10_22 : FastTree (Nat) := (FastTree.node 481 0x4a010008a (FastTree.node 476 0x201000ea (FastTree.node 473 0x1001000da (FastTree.node 472 0x4001000ba (FastTree.node 471 0x1000fa FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 475 0x60010009a (FastTree.node 474 0x30010009a FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 479 0x1401000ca (FastTree.node 478 0x601000ca (FastTree.node 477 0x4201000aa FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 480 0xe010008a FastTree.empty FastTree.empty))) (FastTree.node 487 0x4003000b2 (FastTree.node 484 0x68010008a (FastTree.node 483 0x38010008a (FastTree.node 482 0x1c010008a FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 486 0x22000f2 (FastTree.node 485 0x3000f2 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 490 0x1022000d2 (FastTree.node 489 0x1003000d2 (FastTree.node 488 0x4022000b2 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 491 0x300300092 FastTree.empty FastTree.empty))))
def mt10_23 : FastTree (Nat) := (FastTree.node 503 0x4064000a2 (FastTree.node 498 0x64000e2 (FastTree.node 495 0x7000e2 (FastTree.node 494 0x602200092 (FastTree.node 493 0x302200092 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 497 0x26000e2 (FastTree.node 496 0x205000e2 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 501 0x4205000a2 (FastTree.node 500 0x4007000a2 (FastTree.node 499 0x244000e2 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 502 0x4026000a2 FastTree.empty FastTree.empty))) (FastTree.node 509 0x1409000c2 (FastTree.node 506 0x100b000c2 (FastTree.node 505 0xf000c2 (FastTree.node 504 0x4244000a2 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 508 0x609000c2 (FastTree.node 507 0x20d000c2 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 512 0x6c000c2 (FastTree.node 511 0x102a000c2 (FastTree.node 510 0x2e000c2 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 513 0x24c000c2 FastTree.empty FastTree.empty))))
def mt10_24 : FastTree (Nat) := (FastTree.node 525 0x421500082 (FastTree.node 520 0x401700082 (FastTree.node 517 0x688000c2 (FastTree.node 516 0x2c8000c2 (FastTree.node 515 0x10a8000c2 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 519 0x1f00082 (FastTree.node 518 0x1488000c2 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 523 0x601300082 (FastTree.node 522 0x301300082 (FastTree.node 521 0x101b00082 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 524 0x21d00082 FastTree.empty FastTree.empty))) (FastTree.node 531 0x381100082 (FastTree.node 528 0xe1100082 (FastTree.node 527 0x141900082 (FastTree.node 526 0x61900082 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 530 0x1c1100082 (FastTree.node 529 0x4a1100082 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 534 0x403600082 (FastTree.node 533 0x3e00082 (FastTree.node 532 0x681100082 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 535 0x103a00082 FastTree.empty FastTree.empty))))
def mt10_25 : FastTree (Nat) := (FastTree.node 548 0x417000082 (FastTree.node 542 0xf800082 (FastTree.node 539 0x25c00082 (FastTree.node 538 0x7c00082 (FastTree.node 537 0x603200082 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 541 0x425400082 (FastTree.node 540 0x407400082 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 545 0x69800082 (FastTree.node 544 0x2d800082 (FastTree.node 543 0x10b800082 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 547 0x1f000082 (FastTree.node 546 0x149800082 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 554 0x79000082 (FastTree.node 551 0x613000082 (FastTree.node 550 0x313000082 (FastTree.node 549 0x11b000082 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 553 0x435000082 (FastTree.node 552 0x3d000082 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 557 0x4b1000082 (FastTree.node 556 0xf1000082 (FastTree.node 555 0x159000082 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 558 0x1d1000082 FastTree.empty FastTree.empty))))
def mt10_26 : FastTree (Nat) := (FastTree.node 570 0x60000411c (FastTree.node 565 0x1000001dc (FastTree.node 562 0x417c (FastTree.node 561 0x1fc (FastTree.node 560 0x691000082 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 564 0x40000413c (FastTree.node 563 0x4000001bc FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 568 0x60000019c (FastTree.node 567 0x30000019c (FastTree.node 566 0x10000415c FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 569 0x30000411c FastTree.empty FastTree.empty))) (FastTree.node 576 0x1400001cc (FastTree.node 573 0x4200001ac (FastTree.node 572 0x2000416c (FastTree.node 571 0x200001ec FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 575 0x600001cc (FastTree.node 574 0x42000412c FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 579 0xe000018c (FastTree.node 578 0x14000414c (FastTree.node 577 0x6000414c FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 580 0x4a000018c FastTree.empty FastTree.empty))))
def mt10_27 : FastTree (Nat) := (FastTree.node 593 0x1020001d4 (FastTree.node 587 0x38000410c (FastTree.node 584 0xe000410c (FastTree.node 583 0x68000018c (FastTree.node 582 0x38000018c FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 586 0x1c000410c (FastTree.node 585 0x4a000410c FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 590 0x2004174 (FastTree.node 589 0x20001f4 (FastTree.node 588 0x68000410c FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 592 0x402004134 (FastTree.node 591 0x4020001b4 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 599 0x60001e4 (FastTree.node 596 0x602000194 (FastTree.node 595 0x302000194 (FastTree.node 594 0x102004154 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 598 0x602004114 (FastTree.node 597 0x302004114 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 602 0x24004164 (FastTree.node 601 0x6004164 (FastTree.node 600 0x240001e4 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 603 0x4060001a4 FastTree.empty FastTree.empty))))
def mt10_28 : FastTree (Nat) := (FastTree.node 615 0x68004144 (FastTree.node 610 0x680001c4 (FastTree.node 607 0xe0001c4 (FastTree.node 606 0x424004124 (FastTree.node 605 0x406004124 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 609 0x2c0001c4 (FastTree.node 608 0x10a0001c4 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 613 0x10a004144 (FastTree.node 612 0xe004144 (FastTree.node 611 0x1480001c4 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 614 0x2c004144 FastTree.empty FastTree.empty))) (FastTree.node 621 0x612000184 (FastTree.node 618 0x416000184 (FastTree.node 617 0x1e000184 (FastTree.node 616 0x148004144 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 620 0x312000184 (FastTree.node 619 0x11a000184 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 624 0x78000184 (FastTree.node 623 0x434000184 (FastTree.node 622 0x3c000184 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 625 0x158000184 FastTree.empty FastTree.empty))))
def mt10_29 : FastTree (Nat) := (FastTree.node 638 0x78004104 (FastTree.node 632 0x416004104 (FastTree.node 629 0x390000184 (FastTree.node 628 0x1d0000184 (FastTree.node 627 0x4b0000184 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 631 0x1e004104 (FastTree.node 630 0x690000184 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 635 0x612004104 (FastTree.node 634 0x312004104 (FastTree.node 633 0x11a004104 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 637 0x434004104 (FastTree.node 636 0x3c004104 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 644 0x690004104 (FastTree.node 641 0x4b0004104 (FastTree.node 640 0xf0004104 (FastTree.node 639 0x158004104 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 643 0x390004104 (FastTree.node 642 0x1d0004104 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 647 0x4378 (FastTree.node 646 0x1002f8 (FastTree.node 645 0x3f8 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 648 0xc278 FastTree.empty FastTree.empty))))
def mt10_30 : FastTree (Nat) := (FastTree.node 660 0x300000398 (FastTree.node 655 0x1000003d8 (FastTree.node 652 0x400004338 (FastTree.node 651 0x4001002b8 (FastTree.node 650 0x4000003b8 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 654 0x400108238 (FastTree.node 653 0x40000c238 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 658 0x10000c258 (FastTree.node 657 0x100004358 (FastTree.node 656 0x1001002d8 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 659 0x100108258 FastTree.empty FastTree.empty))) (FastTree.node 666 0x30000c218 (FastTree.node 663 0x600100298 (FastTree.node 662 0x300100298 (FastTree.node 661 0x600000398 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 665 0x600004318 (FastTree.node 664 0x300004318 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 669 0x600108218 (FastTree.node 668 0x300108218 (FastTree.node 667 0x60000c218 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 670 0x200003e8 FastTree.empty FastTree.empty))))
def mt10_31 : FastTree (Nat) := (FastTree.node 682 0x601002c8 (FastTree.node 677 0x420004328 (FastTree.node 674 0x20108268 (FastTree.node 673 0x2000c268 (FastTree.node 672 0x20004368 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 676 0x4201002a8 (FastTree.node 675 0x4200003a8 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 680 0x600003c8 (FastTree.node 679 0x420108228 (FastTree.node 678 0x42000c228 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 681 0x1400003c8 FastTree.empty FastTree.empty))) (FastTree.node 688 0x60108248 (FastTree.node 685 0x140004348 (FastTree.node 684 0x60004348 (FastTree.node 683 0x1401002c8 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 687 0x14000c248 (FastTree.node 686 0x6000c248 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 691 0x4a0000388 (FastTree.node 690 0xe0000388 (FastTree.node 689 0x140108248 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 692 0x1c0000388 FastTree.empty FastTree.empty))))
def mt10_32 : FastTree (Nat) := (FastTree.node 704 0x680004308 (FastTree.node 699 0x680100288 (FastTree.node 696 0x4a0100288 (FastTree.node 695 0xe0100288 (FastTree.node 694 0x680000388 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 698 0x380100288 (FastTree.node 697 0x1c0100288 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 702 0x1c0004308 (FastTree.node 701 0x4a0004308 (FastTree.node 700 0xe0004308 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 703 0x380004308 FastTree.empty FastTree.empty))) (FastTree.node 710 0xe0108208 (FastTree.node 707 0x1c000c208 (FastTree.node 706 0x4a000c208 (FastTree.node 705 0xe000c208 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 709 0x68000c208 (FastTree.node 708 0x38000c208 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 713 0x380108208 (FastTree.node 712 0x1c0108208 (FastTree.node 711 0x4a0108208 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 714 0x680108208 FastTree.empty FastTree.empty))))
def mt10_33 : FastTree (Nat) := (FastTree.node 536 0x303200082 (FastTree.node 447 0x602000096 (FastTree.node 402 0x403680001 (FastTree.node 380 0x6cc0001 mt10_17 mt10_18) (FastTree.node 425 0x4b1080001 mt10_19 mt10_20)) (FastTree.node 492 0x600300092 (FastTree.node 470 0x690000086 mt10_21 mt10_22) (FastTree.node 514 0xe8000c2 mt10_23 mt10_24))) (FastTree.node 626 0xf0000184 (FastTree.node 581 0x1c000018c (FastTree.node 559 0x391000082 mt10_25 mt10_26) (FastTree.node 604 0x4240001a4 mt10_27 mt10_28)) (FastTree.node 671 0x201002e8 (FastTree.node 649 0x108278 mt10_29 mt10_30) (FastTree.node 693 0x380000388 mt10_31 mt10_32))))
def mt10_34 : FastTree (Nat) := (FastTree.node 727 0x310470 (FastTree.node 721 0x2004570 (FastTree.node 718 0x3004f0 (FastTree.node 717 0x1006f0 (FastTree.node 716 0x20005f0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 720 0x4770 (FastTree.node 719 0x22004f0 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 724 0x1c470 (FastTree.node 723 0x108670 (FastTree.node 722 0xc670 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 726 0x118470 (FastTree.node 725 0x2014470 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 733 0x4022004b0 (FastTree.node 730 0x4020005b0 (FastTree.node 729 0x4000007b0 (FastTree.node 728 0x2210470 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 732 0x4003004b0 (FastTree.node 731 0x4001006b0 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 736 0x40000c630 (FastTree.node 735 0x402004530 (FastTree.node 734 0x400004730 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 737 0x400108630 FastTree.empty FastTree.empty))))
def mt10_35 : FastTree (Nat) := (FastTree.node 749 0x102004550 (FastTree.node 744 0x1020005d0 (FastTree.node 741 0x400310430 (FastTree.node 740 0x400118430 (FastTree.node 739 0x402014430 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 743 0x1000007d0 (FastTree.node 742 0x402210430 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 747 0x1022004d0 (FastTree.node 746 0x1003004d0 (FastTree.node 745 0x1001006d0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 748 0x100004750 FastTree.empty FastTree.empty))) (FastTree.node 755 0x100310450 (FastTree.node 752 0x10001c450 (FastTree.node 751 0x100108650 (FastTree.node 750 0x10000c650 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 754 0x100118450 (FastTree.node 753 0x102014450 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 758 0x600000790 (FastTree.node 757 0x300000790 (FastTree.node 756 0x102210450 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 759 0x302000590 FastTree.empty FastTree.empty))))
def mt10_36 : FastTree (Nat) := (FastTree.node 772 0x60000c610 (FastTree.node 766 0x602200490 (FastTree.node 763 0x300300490 (FastTree.node 762 0x600100690 (FastTree.node 761 0x300100690 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 765 0x302200490 (FastTree.node 764 0x600300490 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 769 0x302004510 (FastTree.node 768 0x600004710 (FastTree.node 767 0x300004710 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 771 0x30000c610 (FastTree.node 770 0x602004510 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 778 0x602014410 (FastTree.node 775 0x30001c410 (FastTree.node 774 0x600108610 (FastTree.node 773 0x300108610 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 777 0x302014410 (FastTree.node 776 0x60001c410 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 781 0x300310410 (FastTree.node 780 0x600118410 (FastTree.node 779 0x300118410 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 782 0x600310410 FastTree.empty FastTree.empty))))
def mt10_37 : FastTree (Nat) := (FastTree.node 794 0x7008e0 (FastTree.node 789 0x240009e0 (FastTree.node 786 0x20000be0 (FastTree.node 785 0xfe0 (FastTree.node 784 0x602210410 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 788 0x60009e0 (FastTree.node 787 0x2000de0 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 792 0x300ce0 (FastTree.node 791 0x20100ae0 (FastTree.node 790 0x100ee0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 793 0x2200ce0 FastTree.empty FastTree.empty))) (FastTree.node 800 0x20004b60 (FastTree.node 797 0x64008e0 (FastTree.node 796 0x26008e0 (FastTree.node 795 0x205008e0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 799 0x4f60 (FastTree.node 798 0x244008e0 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 803 0x24004960 (FastTree.node 802 0x6004960 (FastTree.node 801 0x2004d60 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 804 0xce60 FastTree.empty FastTree.empty))))
def mt10_38 : FastTree (Nat) := (FastTree.node 817 0x24024860 (FastTree.node 811 0x310c60 (FastTree.node 808 0x1cc60 (FastTree.node 807 0x20108a60 (FastTree.node 806 0x2000ca60 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 810 0x118c60 (FastTree.node 809 0x2014c60 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 814 0x2002c860 (FastTree.node 813 0x3c860 (FastTree.node 812 0x2210c60 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 816 0x6024860 (FastTree.node 815 0x2034860 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 823 0x20520860 (FastTree.node 820 0x330860 (FastTree.node 819 0x20128860 (FastTree.node 818 0x138860 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 822 0x720860 (FastTree.node 821 0x2230860 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 826 0x24420860 (FastTree.node 825 0x6420860 (FastTree.node 824 0x2620860 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 827 0x400000fa0 FastTree.empty FastTree.empty))))
def mt10_39 : FastTree (Nat) := (FastTree.node 839 0x4064008a0 (FastTree.node 834 0x400300ca0 (FastTree.node 831 0x4240009a0 (FastTree.node 830 0x4060009a0 (FastTree.node 829 0x402000da0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 833 0x420100aa0 (FastTree.node 832 0x400100ea0 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 837 0x4205008a0 (FastTree.node 836 0x4007008a0 (FastTree.node 835 0x402200ca0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 838 0x4026008a0 FastTree.empty FastTree.empty))) (FastTree.node 845 0x424004920 (FastTree.node 842 0x420004b20 (FastTree.node 841 0x400004f20 (FastTree.node 840 0x4244008a0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 844 0x406004920 (FastTree.node 843 0x402004d20 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 848 0x42000ca20 (FastTree.node 847 0x400108e20 (FastTree.node 846 0x40000ce20 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 849 0x420108a20 FastTree.empty FastTree.empty))))
def mt10_40 : FastTree (Nat) := (FastTree.node 861 0x420128820 (FastTree.node 856 0x42002c820 (FastTree.node 853 0x400310c20 (FastTree.node 852 0x400118c20 (FastTree.node 851 0x402014c20 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 855 0x40003c820 (FastTree.node 854 0x402210c20 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 859 0x424024820 (FastTree.node 858 0x406024820 (FastTree.node 857 0x402034820 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 860 0x400138820 FastTree.empty FastTree.empty))) (FastTree.node 867 0x406420820 (FastTree.node 864 0x400720820 (FastTree.node 863 0x402230820 (FastTree.node 862 0x400330820 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 866 0x402620820 (FastTree.node 865 0x420520820 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 870 0x1000017c0 (FastTree.node 869 0x1fc0 (FastTree.node 868 0x424420820 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 871 0x20001bc0 FastTree.empty FastTree.empty))))
def mt10_41 : FastTree (Nat) := (FastTree.node 883 0x101ec0 (FastTree.node 878 0xe0011c0 (FastTree.node 875 0x1020015c0 (FastTree.node 874 0x2001dc0 (FastTree.node 873 0x1400013c0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 877 0x240019c0 (FastTree.node 876 0x60019c0 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 881 0x680011c0 (FastTree.node 880 0x2c0011c0 (FastTree.node 879 0x10a0011c0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 882 0x1480011c0 FastTree.empty FastTree.empty))) (FastTree.node 889 0x2201cc0 (FastTree.node 886 0x601012c0 (FastTree.node 885 0x20101ac0 (FastTree.node 884 0x1001016c0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 888 0x301cc0 (FastTree.node 887 0x1401012c0 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 892 0x7018c0 (FastTree.node 891 0x1022014c0 (FastTree.node 890 0x1003014c0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 893 0x205018c0 FastTree.empty FastTree.empty))))
def mt10_42 : FastTree (Nat) := (FastTree.node 906 0xe8010c0 (FastTree.node 900 0x609010c0 (FastTree.node 897 0xf010c0 (FastTree.node 896 0x244018c0 (FastTree.node 895 0x64018c0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 899 0x20d010c0 (FastTree.node 898 0x100b010c0 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 903 0x102a010c0 (FastTree.node 902 0x2e010c0 (FastTree.node 901 0x1409010c0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 905 0x24c010c0 (FastTree.node 904 0x6c010c0 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 912 0x100005740 (FastTree.node 909 0x688010c0 (FastTree.node 908 0x2c8010c0 (FastTree.node 907 0x10a8010c0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 911 0x5f40 (FastTree.node 910 0x1488010c0 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 915 0x140005340 (FastTree.node 914 0x60005340 (FastTree.node 913 0x20005b40 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 916 0x2005d40 FastTree.empty FastTree.empty))))
def mt10_43 : FastTree (Nat) := (FastTree.node 928 0x100109640 (FastTree.node 923 0x68005140 (FastTree.node 920 0xe005140 (FastTree.node 919 0x24005940 (FastTree.node 918 0x6005940 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 922 0x2c005140 (FastTree.node 921 0x10a005140 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 926 0x109e40 (FastTree.node 925 0xde40 (FastTree.node 924 0x148005140 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 927 0x10000d640 FastTree.empty FastTree.empty))) (FastTree.node 934 0x140109240 (FastTree.node 931 0x6000d240 (FastTree.node 930 0x20109a40 (FastTree.node 929 0x2000da40 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 933 0x60109240 (FastTree.node 932 0x14000d240 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 937 0x119c40 (FastTree.node 936 0x2015c40 (FastTree.node 935 0x1dc40 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 938 0x311c40 FastTree.empty FastTree.empty))))
def mt10_44 : FastTree (Nat) := (FastTree.node 951 0x20129840 (FastTree.node 945 0x3d840 (FastTree.node 942 0x100119440 (FastTree.node 941 0x102015440 (FastTree.node 940 0x10001d440 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 944 0x102211440 (FastTree.node 943 0x100311440 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 948 0x6025840 (FastTree.node 947 0x2035840 (FastTree.node 946 0x2002d840 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 950 0x139840 (FastTree.node 949 0x24025840 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 957 0x6421840 (FastTree.node 954 0x721840 (FastTree.node 953 0x2231840 (FastTree.node 952 0x331840 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 956 0x2621840 (FastTree.node 955 0x20521840 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 960 0x10005d040 (FastTree.node 959 0x7d040 (FastTree.node 958 0x24421840 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 961 0x2006d040 FastTree.empty FastTree.empty))))
def mt10_45 : FastTree (Nat) := (FastTree.node 973 0x179040 (FastTree.node 968 0xe045040 (FastTree.node 965 0x102055040 (FastTree.node 964 0x2075040 (FastTree.node 963 0x14004d040 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 967 0x24065040 (FastTree.node 966 0x6065040 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 971 0x68045040 (FastTree.node 970 0x2c045040 (FastTree.node 969 0x10a045040 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 972 0x148045040 FastTree.empty FastTree.empty))) (FastTree.node 979 0x2271040 (FastTree.node 976 0x60149040 (FastTree.node 975 0x20169040 (FastTree.node 974 0x100159040 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 978 0x371040 (FastTree.node 977 0x140149040 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 982 0x761040 (FastTree.node 981 0x102251040 (FastTree.node 980 0x100351040 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 983 0x20561040 FastTree.empty FastTree.empty))))
def mt10_46 : FastTree (Nat) := (FastTree.node 996 0xe841040 (FastTree.node 990 0x60941040 (FastTree.node 987 0xf41040 (FastTree.node 986 0x24461040 (FastTree.node 985 0x6461040 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 989 0x20d41040 (FastTree.node 988 0x100b41040 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 993 0x102a41040 (FastTree.node 992 0x2e41040 (FastTree.node 991 0x140941040 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 995 0x24c41040 (FastTree.node 994 0x6c41040 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1002 0x400002f80 (FastTree.node 999 0x68841040 (FastTree.node 998 0x2c841040 (FastTree.node 997 0x10a841040 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1001 0x3f80 (FastTree.node 1000 0x148841040 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1005 0x600002780 (FastTree.node 1004 0x300002780 (FastTree.node 1003 0x100003780 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1006 0x20003b80 FastTree.empty FastTree.empty))))
def mt10_47 : FastTree (Nat) := (FastTree.node 1018 0x302002580 (FastTree.node 1013 0x380002380 (FastTree.node 1010 0xe0002380 (FastTree.node 1009 0x140003380 (FastTree.node 1008 0x60003380 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1012 0x1c0002380 (FastTree.node 1011 0x4a0002380 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1016 0x402002d80 (FastTree.node 1015 0x2003d80 (FastTree.node 1014 0x680002380 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1017 0x102003580 FastTree.empty FastTree.empty))) (FastTree.node 1024 0xe003180 (FastTree.node 1021 0x24003980 (FastTree.node 1020 0x6003980 (FastTree.node 1019 0x602002580 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1023 0x424002980 (FastTree.node 1022 0x406002980 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1027 0x68003180 (FastTree.node 1026 0x2c003180 (FastTree.node 1025 0x10a003180 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1028 0x148003180 FastTree.empty FastTree.empty))))
def mt10_48 : FastTree (Nat) := (FastTree.node 1040 0x1d0002180 (FastTree.node 1035 0x434002180 (FastTree.node 1032 0x312002180 (FastTree.node 1031 0x11a002180 (FastTree.node 1030 0x416002180 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1034 0x3c002180 (FastTree.node 1033 0x612002180 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1038 0xf0002180 (FastTree.node 1037 0x158002180 (FastTree.node 1036 0x78002180 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1039 0x4b0002180 FastTree.empty FastTree.empty))) (FastTree.node 1046 0x300102680 (FastTree.node 1043 0x103e80 (FastTree.node 1042 0x690002180 (FastTree.node 1041 0x390002180 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1045 0x100103680 (FastTree.node 1044 0x400102e80 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1049 0x420102a80 (FastTree.node 1048 0x20103a80 (FastTree.node 1047 0x600102680 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1050 0x60103280 FastTree.empty FastTree.empty))))
def mt10_49 : FastTree (Nat) := (FastTree.node 1062 0x102203480 (FastTree.node 1057 0x303c80 (FastTree.node 1054 0x1c0102280 (FastTree.node 1053 0x4a0102280 (FastTree.node 1052 0xe0102280 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1056 0x680102280 (FastTree.node 1055 0x380102280 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1060 0x402202c80 (FastTree.node 1059 0x400302c80 (FastTree.node 1058 0x2203c80 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1061 0x100303480 FastTree.empty FastTree.empty))) (FastTree.node 1068 0x20503880 (FastTree.node 1065 0x302202480 (FastTree.node 1064 0x600302480 (FastTree.node 1063 0x300302480 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1067 0x703880 (FastTree.node 1066 0x602202480 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1071 0x24403880 (FastTree.node 1070 0x6403880 (FastTree.node 1069 0x2603880 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1072 0x400702880 FastTree.empty FastTree.empty))))
def mt10_50 : FastTree (Nat) := (FastTree.node 894 0x26018c0 (FastTree.node 805 0x108e60 (FastTree.node 760 0x602000590 (FastTree.node 738 0x40001c430 mt10_34 mt10_35) (FastTree.node 783 0x302210410 mt10_36 mt10_37)) (FastTree.node 850 0x40001cc20 (FastTree.node 828 0x420000ba0 mt10_38 mt10_39) (FastTree.node 872 0x600013c0 mt10_40 mt10_41))) (FastTree.node 984 0x2661040 (FastTree.node 939 0x2211c40 (FastTree.node 917 0x102005540 mt10_42 mt10_43) (FastTree.node 962 0x6004d040 mt10_44 mt10_45)) (FastTree.node 1029 0x1e002180 (FastTree.node 1007 0x420002b80 mt10_46 mt10_47) (FastTree.node 1051 0x140103280 mt10_48 mt10_49))))
def mt10_51 : FastTree (Nat) := (FastTree.node 1085 0x24c03080 (FastTree.node 1079 0x20d03080 (FastTree.node 1076 0x424402880 (FastTree.node 1075 0x406402880 (FastTree.node 1074 0x402602880 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1078 0x100b03080 (FastTree.node 1077 0xf03080 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1082 0x2e03080 (FastTree.node 1081 0x140903080 (FastTree.node 1080 0x60903080 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1084 0x6c03080 (FastTree.node 1083 0x102a03080 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1091 0x1f02080 (FastTree.node 1088 0x2c803080 (FastTree.node 1087 0x10a803080 (FastTree.node 1086 0xe803080 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1090 0x148803080 (FastTree.node 1089 0x68803080 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1094 0x301302080 (FastTree.node 1093 0x101b02080 (FastTree.node 1092 0x401702080 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1095 0x601302080 FastTree.empty FastTree.empty))))
def mt10_52 : FastTree (Nat) := (FastTree.node 1107 0x103a02080 (FastTree.node 1102 0x1c1102080 (FastTree.node 1099 0x141902080 (FastTree.node 1098 0x61902080 (FastTree.node 1097 0x421502080 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1101 0x4a1102080 (FastTree.node 1100 0xe1102080 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1105 0x3e02080 (FastTree.node 1104 0x681102080 (FastTree.node 1103 0x381102080 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1106 0x403602080 FastTree.empty FastTree.empty))) (FastTree.node 1113 0x425402080 (FastTree.node 1110 0x7c02080 (FastTree.node 1109 0x603202080 (FastTree.node 1108 0x303202080 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1112 0x407402080 (FastTree.node 1111 0x25c02080 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1116 0x2d802080 (FastTree.node 1115 0x10b802080 (FastTree.node 1114 0xf802080 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1117 0x69802080 FastTree.empty FastTree.empty))))
def mt10_53 : FastTree (Nat) := (FastTree.node 1130 0x1d1002080 (FastTree.node 1124 0x3d002080 (FastTree.node 1121 0x11b002080 (FastTree.node 1120 0x417002080 (FastTree.node 1119 0x1f002080 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1123 0x613002080 (FastTree.node 1122 0x313002080 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1127 0x159002080 (FastTree.node 1126 0x79002080 (FastTree.node 1125 0x435002080 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1129 0x4b1002080 (FastTree.node 1128 0xf1002080 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1136 0x300006700 (FastTree.node 1133 0x7f00 (FastTree.node 1132 0x691002080 (FastTree.node 1131 0x391002080 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1135 0x100007700 (FastTree.node 1134 0x400006f00 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1139 0x420006b00 (FastTree.node 1138 0x20007b00 (FastTree.node 1137 0x600006700 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1140 0x60007300 FastTree.empty FastTree.empty))))
def mt10_54 : FastTree (Nat) := (FastTree.node 1152 0x6007900 (FastTree.node 1147 0x2007d00 (FastTree.node 1144 0x1c0006300 (FastTree.node 1143 0x4a0006300 (FastTree.node 1142 0xe0006300 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1146 0x680006300 (FastTree.node 1145 0x380006300 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1150 0x302006500 (FastTree.node 1149 0x102007500 (FastTree.node 1148 0x402006d00 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1151 0x602006500 FastTree.empty FastTree.empty))) (FastTree.node 1158 0x2c007100 (FastTree.node 1155 0x424006900 (FastTree.node 1154 0x406006900 (FastTree.node 1153 0x24007900 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1157 0x10a007100 (FastTree.node 1156 0xe007100 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1161 0x1e006100 (FastTree.node 1160 0x148007100 (FastTree.node 1159 0x68007100 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1162 0x416006100 FastTree.empty FastTree.empty))))
def mt10_55 : FastTree (Nat) := (FastTree.node 1175 0xfe00 (FastTree.node 1169 0x158006100 (FastTree.node 1166 0x3c006100 (FastTree.node 1165 0x612006100 (FastTree.node 1164 0x312006100 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1168 0x78006100 (FastTree.node 1167 0x434006100 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1172 0x1d0006100 (FastTree.node 1171 0x4b0006100 (FastTree.node 1170 0xf0006100 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1174 0x690006100 (FastTree.node 1173 0x390006100 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1181 0x30000e600 (FastTree.node 1178 0x40010ae00 (FastTree.node 1177 0x40000ee00 (FastTree.node 1176 0x10be00 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1180 0x10010b600 (FastTree.node 1179 0x10000f600 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1184 0x60010a600 (FastTree.node 1183 0x30010a600 (FastTree.node 1182 0x60000e600 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1185 0x2000fa00 FastTree.empty FastTree.empty))))
def mt10_56 : FastTree (Nat) := (FastTree.node 1197 0x68000e200 (FastTree.node 1192 0x14010b200 (FastTree.node 1189 0x6000f200 (FastTree.node 1188 0x42010aa00 (FastTree.node 1187 0x42000ea00 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1191 0x6010b200 (FastTree.node 1190 0x14000f200 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1195 0x1c000e200 (FastTree.node 1194 0x4a000e200 (FastTree.node 1193 0xe000e200 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1196 0x38000e200 FastTree.empty FastTree.empty))) (FastTree.node 1203 0x1fc00 (FastTree.node 1200 0x1c010a200 (FastTree.node 1199 0x4a010a200 (FastTree.node 1198 0xe010a200 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1202 0x68010a200 (FastTree.node 1201 0x38010a200 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1206 0x313c00 (FastTree.node 1205 0x11bc00 (FastTree.node 1204 0x2017c00 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1207 0x2213c00 FastTree.empty FastTree.empty))))
def mt10_57 : FastTree (Nat) := (FastTree.node 1219 0x60001e400 (FastTree.node 1214 0x102017400 (FastTree.node 1211 0x400312c00 (FastTree.node 1210 0x40011ac00 (FastTree.node 1209 0x402016c00 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1213 0x10001f400 (FastTree.node 1212 0x402212c00 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1217 0x102213400 (FastTree.node 1216 0x100313400 (FastTree.node 1215 0x10011b400 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1218 0x30001e400 FastTree.empty FastTree.empty))) (FastTree.node 1225 0x600312400 (FastTree.node 1222 0x30011a400 (FastTree.node 1221 0x602016400 (FastTree.node 1220 0x302016400 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1224 0x300312400 (FastTree.node 1223 0x60011a400 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1228 0x3f800 (FastTree.node 1227 0x602212400 (FastTree.node 1226 0x302212400 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1229 0x2002f800 FastTree.empty FastTree.empty))))
def mt10_58 : FastTree (Nat) := (FastTree.node 1241 0x24423800 (FastTree.node 1236 0x2233800 (FastTree.node 1233 0x13b800 (FastTree.node 1232 0x24027800 (FastTree.node 1231 0x6027800 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1235 0x333800 (FastTree.node 1234 0x2012b800 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1239 0x2623800 (FastTree.node 1238 0x20523800 (FastTree.node 1237 0x723800 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1240 0x6423800 FastTree.empty FastTree.empty))) (FastTree.node 1247 0x40013a800 (FastTree.node 1244 0x402036800 (FastTree.node 1243 0x42002e800 (FastTree.node 1242 0x40003e800 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1246 0x424026800 (FastTree.node 1245 0x406026800 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1250 0x402232800 (FastTree.node 1249 0x400332800 (FastTree.node 1248 0x42012a800 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1251 0x400722800 FastTree.empty FastTree.empty))))
def mt10_59 : FastTree (Nat) := (FastTree.node 1264 0x24067000 (FastTree.node 1258 0x2006f000 (FastTree.node 1255 0x424422800 (FastTree.node 1254 0x406422800 (FastTree.node 1253 0x402622800 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1257 0x10005f000 (FastTree.node 1256 0x7f000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1261 0x2077000 (FastTree.node 1260 0x14004f000 (FastTree.node 1259 0x6004f000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1263 0x6067000 (FastTree.node 1262 0x102057000 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1270 0x17b000 (FastTree.node 1267 0x2c047000 (FastTree.node 1266 0x10a047000 (FastTree.node 1265 0xe047000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1269 0x148047000 (FastTree.node 1268 0x68047000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1273 0x6014b000 (FastTree.node 1272 0x2016b000 (FastTree.node 1271 0x10015b000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1274 0x14014b000 FastTree.empty FastTree.empty))))
def mt10_60 : FastTree (Nat) := (FastTree.node 1286 0x20d43000 (FastTree.node 1281 0x2663000 (FastTree.node 1278 0x102253000 (FastTree.node 1277 0x100353000 (FastTree.node 1276 0x2273000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1280 0x20563000 (FastTree.node 1279 0x763000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1284 0xf43000 (FastTree.node 1283 0x24463000 (FastTree.node 1282 0x6463000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1285 0x100b43000 FastTree.empty FastTree.empty))) (FastTree.node 1292 0x24c43000 (FastTree.node 1289 0x2e43000 (FastTree.node 1288 0x140943000 (FastTree.node 1287 0x60943000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1291 0x6c43000 (FastTree.node 1290 0x102a43000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1295 0x2c843000 (FastTree.node 1294 0x10a843000 (FastTree.node 1293 0xe843000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1296 0x68843000 FastTree.empty FastTree.empty))))
def mt10_61 : FastTree (Nat) := (FastTree.node 1308 0x4a008e000 (FastTree.node 1303 0x200ee000 (FastTree.node 1300 0x1000de000 (FastTree.node 1299 0x4000be000 (FastTree.node 1298 0xfe000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1302 0x60009e000 (FastTree.node 1301 0x30009e000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1306 0x1400ce000 (FastTree.node 1305 0x600ce000 (FastTree.node 1304 0x4200ae000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1307 0xe008e000 FastTree.empty FastTree.empty))) (FastTree.node 1314 0x1020d6000 (FastTree.node 1311 0x68008e000 (FastTree.node 1310 0x38008e000 (FastTree.node 1309 0x1c008e000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1313 0x4020b6000 (FastTree.node 1312 0x20f6000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1317 0x60e6000 (FastTree.node 1316 0x602096000 (FastTree.node 1315 0x302096000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1318 0x240e6000 FastTree.empty FastTree.empty))))
def mt10_62 : FastTree (Nat) := (FastTree.node 1330 0x612086000 (FastTree.node 1325 0x1480c6000 (FastTree.node 1322 0x10a0c6000 (FastTree.node 1321 0xe0c6000 (FastTree.node 1320 0x4240a6000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1324 0x680c6000 (FastTree.node 1323 0x2c0c6000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1328 0x11a086000 (FastTree.node 1327 0x416086000 (FastTree.node 1326 0x1e086000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1329 0x312086000 FastTree.empty FastTree.empty))) (FastTree.node 1336 0x4b0086000 (FastTree.node 1333 0x78086000 (FastTree.node 1332 0x434086000 (FastTree.node 1331 0x3c086000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1335 0xf0086000 (FastTree.node 1334 0x158086000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1339 0x690086000 (FastTree.node 1338 0x390086000 (FastTree.node 1337 0x1d0086000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1340 0x1fa000 FastTree.empty FastTree.empty))))
def mt10_63 : FastTree (Nat) := (FastTree.node 1353 0x68018a000 (FastTree.node 1347 0x601ca000 (FastTree.node 1344 0x60019a000 (FastTree.node 1343 0x30019a000 (FastTree.node 1342 0x1001da000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1346 0x4201aa000 (FastTree.node 1345 0x201ea000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1350 0x4a018a000 (FastTree.node 1349 0xe018a000 (FastTree.node 1348 0x1401ca000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1352 0x38018a000 (FastTree.node 1351 0x1c018a000 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1359 0x1022d2000 (FastTree.node 1356 0x4003b2000 (FastTree.node 1355 0x22f2000 (FastTree.node 1354 0x3f2000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1358 0x1003d2000 (FastTree.node 1357 0x4022b2000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1362 0x302292000 (FastTree.node 1361 0x600392000 (FastTree.node 1360 0x300392000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1363 0x602292000 FastTree.empty FastTree.empty))))
def mt10_64 : FastTree (Nat) := (FastTree.node 1375 0x100bc2000 (FastTree.node 1370 0x4205a2000 (FastTree.node 1367 0x64e2000 (FastTree.node 1366 0x26e2000 (FastTree.node 1365 0x205e2000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1369 0x4007a2000 (FastTree.node 1368 0x244e2000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1373 0x4244a2000 (FastTree.node 1372 0x4064a2000 (FastTree.node 1371 0x4026a2000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1374 0xfc2000 FastTree.empty FastTree.empty))) (FastTree.node 1381 0x6cc2000 (FastTree.node 1378 0x1409c2000 (FastTree.node 1377 0x609c2000 (FastTree.node 1376 0x20dc2000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1380 0x102ac2000 (FastTree.node 1379 0x2ec2000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1384 0x10a8c2000 (FastTree.node 1383 0xe8c2000 (FastTree.node 1382 0x24cc2000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1385 0x2c8c2000 FastTree.empty FastTree.empty))))
def mt10_65 : FastTree (Nat) := (FastTree.node 1397 0xe1182000 (FastTree.node 1392 0x601382000 (FastTree.node 1389 0x401782000 (FastTree.node 1388 0x1f82000 (FastTree.node 1387 0x1488c2000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1391 0x301382000 (FastTree.node 1390 0x101b82000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1395 0x61982000 (FastTree.node 1394 0x421582000 (FastTree.node 1393 0x21d82000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1396 0x141982000 FastTree.empty FastTree.empty))) (FastTree.node 1403 0x403682000 (FastTree.node 1400 0x381182000 (FastTree.node 1399 0x1c1182000 (FastTree.node 1398 0x4a1182000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1402 0x3e82000 (FastTree.node 1401 0x681182000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1406 0x603282000 (FastTree.node 1405 0x303282000 (FastTree.node 1404 0x103a82000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1407 0x7c82000 FastTree.empty FastTree.empty))))
def mt10_66 : FastTree (Nat) := (FastTree.node 1419 0x313082000 (FastTree.node 1414 0x69882000 (FastTree.node 1411 0xf882000 (FastTree.node 1410 0x425482000 (FastTree.node 1409 0x407482000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1413 0x2d882000 (FastTree.node 1412 0x10b882000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1417 0x417082000 (FastTree.node 1416 0x1f082000 (FastTree.node 1415 0x149882000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1418 0x11b082000 FastTree.empty FastTree.empty))) (FastTree.node 1425 0xf1082000 (FastTree.node 1422 0x435082000 (FastTree.node 1421 0x3d082000 (FastTree.node 1420 0x613082000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1424 0x159082000 (FastTree.node 1423 0x79082000 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1428 0x391082000 (FastTree.node 1427 0x1d1082000 (FastTree.node 1426 0x4b1082000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1429 0x691082000 FastTree.empty FastTree.empty))))
def mt10_67 : FastTree (Nat) := (FastTree.node 1252 0x420522800 (FastTree.node 1163 0x11a006100 (FastTree.node 1118 0x149802080 (FastTree.node 1096 0x21d02080 mt10_51 mt10_52) (FastTree.node 1141 0x140007300 mt10_53 mt10_54)) (FastTree.node 1208 0x40001ec00 (FastTree.node 1186 0x2010ba00 mt10_55 mt10_56) (FastTree.node 1230 0x2037800 mt10_57 mt10_58))) (FastTree.node 1341 0x4001ba000 (FastTree.node 1297 0x148843000 (FastTree.node 1275 0x373000 mt10_59 mt10_60) (FastTree.node 1319 0x4060a6000 mt10_61 mt10_62)) (FastTree.node 1386 0x688c2000 (FastTree.node 1364 0x7e2000 mt10_63 mt10_64) (FastTree.node 1408 0x25c82000 mt10_65 mt10_66))))
def mt10Root : FastTree (Nat) := (FastTree.node 715 0x7f0 (FastTree.node 357 0x1003d0001 mt10_16 mt10_33) (FastTree.node 1073 0x420502880 mt10_50 mt10_67))
def rotT10_0 : FastTree (Nat) := (FastTree.node 11 758 (FastTree.node 5 1003 (FastTree.node 2 1002 (FastTree.node 1 869 (FastTree.node 0 1001 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 4 785 (FastTree.node 3 827 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 8 1005 (FastTree.node 7 1004 (FastTree.node 6 870 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 10 743 (FastTree.node 9 757 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 17 828 (FastTree.node 14 1006 (FastTree.node 13 715 (FastTree.node 12 729 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 16 1007 (FastTree.node 15 871 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 20 1009 (FastTree.node 19 1008 (FastTree.node 18 786 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 21 872 FastTree.empty FastTree.empty))))
def rotT10_1 : FastTree (Nat) := (FastTree.node 33 692 (FastTree.node 28 690 (FastTree.node 25 1012 (FastTree.node 24 1011 (FastTree.node 23 1010 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 27 1014 (FastTree.node 26 1013 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 31 675 (FastTree.node 30 691 (FastTree.node 29 680 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 32 670 FastTree.empty FastTree.empty))) (FastTree.node 39 661 (FastTree.node 36 694 (FastTree.node 35 693 (FastTree.node 34 681 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 38 655 (FastTree.node 37 660 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 42 1015 (FastTree.node 41 645 (FastTree.node 40 650 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 43 874 FastTree.empty FastTree.empty))))
def rotT10_2 : FastTree (Nat) := (FastTree.node 56 1020 (FastTree.node 50 1019 (FastTree.node 47 1017 (FastTree.node 46 787 (FastTree.node 45 829 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 49 1018 (FastTree.node 48 875 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 53 760 (FastTree.node 52 744 (FastTree.node 51 759 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 55 716 (FastTree.node 54 730 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 62 830 (FastTree.node 59 877 (FastTree.node 58 876 (FastTree.node 57 1021 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 61 1023 (FastTree.node 60 1022 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 65 789 (FastTree.node 64 831 (FastTree.node 63 788 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 66 1024 FastTree.empty FastTree.empty))))
def rotT10_3 : FastTree (Nat) := (FastTree.node 78 1031 (FastTree.node 73 880 (FastTree.node 70 1028 (FastTree.node 69 1027 (FastTree.node 68 1026 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 72 879 (FastTree.node 71 878 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 76 1029 (FastTree.node 75 882 (FastTree.node 74 881 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 77 1030 FastTree.empty FastTree.empty))) (FastTree.node 84 1037 (FastTree.node 81 1034 (FastTree.node 80 1033 (FastTree.node 79 1032 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 83 1036 (FastTree.node 82 1035 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 87 1040 (FastTree.node 86 1039 (FastTree.node 85 1038 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 88 1041 FastTree.empty FastTree.empty))))
def rotT10_4 : FastTree (Nat) := (FastTree.node 101 596 (FastTree.node 95 619 (FastTree.node 92 618 (FastTree.node 91 607 (FastTree.node 90 617 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 94 599 (FastTree.node 93 603 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 98 621 (FastTree.node 97 620 (FastTree.node 96 608 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 100 593 (FastTree.node 99 595 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 107 604 (FastTree.node 104 622 (FastTree.node 103 589 (FastTree.node 102 591 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 106 623 (FastTree.node 105 609 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 110 625 (FastTree.node 109 624 (FastTree.node 108 600 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 111 610 FastTree.empty FastTree.empty))))
def rotT10_5 : FastTree (Nat) := (FastTree.node 123 581 (FastTree.node 118 579 (FastTree.node 115 628 (FastTree.node 114 627 (FastTree.node 113 626 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 117 630 (FastTree.node 116 629 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 121 573 (FastTree.node 120 580 (FastTree.node 119 575 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 122 571 FastTree.empty FastTree.empty))) (FastTree.node 129 568 (FastTree.node 126 583 (FastTree.node 125 582 (FastTree.node 124 576 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 128 565 (FastTree.node 127 567 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 132 1043 (FastTree.node 131 561 (FastTree.node 130 563 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 133 883 FastTree.empty FastTree.empty))))
def rotT10_6 : FastTree (Nat) := (FastTree.node 145 717 (FastTree.node 140 1047 (FastTree.node 137 1045 (FastTree.node 136 790 (FastTree.node 135 832 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 139 1046 (FastTree.node 138 884 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 143 762 (FastTree.node 142 745 (FastTree.node 141 761 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 144 731 FastTree.empty FastTree.empty))) (FastTree.node 151 1050 (FastTree.node 148 1049 (FastTree.node 147 885 (FastTree.node 146 1048 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 150 791 (FastTree.node 149 833 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 154 887 (FastTree.node 153 886 (FastTree.node 152 1051 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 155 1052 FastTree.empty FastTree.empty))))
def rotT10_7 : FastTree (Nat) := (FastTree.node 167 698 (FastTree.node 162 696 (FastTree.node 159 1056 (FastTree.node 158 1055 (FastTree.node 157 1054 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 161 682 (FastTree.node 160 695 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 165 697 (FastTree.node 164 671 (FastTree.node 163 676 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 166 683 FastTree.empty FastTree.empty))) (FastTree.node 173 646 (FastTree.node 170 656 (FastTree.node 169 662 (FastTree.node 168 699 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 172 651 (FastTree.node 171 663 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 176 888 (FastTree.node 175 1058 (FastTree.node 174 1057 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 177 889 FastTree.empty FastTree.empty))))
def rotT10_8 : FastTree (Nat) := (FastTree.node 190 1065 (FastTree.node 184 1061 (FastTree.node 181 792 (FastTree.node 180 834 (FastTree.node 179 1060 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 183 793 (FastTree.node 182 835 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 187 891 (FastTree.node 186 890 (FastTree.node 185 1062 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 189 1064 (FastTree.node 188 1063 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 196 718 (FastTree.node 193 746 (FastTree.node 192 763 (FastTree.node 191 1066 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 195 732 (FastTree.node 194 764 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 199 766 (FastTree.node 198 747 (FastTree.node 197 765 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 200 733 FastTree.empty FastTree.empty))))
def rotT10_9 : FastTree (Nat) := (FastTree.node 212 1072 (FastTree.node 207 892 (FastTree.node 204 1069 (FastTree.node 203 1068 (FastTree.node 202 1067 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 206 1071 (FastTree.node 205 1070 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 210 895 (FastTree.node 209 894 (FastTree.node 208 893 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 211 896 FastTree.empty FastTree.empty))) (FastTree.node 218 794 (FastTree.node 215 1075 (FastTree.node 214 1074 (FastTree.node 213 1073 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 217 836 (FastTree.node 216 1076 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 221 838 (FastTree.node 220 795 (FastTree.node 219 837 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 222 796 FastTree.empty FastTree.empty))))
def rotT10_10 : FastTree (Nat) := (FastTree.node 235 1085 (FastTree.node 229 1079 (FastTree.node 226 798 (FastTree.node 225 840 (FastTree.node 224 797 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 228 1078 (FastTree.node 227 1077 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 232 1082 (FastTree.node 231 1081 (FastTree.node 230 1080 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 234 1084 (FastTree.node 233 1083 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 241 897 (FastTree.node 238 1088 (FastTree.node 237 1087 (FastTree.node 236 1086 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 240 1090 (FastTree.node 239 1089 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 244 900 (FastTree.node 243 899 (FastTree.node 242 898 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 245 901 FastTree.empty FastTree.empty))))
def rotT10_11 : FastTree (Nat) := (FastTree.node 257 1093 (FastTree.node 252 908 (FastTree.node 249 905 (FastTree.node 248 904 (FastTree.node 247 903 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 251 907 (FastTree.node 250 906 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 255 1091 (FastTree.node 254 910 (FastTree.node 253 909 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 256 1092 FastTree.empty FastTree.empty))) (FastTree.node 263 1099 (FastTree.node 260 1096 (FastTree.node 259 1095 (FastTree.node 258 1094 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 262 1098 (FastTree.node 261 1097 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 266 1102 (FastTree.node 265 1101 (FastTree.node 264 1100 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 267 1103 FastTree.empty FastTree.empty))))
def rotT10_12 : FastTree (Nat) := (FastTree.node 280 1116 (FastTree.node 274 1110 (FastTree.node 271 1107 (FastTree.node 270 1106 (FastTree.node 269 1105 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 273 1109 (FastTree.node 272 1108 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 277 1113 (FastTree.node 276 1112 (FastTree.node 275 1111 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 279 1115 (FastTree.node 278 1114 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 286 1122 (FastTree.node 283 1119 (FastTree.node 282 1118 (FastTree.node 281 1117 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 285 1121 (FastTree.node 284 1120 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 289 1125 (FastTree.node 288 1124 (FastTree.node 287 1123 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 290 1126 FastTree.empty FastTree.empty))))
def rotT10_13 : FastTree (Nat) := (FastTree.node 302 521 (FastTree.node 297 519 (FastTree.node 294 1130 (FastTree.node 293 1129 (FastTree.node 292 1128 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 296 1132 (FastTree.node 295 1131 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 300 500 (FastTree.node 299 520 (FastTree.node 298 505 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 301 495 FastTree.empty FastTree.empty))) (FastTree.node 308 492 (FastTree.node 305 523 (FastTree.node 304 522 (FastTree.node 303 506 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 307 489 (FastTree.node 306 491 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 311 524 (FastTree.node 310 485 (FastTree.node 309 487 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 312 507 FastTree.empty FastTree.empty))))
def rotT10_14 : FastTree (Nat) := (FastTree.node 324 532 (FastTree.node 319 509 (FastTree.node 316 526 (FastTree.node 315 496 (FastTree.node 314 501 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 318 508 (FastTree.node 317 527 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 322 530 (FastTree.node 321 529 (FastTree.node 320 528 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 323 531 FastTree.empty FastTree.empty))) (FastTree.node 330 482 (FastTree.node 327 481 (FastTree.node 326 478 (FastTree.node 325 480 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 329 476 (FastTree.node 328 477 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 333 484 (FastTree.node 332 483 (FastTree.node 331 479 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 334 474 FastTree.empty FastTree.empty))))
def rotT10_15 : FastTree (Nat) := (FastTree.node 346 536 (FastTree.node 341 534 (FastTree.node 338 471 (FastTree.node 337 472 (FastTree.node 336 475 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 340 510 (FastTree.node 339 533 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 344 535 (FastTree.node 343 497 (FastTree.node 342 502 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 345 511 FastTree.empty FastTree.empty))) (FastTree.node 352 486 (FastTree.node 349 490 (FastTree.node 348 493 (FastTree.node 347 537 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 351 488 (FastTree.node 350 494 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 355 512 (FastTree.node 354 539 (FastTree.node 353 538 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 356 513 FastTree.empty FastTree.empty))))
def rotT10_16 : FastTree (Nat) := (FastTree.node 178 1059 (FastTree.node 89 1042 (FastTree.node 44 1016 (FastTree.node 22 873 rotT10_0 rotT10_1) (FastTree.node 67 1025 rotT10_2 rotT10_3)) (FastTree.node 134 1044 (FastTree.node 112 611 rotT10_4 rotT10_5) (FastTree.node 156 1053 rotT10_6 rotT10_7))) (FastTree.node 268 1104 (FastTree.node 223 839 (FastTree.node 201 719 rotT10_8 rotT10_9) (FastTree.node 246 902 rotT10_10 rotT10_11)) (FastTree.node 313 525 (FastTree.node 291 1127 rotT10_12 rotT10_13) (FastTree.node 335 473 rotT10_14 rotT10_15))))
def rotT10_17 : FastTree (Nat) := (FastTree.node 369 515 (FastTree.node 363 542 (FastTree.node 360 498 (FastTree.node 359 503 (FastTree.node 358 541 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 362 499 (FastTree.node 361 504 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 366 545 (FastTree.node 365 544 (FastTree.node 364 543 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 368 514 (FastTree.node 367 546 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 375 549 (FastTree.node 372 518 (FastTree.node 371 517 (FastTree.node 370 516 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 374 548 (FastTree.node 373 547 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 378 552 (FastTree.node 377 551 (FastTree.node 376 550 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 379 553 FastTree.empty FastTree.empty))))
def rotT10_18 : FastTree (Nat) := (FastTree.node 391 448 (FastTree.node 386 560 (FastTree.node 383 557 (FastTree.node 382 556 (FastTree.node 381 555 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 385 559 (FastTree.node 384 558 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 389 458 (FastTree.node 388 452 (FastTree.node 387 457 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 390 450 FastTree.empty FastTree.empty))) (FastTree.node 397 445 (FastTree.node 394 460 (FastTree.node 393 453 (FastTree.node 392 459 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 396 446 (FastTree.node 395 461 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 400 443 (FastTree.node 399 444 (FastTree.node 398 447 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 401 462 FastTree.empty FastTree.empty))))
def rotT10_19 : FastTree (Nat) := (FastTree.node 414 470 (FastTree.node 408 455 (FastTree.node 405 449 (FastTree.node 404 451 (FastTree.node 403 463 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 407 465 (FastTree.node 406 464 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 411 467 (FastTree.node 410 466 (FastTree.node 409 456 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 413 469 (FastTree.node 412 468 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 420 440 (FastTree.node 417 439 (FastTree.node 416 436 (FastTree.node 415 438 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 419 434 (FastTree.node 418 435 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 423 442 (FastTree.node 422 441 (FastTree.node 421 437 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 424 432 FastTree.empty FastTree.empty))))
def rotT10_20 : FastTree (Nat) := (FastTree.node 436 1136 (FastTree.node 431 1134 (FastTree.node 428 429 (FastTree.node 427 430 (FastTree.node 426 433 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 430 911 (FastTree.node 429 1133 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 434 1135 (FastTree.node 433 799 (FastTree.node 432 841 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 435 912 FastTree.empty FastTree.empty))) (FastTree.node 442 720 (FastTree.node 439 748 (FastTree.node 438 767 (FastTree.node 437 1137 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 441 734 (FastTree.node 440 768 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 445 1139 (FastTree.node 444 913 (FastTree.node 443 1138 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 446 842 FastTree.empty FastTree.empty))))
def rotT10_21 : FastTree (Nat) := (FastTree.node 459 701 (FastTree.node 453 1143 (FastTree.node 450 914 (FastTree.node 449 1141 (FastTree.node 448 1140 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 452 1142 (FastTree.node 451 915 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 456 1146 (FastTree.node 455 1145 (FastTree.node 454 1144 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 458 684 (FastTree.node 457 700 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 465 704 (FastTree.node 462 702 (FastTree.node 461 672 (FastTree.node 460 677 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 464 703 (FastTree.node 463 685 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 468 665 (FastTree.node 467 657 (FastTree.node 466 664 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 469 652 FastTree.empty FastTree.empty))))
def rotT10_22 : FastTree (Nat) := (FastTree.node 481 749 (FastTree.node 476 1149 (FastTree.node 473 1148 (FastTree.node 472 916 (FastTree.node 471 1147 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 475 801 (FastTree.node 474 843 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 479 1151 (FastTree.node 478 1150 (FastTree.node 477 917 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 480 769 FastTree.empty FastTree.empty))) (FastTree.node 487 918 (FastTree.node 484 721 (FastTree.node 483 735 (FastTree.node 482 770 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 486 1153 (FastTree.node 485 1152 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 490 1155 (FastTree.node 489 1154 (FastTree.node 488 919 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 491 844 FastTree.empty FastTree.empty))))
def rotT10_23 : FastTree (Nat) := (FastTree.node 503 923 (FastTree.node 498 1159 (FastTree.node 495 1156 (FastTree.node 494 803 (FastTree.node 493 845 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 497 1158 (FastTree.node 496 1157 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 501 921 (FastTree.node 500 920 (FastTree.node 499 1160 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 502 922 FastTree.empty FastTree.empty))) (FastTree.node 509 1165 (FastTree.node 506 1162 (FastTree.node 505 1161 (FastTree.node 504 924 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 508 1164 (FastTree.node 507 1163 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 512 1168 (FastTree.node 511 1167 (FastTree.node 510 1166 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 513 1169 FastTree.empty FastTree.empty))))
def rotT10_24 : FastTree (Nat) := (FastTree.node 525 613 (FastTree.node 520 612 (FastTree.node 517 1173 (FastTree.node 516 1172 (FastTree.node 515 1171 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 519 631 (FastTree.node 518 1174 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 523 601 (FastTree.node 522 605 (FastTree.node 521 632 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 524 633 FastTree.empty FastTree.empty))) (FastTree.node 531 592 (FastTree.node 528 597 (FastTree.node 527 635 (FastTree.node 526 634 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 530 598 (FastTree.node 529 594 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 534 614 (FastTree.node 533 636 (FastTree.node 532 590 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 535 637 FastTree.empty FastTree.empty))))
def rotT10_25 : FastTree (Nat) := (FastTree.node 548 577 (FastTree.node 542 640 (FastTree.node 539 639 (FastTree.node 538 638 (FastTree.node 537 602 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 541 616 (FastTree.node 540 615 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 545 643 (FastTree.node 544 642 (FastTree.node 543 641 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 547 584 (FastTree.node 546 644 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 554 587 (FastTree.node 551 572 (FastTree.node 550 574 (FastTree.node 549 585 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 553 578 (FastTree.node 552 586 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 557 566 (FastTree.node 556 569 (FastTree.node 555 588 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 558 570 FastTree.empty FastTree.empty))))
def rotT10_26 : FastTree (Nat) := (FastTree.node 570 805 (FastTree.node 565 1177 (FastTree.node 562 1176 (FastTree.node 561 1175 (FastTree.node 560 562 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 564 926 (FastTree.node 563 925 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 568 804 (FastTree.node 567 846 (FastTree.node 566 1178 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 569 847 FastTree.empty FastTree.empty))) (FastTree.node 576 1182 (FastTree.node 573 927 (FastTree.node 572 1180 (FastTree.node 571 1179 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 575 1181 (FastTree.node 574 928 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 579 771 (FastTree.node 578 1184 (FastTree.node 577 1183 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 580 750 FastTree.empty FastTree.empty))))
def rotT10_27 : FastTree (Nat) := (FastTree.node 593 1187 (FastTree.node 587 737 (FastTree.node 584 773 (FastTree.node 583 722 (FastTree.node 582 736 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 586 774 (FastTree.node 585 751 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 590 1186 (FastTree.node 589 1185 (FastTree.node 588 723 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 592 930 (FastTree.node 591 929 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 599 1189 (FastTree.node 596 806 (FastTree.node 595 848 (FastTree.node 594 1188 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 598 807 (FastTree.node 597 849 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 602 1192 (FastTree.node 601 1191 (FastTree.node 600 1190 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 603 931 FastTree.empty FastTree.empty))))
def rotT10_28 : FastTree (Nat) := (FastTree.node 615 1201 (FastTree.node 610 1196 (FastTree.node 607 1193 (FastTree.node 606 934 (FastTree.node 605 933 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 609 1195 (FastTree.node 608 1194 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 613 1199 (FastTree.node 612 1198 (FastTree.node 611 1197 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 614 1200 FastTree.empty FastTree.empty))) (FastTree.node 621 673 (FastTree.node 618 686 (FastTree.node 617 705 (FastTree.node 616 1202 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 620 678 (FastTree.node 619 706 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 624 708 (FastTree.node 623 687 (FastTree.node 622 707 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 625 709 FastTree.empty FastTree.empty))))
def rotT10_29 : FastTree (Nat) := (FastTree.node 638 713 (FastTree.node 632 688 (FastTree.node 629 653 (FastTree.node 628 667 (FastTree.node 627 658 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 631 710 (FastTree.node 630 648 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 635 674 (FastTree.node 634 679 (FastTree.node 633 711 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 637 689 (FastTree.node 636 712 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 644 649 (FastTree.node 641 659 (FastTree.node 640 668 (FastTree.node 639 714 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 643 654 (FastTree.node 642 669 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 647 1205 (FastTree.node 646 1204 (FastTree.node 645 1203 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 648 1206 FastTree.empty FastTree.empty))))
def rotT10_30 : FastTree (Nat) := (FastTree.node 660 850 (FastTree.node 655 1208 (FastTree.node 652 937 (FastTree.node 651 936 (FastTree.node 650 935 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 654 939 (FastTree.node 653 938 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 658 1211 (FastTree.node 657 1210 (FastTree.node 656 1209 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 659 1212 FastTree.empty FastTree.empty))) (FastTree.node 666 853 (FastTree.node 663 809 (FastTree.node 662 851 (FastTree.node 661 808 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 665 810 (FastTree.node 664 852 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 669 812 (FastTree.node 668 854 (FastTree.node 667 811 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 670 1213 FastTree.empty FastTree.empty))))
def rotT10_31 : FastTree (Nat) := (FastTree.node 682 1220 (FastTree.node 677 942 (FastTree.node 674 1217 (FastTree.node 673 1216 (FastTree.node 672 1215 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 676 941 (FastTree.node 675 940 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 680 1218 (FastTree.node 679 944 (FastTree.node 678 943 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 681 1219 FastTree.empty FastTree.empty))) (FastTree.node 688 1226 (FastTree.node 685 1223 (FastTree.node 684 1222 (FastTree.node 683 1221 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 687 1225 (FastTree.node 686 1224 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 691 752 (FastTree.node 690 775 (FastTree.node 689 1227 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 692 776 FastTree.empty FastTree.empty))))
def rotT10_32 : FastTree (Nat) := (FastTree.node 704 726 (FastTree.node 699 725 (FastTree.node 696 753 (FastTree.node 695 777 (FastTree.node 694 724 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 698 739 (FastTree.node 697 778 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 702 780 (FastTree.node 701 754 (FastTree.node 700 779 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 703 740 FastTree.empty FastTree.empty))) (FastTree.node 710 783 (FastTree.node 707 782 (FastTree.node 706 755 (FastTree.node 705 781 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 709 727 (FastTree.node 708 741 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 713 742 (FastTree.node 712 784 (FastTree.node 711 756 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 714 728 FastTree.empty FastTree.empty))))
def rotT10_33 : FastTree (Nat) := (FastTree.node 536 606 (FastTree.node 447 800 (FastTree.node 402 454 (FastTree.node 380 554 rotT10_17 rotT10_18) (FastTree.node 425 431 rotT10_19 rotT10_20)) (FastTree.node 492 802 (FastTree.node 470 647 rotT10_21 rotT10_22) (FastTree.node 514 1170 rotT10_23 rotT10_24))) (FastTree.node 626 666 (FastTree.node 581 772 (FastTree.node 559 564 rotT10_25 rotT10_26) (FastTree.node 604 932 rotT10_27 rotT10_28)) (FastTree.node 671 1214 (FastTree.node 649 1207 rotT10_29 rotT10_30) (FastTree.node 693 738 rotT10_31 rotT10_32))))
def rotT10_34 : FastTree (Nat) := (FastTree.node 727 1240 (FastTree.node 721 1234 (FastTree.node 718 1231 (FastTree.node 717 1230 (FastTree.node 716 1229 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 720 1233 (FastTree.node 719 1232 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 724 1237 (FastTree.node 723 1236 (FastTree.node 722 1235 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 726 1239 (FastTree.node 725 1238 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 733 949 (FastTree.node 730 946 (FastTree.node 729 945 (FastTree.node 728 1241 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 732 948 (FastTree.node 731 947 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 736 952 (FastTree.node 735 951 (FastTree.node 734 950 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 737 953 FastTree.empty FastTree.empty))))
def rotT10_35 : FastTree (Nat) := (FastTree.node 749 1248 (FastTree.node 744 1243 (FastTree.node 741 957 (FastTree.node 740 956 (FastTree.node 739 955 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 743 1242 (FastTree.node 742 958 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 747 1246 (FastTree.node 746 1245 (FastTree.node 745 1244 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 748 1247 FastTree.empty FastTree.empty))) (FastTree.node 755 1254 (FastTree.node 752 1251 (FastTree.node 751 1250 (FastTree.node 750 1249 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 754 1253 (FastTree.node 753 1252 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 758 813 (FastTree.node 757 855 (FastTree.node 756 1255 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 759 856 FastTree.empty FastTree.empty))))
def rotT10_36 : FastTree (Nat) := (FastTree.node 772 820 (FastTree.node 766 817 (FastTree.node 763 858 (FastTree.node 762 815 (FastTree.node 761 857 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 765 859 (FastTree.node 764 816 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 769 861 (FastTree.node 768 818 (FastTree.node 767 860 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 771 862 (FastTree.node 770 819 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 778 823 (FastTree.node 775 864 (FastTree.node 774 821 (FastTree.node 773 863 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 777 865 (FastTree.node 776 822 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 781 867 (FastTree.node 780 824 (FastTree.node 779 866 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 782 825 FastTree.empty FastTree.empty))))
def rotT10_37 : FastTree (Nat) := (FastTree.node 794 1265 (FastTree.node 789 1260 (FastTree.node 786 1257 (FastTree.node 785 1256 (FastTree.node 784 826 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 788 1259 (FastTree.node 787 1258 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 792 1263 (FastTree.node 791 1262 (FastTree.node 790 1261 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 793 1264 FastTree.empty FastTree.empty))) (FastTree.node 800 1271 (FastTree.node 797 1268 (FastTree.node 796 1267 (FastTree.node 795 1266 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 799 1270 (FastTree.node 798 1269 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 803 1274 (FastTree.node 802 1273 (FastTree.node 801 1272 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 804 1275 FastTree.empty FastTree.empty))))
def rotT10_38 : FastTree (Nat) := (FastTree.node 817 1288 (FastTree.node 811 1282 (FastTree.node 808 1279 (FastTree.node 807 1278 (FastTree.node 806 1277 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 810 1281 (FastTree.node 809 1280 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 814 1285 (FastTree.node 813 1284 (FastTree.node 812 1283 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 816 1287 (FastTree.node 815 1286 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 823 1294 (FastTree.node 820 1291 (FastTree.node 819 1290 (FastTree.node 818 1289 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 822 1293 (FastTree.node 821 1292 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 826 1297 (FastTree.node 825 1296 (FastTree.node 824 1295 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 827 959 FastTree.empty FastTree.empty))))
def rotT10_39 : FastTree (Nat) := (FastTree.node 839 971 (FastTree.node 834 966 (FastTree.node 831 963 (FastTree.node 830 962 (FastTree.node 829 961 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 833 965 (FastTree.node 832 964 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 837 969 (FastTree.node 836 968 (FastTree.node 835 967 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 838 970 FastTree.empty FastTree.empty))) (FastTree.node 845 977 (FastTree.node 842 974 (FastTree.node 841 973 (FastTree.node 840 972 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 844 976 (FastTree.node 843 975 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 848 980 (FastTree.node 847 979 (FastTree.node 846 978 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 849 981 FastTree.empty FastTree.empty))))
def rotT10_40 : FastTree (Nat) := (FastTree.node 861 993 (FastTree.node 856 988 (FastTree.node 853 985 (FastTree.node 852 984 (FastTree.node 851 983 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 855 987 (FastTree.node 854 986 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 859 991 (FastTree.node 858 990 (FastTree.node 857 989 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 860 992 FastTree.empty FastTree.empty))) (FastTree.node 867 999 (FastTree.node 864 996 (FastTree.node 863 995 (FastTree.node 862 994 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 866 998 (FastTree.node 865 997 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 870 1299 (FastTree.node 869 1298 (FastTree.node 868 1000 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 871 1300 FastTree.empty FastTree.empty))))
def rotT10_41 : FastTree (Nat) := (FastTree.node 883 1312 (FastTree.node 878 1307 (FastTree.node 875 1304 (FastTree.node 874 1303 (FastTree.node 873 1302 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 877 1306 (FastTree.node 876 1305 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 881 1310 (FastTree.node 880 1309 (FastTree.node 879 1308 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 882 1311 FastTree.empty FastTree.empty))) (FastTree.node 889 1318 (FastTree.node 886 1315 (FastTree.node 885 1314 (FastTree.node 884 1313 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 888 1317 (FastTree.node 887 1316 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 892 1321 (FastTree.node 891 1320 (FastTree.node 890 1319 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 893 1322 FastTree.empty FastTree.empty))))
def rotT10_42 : FastTree (Nat) := (FastTree.node 906 1335 (FastTree.node 900 1329 (FastTree.node 897 1326 (FastTree.node 896 1325 (FastTree.node 895 1324 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 899 1328 (FastTree.node 898 1327 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 903 1332 (FastTree.node 902 1331 (FastTree.node 901 1330 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 905 1334 (FastTree.node 904 1333 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 912 1341 (FastTree.node 909 1338 (FastTree.node 908 1337 (FastTree.node 907 1336 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 911 1340 (FastTree.node 910 1339 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 915 1344 (FastTree.node 914 1343 (FastTree.node 913 1342 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 916 1345 FastTree.empty FastTree.empty))))
def rotT10_43 : FastTree (Nat) := (FastTree.node 928 1357 (FastTree.node 923 1352 (FastTree.node 920 1349 (FastTree.node 919 1348 (FastTree.node 918 1347 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 922 1351 (FastTree.node 921 1350 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 926 1355 (FastTree.node 925 1354 (FastTree.node 924 1353 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 927 1356 FastTree.empty FastTree.empty))) (FastTree.node 934 1363 (FastTree.node 931 1360 (FastTree.node 930 1359 (FastTree.node 929 1358 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 933 1362 (FastTree.node 932 1361 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 937 1366 (FastTree.node 936 1365 (FastTree.node 935 1364 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 938 1367 FastTree.empty FastTree.empty))))
def rotT10_44 : FastTree (Nat) := (FastTree.node 951 1380 (FastTree.node 945 1374 (FastTree.node 942 1371 (FastTree.node 941 1370 (FastTree.node 940 1369 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 944 1373 (FastTree.node 943 1372 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 948 1377 (FastTree.node 947 1376 (FastTree.node 946 1375 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 950 1379 (FastTree.node 949 1378 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 957 1386 (FastTree.node 954 1383 (FastTree.node 953 1382 (FastTree.node 952 1381 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 956 1385 (FastTree.node 955 1384 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 960 1389 (FastTree.node 959 1388 (FastTree.node 958 1387 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 961 1390 FastTree.empty FastTree.empty))))
def rotT10_45 : FastTree (Nat) := (FastTree.node 973 1402 (FastTree.node 968 1397 (FastTree.node 965 1394 (FastTree.node 964 1393 (FastTree.node 963 1392 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 967 1396 (FastTree.node 966 1395 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 971 1400 (FastTree.node 970 1399 (FastTree.node 969 1398 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 972 1401 FastTree.empty FastTree.empty))) (FastTree.node 979 1408 (FastTree.node 976 1405 (FastTree.node 975 1404 (FastTree.node 974 1403 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 978 1407 (FastTree.node 977 1406 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 982 1411 (FastTree.node 981 1410 (FastTree.node 980 1409 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 983 1412 FastTree.empty FastTree.empty))))
def rotT10_46 : FastTree (Nat) := (FastTree.node 996 1425 (FastTree.node 990 1419 (FastTree.node 987 1416 (FastTree.node 986 1415 (FastTree.node 985 1414 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 989 1418 (FastTree.node 988 1417 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 993 1422 (FastTree.node 992 1421 (FastTree.node 991 1420 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 995 1424 (FastTree.node 994 1423 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1002 255 (FastTree.node 999 1428 (FastTree.node 998 1427 (FastTree.node 997 1426 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1001 297 (FastTree.node 1000 1429 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1005 227 (FastTree.node 1004 241 (FastTree.node 1003 298 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1006 299 FastTree.empty FastTree.empty))))
def rotT10_47 : FastTree (Nat) := (FastTree.node 1018 242 (FastTree.node 1013 207 (FastTree.node 1010 217 (FastTree.node 1009 301 (FastTree.node 1008 300 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1012 218 (FastTree.node 1011 212 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1016 257 (FastTree.node 1015 302 (FastTree.node 1014 202 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1017 303 FastTree.empty FastTree.empty))) (FastTree.node 1024 306 (FastTree.node 1021 305 (FastTree.node 1020 304 (FastTree.node 1019 228 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1023 259 (FastTree.node 1022 258 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1027 309 (FastTree.node 1026 308 (FastTree.node 1025 307 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1028 310 FastTree.empty FastTree.empty))))
def rotT10_48 : FastTree (Nat) := (FastTree.node 1040 181 (FastTree.node 1035 189 (FastTree.node 1032 186 (FastTree.node 1031 193 (FastTree.node 1030 188 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1034 194 (FastTree.node 1033 184 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1038 180 (FastTree.node 1037 196 (FastTree.node 1036 195 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1039 178 FastTree.empty FastTree.empty))) (FastTree.node 1046 243 (FastTree.node 1043 311 (FastTree.node 1042 174 (FastTree.node 1041 176 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1045 312 (FastTree.node 1044 260 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1049 261 (FastTree.node 1048 313 (FastTree.node 1047 229 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1050 314 FastTree.empty FastTree.empty))))
def rotT10_49 : FastTree (Nat) := (FastTree.node 1062 319 (FastTree.node 1057 316 (FastTree.node 1054 220 (FastTree.node 1053 213 (FastTree.node 1052 219 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1056 203 (FastTree.node 1055 208 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1060 263 (FastTree.node 1059 262 (FastTree.node 1058 317 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1061 318 FastTree.empty FastTree.empty))) (FastTree.node 1068 321 (FastTree.node 1065 245 (FastTree.node 1064 230 (FastTree.node 1063 244 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1067 320 (FastTree.node 1066 231 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1071 324 (FastTree.node 1070 323 (FastTree.node 1069 322 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1072 264 FastTree.empty FastTree.empty))))
def rotT10_50 : FastTree (Nat) := (FastTree.node 894 1323 (FastTree.node 805 1276 (FastTree.node 760 814 (FastTree.node 738 954 rotT10_34 rotT10_35) (FastTree.node 783 868 rotT10_36 rotT10_37)) (FastTree.node 850 982 (FastTree.node 828 960 rotT10_38 rotT10_39) (FastTree.node 872 1301 rotT10_40 rotT10_41))) (FastTree.node 984 1413 (FastTree.node 939 1368 (FastTree.node 917 1346 rotT10_42 rotT10_43) (FastTree.node 962 1391 rotT10_44 rotT10_45)) (FastTree.node 1029 192 (FastTree.node 1007 256 rotT10_46 rotT10_47) (FastTree.node 1051 315 rotT10_48 rotT10_49))))
def rotT10_51 : FastTree (Nat) := (FastTree.node 1085 333 (FastTree.node 1079 327 (FastTree.node 1076 268 (FastTree.node 1075 267 (FastTree.node 1074 266 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1078 326 (FastTree.node 1077 325 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1082 330 (FastTree.node 1081 329 (FastTree.node 1080 328 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1084 332 (FastTree.node 1083 331 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1091 160 (FastTree.node 1088 336 (FastTree.node 1087 335 (FastTree.node 1086 334 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1090 338 (FastTree.node 1089 337 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1094 153 (FastTree.node 1093 161 (FastTree.node 1092 155 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1095 151 FastTree.empty FastTree.empty))))
def rotT10_52 : FastTree (Nat) := (FastTree.node 1107 166 (FastTree.node 1102 150 (FastTree.node 1099 164 (FastTree.node 1098 163 (FastTree.node 1097 156 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1101 148 (FastTree.node 1100 149 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1105 165 (FastTree.node 1104 146 (FastTree.node 1103 147 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1106 157 FastTree.empty FastTree.empty))) (FastTree.node 1113 159 (FastTree.node 1110 167 (FastTree.node 1109 152 (FastTree.node 1108 154 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1112 158 (FastTree.node 1111 168 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1116 171 (FastTree.node 1115 170 (FastTree.node 1114 169 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1117 172 FastTree.empty FastTree.empty))))
def rotT10_53 : FastTree (Nat) := (FastTree.node 1130 136 (FastTree.node 1124 143 (FastTree.node 1121 142 (FastTree.node 1120 139 (FastTree.node 1119 141 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1123 137 (FastTree.node 1122 138 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1127 145 (FastTree.node 1126 144 (FastTree.node 1125 140 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1129 134 (FastTree.node 1128 135 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1136 246 (FastTree.node 1133 339 (FastTree.node 1132 132 (FastTree.node 1131 133 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1135 340 (FastTree.node 1134 269 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1139 270 (FastTree.node 1138 341 (FastTree.node 1137 232 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1140 342 FastTree.empty FastTree.empty))))
def rotT10_54 : FastTree (Nat) := (FastTree.node 1152 346 (FastTree.node 1147 344 (FastTree.node 1144 222 (FastTree.node 1143 214 (FastTree.node 1142 221 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1146 204 (FastTree.node 1145 209 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1150 247 (FastTree.node 1149 345 (FastTree.node 1148 271 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1151 233 FastTree.empty FastTree.empty))) (FastTree.node 1158 350 (FastTree.node 1155 273 (FastTree.node 1154 272 (FastTree.node 1153 347 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1157 349 (FastTree.node 1156 348 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1161 197 (FastTree.node 1160 352 (FastTree.node 1159 351 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1162 190 FastTree.empty FastTree.empty))))
def rotT10_55 : FastTree (Nat) := (FastTree.node 1175 353 (FastTree.node 1169 201 (FastTree.node 1166 199 (FastTree.node 1165 185 (FastTree.node 1164 187 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1168 200 (FastTree.node 1167 191 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1172 183 (FastTree.node 1171 179 (FastTree.node 1170 182 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1174 175 (FastTree.node 1173 177 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1181 248 (FastTree.node 1178 275 (FastTree.node 1177 274 (FastTree.node 1176 354 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1180 356 (FastTree.node 1179 355 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1184 235 (FastTree.node 1183 249 (FastTree.node 1182 234 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1185 357 FastTree.empty FastTree.empty))))
def rotT10_56 : FastTree (Nat) := (FastTree.node 1197 205 (FastTree.node 1192 362 (FastTree.node 1189 359 (FastTree.node 1188 277 (FastTree.node 1187 276 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1191 361 (FastTree.node 1190 360 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1195 224 (FastTree.node 1194 215 (FastTree.node 1193 223 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1196 210 FastTree.empty FastTree.empty))) (FastTree.node 1203 363 (FastTree.node 1200 226 (FastTree.node 1199 216 (FastTree.node 1198 225 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1202 206 (FastTree.node 1201 211 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1206 366 (FastTree.node 1205 365 (FastTree.node 1204 364 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1207 367 FastTree.empty FastTree.empty))))
def rotT10_57 : FastTree (Nat) := (FastTree.node 1219 236 (FastTree.node 1214 369 (FastTree.node 1211 281 (FastTree.node 1210 280 (FastTree.node 1209 279 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1213 368 (FastTree.node 1212 282 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1217 372 (FastTree.node 1216 371 (FastTree.node 1215 370 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1218 250 FastTree.empty FastTree.empty))) (FastTree.node 1225 239 (FastTree.node 1222 252 (FastTree.node 1221 237 (FastTree.node 1220 251 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1224 253 (FastTree.node 1223 238 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1228 373 (FastTree.node 1227 240 (FastTree.node 1226 254 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1229 374 FastTree.empty FastTree.empty))))
def rotT10_58 : FastTree (Nat) := (FastTree.node 1241 386 (FastTree.node 1236 381 (FastTree.node 1233 378 (FastTree.node 1232 377 (FastTree.node 1231 376 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1235 380 (FastTree.node 1234 379 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1239 384 (FastTree.node 1238 383 (FastTree.node 1237 382 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1240 385 FastTree.empty FastTree.empty))) (FastTree.node 1247 288 (FastTree.node 1244 285 (FastTree.node 1243 284 (FastTree.node 1242 283 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1246 287 (FastTree.node 1245 286 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1250 291 (FastTree.node 1249 290 (FastTree.node 1248 289 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1251 292 FastTree.empty FastTree.empty))))
def rotT10_59 : FastTree (Nat) := (FastTree.node 1264 395 (FastTree.node 1258 389 (FastTree.node 1255 296 (FastTree.node 1254 295 (FastTree.node 1253 294 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1257 388 (FastTree.node 1256 387 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1261 392 (FastTree.node 1260 391 (FastTree.node 1259 390 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1263 394 (FastTree.node 1262 393 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1270 401 (FastTree.node 1267 398 (FastTree.node 1266 397 (FastTree.node 1265 396 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1269 400 (FastTree.node 1268 399 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1273 404 (FastTree.node 1272 403 (FastTree.node 1271 402 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1274 405 FastTree.empty FastTree.empty))))
def rotT10_60 : FastTree (Nat) := (FastTree.node 1286 417 (FastTree.node 1281 412 (FastTree.node 1278 409 (FastTree.node 1277 408 (FastTree.node 1276 407 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1280 411 (FastTree.node 1279 410 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1284 415 (FastTree.node 1283 414 (FastTree.node 1282 413 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1285 416 FastTree.empty FastTree.empty))) (FastTree.node 1292 423 (FastTree.node 1289 420 (FastTree.node 1288 419 (FastTree.node 1287 418 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1291 422 (FastTree.node 1290 421 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1295 426 (FastTree.node 1294 425 (FastTree.node 1293 424 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1296 427 FastTree.empty FastTree.empty))))
def rotT10_61 : FastTree (Nat) := (FastTree.node 1308 60 (FastTree.node 1303 92 (FastTree.node 1300 91 (FastTree.node 1299 76 (FastTree.node 1298 90 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1302 66 (FastTree.node 1301 71 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1306 94 (FastTree.node 1305 93 (FastTree.node 1304 77 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1307 62 FastTree.empty FastTree.empty))) (FastTree.node 1314 96 (FastTree.node 1311 56 (FastTree.node 1310 58 (FastTree.node 1309 63 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1313 78 (FastTree.node 1312 95 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1317 97 (FastTree.node 1316 67 (FastTree.node 1315 72 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1318 98 FastTree.empty FastTree.empty))))
def rotT10_62 : FastTree (Nat) := (FastTree.node 1330 47 (FastTree.node 1325 103 (FastTree.node 1322 100 (FastTree.node 1321 99 (FastTree.node 1320 80 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1324 102 (FastTree.node 1323 101 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1328 52 (FastTree.node 1327 49 (FastTree.node 1326 51 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1329 48 FastTree.empty FastTree.empty))) (FastTree.node 1336 44 (FastTree.node 1333 54 (FastTree.node 1332 50 (FastTree.node 1331 53 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1335 45 (FastTree.node 1334 55 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1339 42 (FastTree.node 1338 43 (FastTree.node 1337 46 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1340 104 FastTree.empty FastTree.empty))))
def rotT10_63 : FastTree (Nat) := (FastTree.node 1353 57 (FastTree.node 1347 107 (FastTree.node 1344 68 (FastTree.node 1343 73 (FastTree.node 1342 105 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1346 82 (FastTree.node 1345 106 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1350 61 (FastTree.node 1349 64 (FastTree.node 1348 108 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1352 59 (FastTree.node 1351 65 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1359 112 (FastTree.node 1356 83 (FastTree.node 1355 110 (FastTree.node 1354 109 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1358 111 (FastTree.node 1357 84 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1362 75 (FastTree.node 1361 69 (FastTree.node 1360 74 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1363 70 FastTree.empty FastTree.empty))))
def rotT10_64 : FastTree (Nat) := (FastTree.node 1375 119 (FastTree.node 1370 86 (FastTree.node 1367 116 (FastTree.node 1366 115 (FastTree.node 1365 114 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1369 85 (FastTree.node 1368 117 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1373 89 (FastTree.node 1372 88 (FastTree.node 1371 87 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1374 118 FastTree.empty FastTree.empty))) (FastTree.node 1381 125 (FastTree.node 1378 122 (FastTree.node 1377 121 (FastTree.node 1376 120 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1380 124 (FastTree.node 1379 123 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1384 128 (FastTree.node 1383 127 (FastTree.node 1382 126 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1385 129 FastTree.empty FastTree.empty))))
def rotT10_65 : FastTree (Nat) := (FastTree.node 1397 17 (FastTree.node 1392 19 (FastTree.node 1389 23 (FastTree.node 1388 28 (FastTree.node 1387 131 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1391 21 (FastTree.node 1390 29 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1395 31 (FastTree.node 1394 24 (FastTree.node 1393 30 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1396 32 FastTree.empty FastTree.empty))) (FastTree.node 1403 25 (FastTree.node 1400 15 (FastTree.node 1399 18 (FastTree.node 1398 16 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1402 33 (FastTree.node 1401 14 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1406 20 (FastTree.node 1405 22 (FastTree.node 1404 34 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1407 35 FastTree.empty FastTree.empty))))
def rotT10_66 : FastTree (Nat) := (FastTree.node 1419 6 (FastTree.node 1414 40 (FastTree.node 1411 37 (FastTree.node 1410 27 (FastTree.node 1409 26 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1413 39 (FastTree.node 1412 38 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1417 7 (FastTree.node 1416 9 (FastTree.node 1415 41 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1418 10 FastTree.empty FastTree.empty))) (FastTree.node 1425 3 (FastTree.node 1422 8 (FastTree.node 1421 11 (FastTree.node 1420 5 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1424 13 (FastTree.node 1423 12 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1428 1 (FastTree.node 1427 4 (FastTree.node 1426 2 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1429 0 FastTree.empty FastTree.empty))))
def rotT10_67 : FastTree (Nat) := (FastTree.node 1252 293 (FastTree.node 1163 198 (FastTree.node 1118 173 (FastTree.node 1096 162 rotT10_51 rotT10_52) (FastTree.node 1141 343 rotT10_53 rotT10_54)) (FastTree.node 1208 278 (FastTree.node 1186 358 rotT10_55 rotT10_56) (FastTree.node 1230 375 rotT10_57 rotT10_58))) (FastTree.node 1341 81 (FastTree.node 1297 428 (FastTree.node 1275 406 rotT10_59 rotT10_60) (FastTree.node 1319 79 rotT10_61 rotT10_62)) (FastTree.node 1386 130 (FastTree.node 1364 113 rotT10_63 rotT10_64) (FastTree.node 1408 36 rotT10_65 rotT10_66))))
def rotT10Root : FastTree (Nat) := (FastTree.node 715 1228 (FastTree.node 357 540 rotT10_16 rotT10_33) (FastTree.node 1073 265 rotT10_50 rotT10_67))
def reflT10_0 : FastTree (Nat) := (FastTree.node 11 630 (FastTree.node 5 1339 (FastTree.node 2 1132 (FastTree.node 1 428 (FastTree.node 0 1429 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 4 131 (FastTree.node 3 560 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 8 1042 (FastTree.node 7 1174 (FastTree.node 6 338 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 10 173 (FastTree.node 9 644 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 17 532 (FastTree.node 14 1401 (FastTree.node 13 41 (FastTree.node 12 470 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 16 1104 (FastTree.node 15 400 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 20 1311 (FastTree.node 19 1353 (FastTree.node 18 103 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 21 352 FastTree.empty FastTree.empty))))
def reflT10_1 : FastTree (Nat) := (FastTree.node 33 709 (FastTree.node 28 714 (FastTree.node 25 1197 (FastTree.node 24 1056 (FastTree.node 23 1202 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 27 1014 (FastTree.node 26 1146 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 31 484 (FastTree.node 30 699 (FastTree.node 29 201 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 32 55 FastTree.empty FastTree.empty))) (FastTree.node 39 583 (FastTree.node 36 694 (FastTree.node 35 704 (FastTree.node 34 196 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 38 145 (FastTree.node 37 588 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 42 1420 (FastTree.node 41 13 (FastTree.node 40 442 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 43 419 FastTree.empty FastTree.empty))))
def reflT10_2 : FastTree (Nat) := (FastTree.node 56 1406 (FastTree.node 50 1033 (FastTree.node 47 1330 (FastTree.node 46 122 (FastTree.node 45 551 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 49 1165 (FastTree.node 48 329 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 53 621 (FastTree.node 52 164 (FastTree.node 51 635 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 55 32 (FastTree.node 54 461 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 62 537 (FastTree.node 59 391 (FastTree.node 58 405 (FastTree.node 57 1392 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 61 1095 (FastTree.node 60 1109 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 65 94 (FastTree.node 64 523 (FastTree.node 63 108 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 66 1363 FastTree.empty FastTree.empty))))
def reflT10_3 : FastTree (Nat) := (FastTree.node 78 1221 (FastTree.node 73 360 (FastTree.node 70 1302 (FastTree.node 69 1344 (FastTree.node 68 1361 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 72 315 (FastTree.node 71 362 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 76 1227 (FastTree.node 75 301 (FastTree.node 74 343 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 77 1066 FastTree.empty FastTree.empty))) (FastTree.node 84 1219 (FastTree.node 81 1225 (FastTree.node 80 1019 (FastTree.node 79 1151 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 83 1223 (FastTree.node 82 1064 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 87 1182 (FastTree.node 86 1047 (FastTree.node 85 1184 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 88 1137 FastTree.empty FastTree.empty))))
def reflT10_4 : FastTree (Nat) := (FastTree.node 101 596 (FastTree.node 95 778 (FastTree.node 92 766 (FastTree.node 91 226 (FastTree.node 90 784 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 94 65 (FastTree.node 93 494 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 98 760 (FastTree.node 97 770 (FastTree.node 96 220 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 100 150 (FastTree.node 99 598 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 107 492 (FastTree.node 104 782 (FastTree.node 103 18 (FastTree.node 102 447 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 106 764 (FastTree.node 105 224 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 110 776 (FastTree.node 109 780 (FastTree.node 108 63 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 111 222 FastTree.empty FastTree.empty))))
def reflT10_5 : FastTree (Nat) := (FastTree.node 123 667 (FastTree.node 118 669 (FastTree.node 115 772 (FastTree.node 114 762 (FastTree.node 113 774 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 117 758 (FastTree.node 116 768 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 121 475 (FastTree.node 120 663 (FastTree.node 119 183 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 122 46 FastTree.empty FastTree.empty))) (FastTree.node 129 568 (FastTree.node 126 661 (FastTree.node 125 665 (FastTree.node 124 181 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 128 136 (FastTree.node 127 570 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 132 1426 (FastTree.node 131 4 (FastTree.node 130 433 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 133 425 FastTree.empty FastTree.empty))))
def reflT10_6 : FastTree (Nat) := (FastTree.node 145 38 (FastTree.node 140 1039 (FastTree.node 137 1336 (FastTree.node 136 128 (FastTree.node 135 557 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 139 1171 (FastTree.node 138 335 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 143 627 (FastTree.node 142 170 (FastTree.node 141 641 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 144 467 FastTree.empty FastTree.empty))) (FastTree.node 151 1350 (FastTree.node 148 1101 (FastTree.node 147 397 (FastTree.node 146 1398 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 150 100 (FastTree.node 149 529 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 154 307 (FastTree.node 153 349 (FastTree.node 152 1308 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 155 1199 FastTree.empty FastTree.empty))))
def reflT10_7 : FastTree (Nat) := (FastTree.node 167 701 (FastTree.node 162 696 (FastTree.node 159 1011 (FastTree.node 158 1143 (FastTree.node 157 1194 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 161 198 (FastTree.node 160 711 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 165 706 (FastTree.node 164 52 (FastTree.node 163 481 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 166 193 FastTree.empty FastTree.empty))) (FastTree.node 173 10 (FastTree.node 170 142 (FastTree.node 169 585 (FastTree.node 168 691 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 172 439 (FastTree.node 171 580 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 176 421 (FastTree.node 175 1417 (FastTree.node 174 1422 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 177 416 FastTree.empty FastTree.empty))))
def reflT10_8 : FastTree (Nat) := (FastTree.node 190 1162 (FastTree.node 184 1332 (FastTree.node 181 124 (FastTree.node 180 553 (FastTree.node 179 1120 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 183 119 (FastTree.node 182 548 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 187 326 (FastTree.node 186 331 (FastTree.node 185 1327 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 189 1035 (FastTree.node 188 1167 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 196 34 (FastTree.node 193 166 (FastTree.node 192 637 (FastTree.node 191 1030 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 195 463 (FastTree.node 194 623 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 199 618 (FastTree.node 198 161 (FastTree.node 197 632 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 200 458 FastTree.empty FastTree.empty))))
def reflT10_9 : FastTree (Nat) := (FastTree.node 212 1113 (FastTree.node 207 409 (FastTree.node 204 1409 (FastTree.node 203 1394 (FastTree.node 202 1410 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 206 1389 (FastTree.node 205 1403 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 210 402 (FastTree.node 209 408 (FastTree.node 208 393 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 211 388 FastTree.empty FastTree.empty))) (FastTree.node 218 112 (FastTree.node 215 1106 (FastTree.node 214 1112 (FastTree.node 213 1097 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 217 541 (FastTree.node 216 1092 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 221 540 (FastTree.node 220 96 (FastTree.node 219 525 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 222 111 FastTree.empty FastTree.empty))))
def reflT10_10 : FastTree (Nat) := (FastTree.node 235 1369 (FastTree.node 229 1370 (FastTree.node 226 91 (FastTree.node 225 520 (FastTree.node 224 105 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 228 1320 (FastTree.node 227 1373 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 232 1372 (FastTree.node 231 1304 (FastTree.node 230 1346 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 234 1371 (FastTree.node 233 1319 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 241 372 (FastTree.node 238 1356 (FastTree.node 237 1313 (FastTree.node 236 1357 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 240 1299 (FastTree.node 239 1341 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 244 345 (FastTree.node 243 369 (FastTree.node 242 319 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 245 303 FastTree.empty FastTree.empty))))
def reflT10_11 : FastTree (Nat) := (FastTree.node 257 1246 (FastTree.node 252 355 (FastTree.node 249 368 (FastTree.node 248 370 (FastTree.node 247 318 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 251 312 (FastTree.node 250 356 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 255 1255 (FastTree.node 254 298 (FastTree.node 253 340 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 256 1076 FastTree.empty FastTree.empty))) (FastTree.node 263 1243 (FastTree.node 260 1252 (FastTree.node 259 1023 (FastTree.node 258 1155 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 262 1248 (FastTree.node 261 1073 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 266 1187 (FastTree.node 265 1049 (FastTree.node 264 1188 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 267 1139 FastTree.empty FastTree.empty))))
def reflT10_12 : FastTree (Nat) := (FastTree.node 280 1249 (FastTree.node 274 1253 (FastTree.node 271 1245 (FastTree.node 270 1075 (FastTree.node 269 1254 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 273 1022 (FastTree.node 272 1154 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 277 1072 (FastTree.node 276 1074 (FastTree.node 275 1251 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 279 1244 (FastTree.node 278 1250 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 286 1148 (FastTree.node 283 1212 (FastTree.node 282 1242 (FastTree.node 281 1247 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 285 1209 (FastTree.node 284 1060 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 289 1059 (FastTree.node 288 1211 (FastTree.node 287 1016 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 290 1210 FastTree.empty FastTree.empty))))
def reflT10_13 : FastTree (Nat) := (FastTree.node 302 859 (FastTree.node 297 868 (FastTree.node 294 1177 (FastTree.node 293 1044 (FastTree.node 292 1178 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 296 1002 (FastTree.node 295 1134 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 300 504 (FastTree.node 299 840 (FastTree.node 298 254 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 301 75 FastTree.empty FastTree.empty))) (FastTree.node 308 604 (FastTree.node 305 831 (FastTree.node 304 845 (FastTree.node 303 245 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 307 154 (FastTree.node 306 606 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 311 865 (FastTree.node 310 22 (FastTree.node 309 451 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 312 251 FastTree.empty FastTree.empty))))
def reflT10_14 : FastTree (Nat) := (FastTree.node 324 828 (FastTree.node 319 242 (FastTree.node 316 861 (FastTree.node 315 72 (FastTree.node 314 501 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 318 247 (FastTree.node 317 856 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 322 848 (FastTree.node 321 833 (FastTree.node 320 849 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 323 842 FastTree.empty FastTree.empty))) (FastTree.node 330 678 (FastTree.node 327 676 (FastTree.node 326 187 (FastTree.node 325 679 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 329 48 (FastTree.node 328 477 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 333 675 (FastTree.node 332 677 (FastTree.node 331 186 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 334 574 FastTree.empty FastTree.empty))))
def reflT10_15 : FastTree (Nat) := (FastTree.node 346 844 (FastTree.node 341 839 (FastTree.node 338 6 (FastTree.node 337 435 (FastTree.node 336 573 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 340 253 (FastTree.node 339 867 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 344 858 (FastTree.node 343 74 (FastTree.node 342 503 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 345 244 FastTree.empty FastTree.empty))) (FastTree.node 352 21 (FastTree.node 349 153 (FastTree.node 348 605 (FastTree.node 347 830 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 351 450 (FastTree.node 350 603 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 355 252 (FastTree.node 354 864 (FastTree.node 353 866 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 356 250 FastTree.empty FastTree.empty))))
def reflT10_16 : FastTree (Nat) := (FastTree.node 178 1125 (FastTree.node 89 1005 (FastTree.node 44 1123 (FastTree.node 22 310 reflT10_0 reflT10_1) (FastTree.node 67 1316 reflT10_2 reflT10_3)) (FastTree.node 134 1129 (FastTree.node 112 218 reflT10_4 reflT10_5) (FastTree.node 156 1053 reflT10_6 reflT10_7))) (FastTree.node 268 1007 (FastTree.node 223 534 (FastTree.node 201 29 reflT10_8 reflT10_9) (FastTree.node 246 371 reflT10_10 reflT10_11)) (FastTree.node 313 837 (FastTree.node 291 1208 reflT10_12 reflT10_13) (FastTree.node 335 138 reflT10_14 reflT10_15))))
def reflT10_17 : FastTree (Nat) := (FastTree.node 369 243 (FastTree.node 363 863 (FastTree.node 360 73 (FastTree.node 359 502 (FastTree.node 358 836 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 362 71 (FastTree.node 361 500 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 366 860 (FastTree.node 365 862 (FastTree.node 364 857 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 368 249 (FastTree.node 367 855 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 375 851 (FastTree.node 372 241 (FastTree.node 371 246 (FastTree.node 370 248 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 374 835 (FastTree.node 373 854 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 378 853 (FastTree.node 377 829 (FastTree.node 376 843 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 379 834 FastTree.empty FastTree.empty))))
def reflT10_18 : FastTree (Nat) := (FastTree.node 391 59 (FastTree.node 386 827 (FastTree.node 383 832 (FastTree.node 382 847 (FastTree.node 381 850 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 385 841 (FastTree.node 384 846 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 389 733 (FastTree.node 388 211 (FastTree.node 387 742 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 390 488 FastTree.empty FastTree.empty))) (FastTree.node 397 147 (FastTree.node 394 735 (FastTree.node 393 208 (FastTree.node 392 739 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 396 592 (FastTree.node 395 730 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 400 15 (FastTree.node 399 444 (FastTree.node 398 591 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 401 741 FastTree.empty FastTree.empty))))
def reflT10_19 : FastTree (Nat) := (FastTree.node 414 729 (FastTree.node 408 209 (FastTree.node 405 58 (FastTree.node 404 487 (FastTree.node 403 732 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 407 738 (FastTree.node 406 740 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 411 731 (FastTree.node 410 737 (FastTree.node 409 207 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 413 734 (FastTree.node 412 736 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 420 653 (FastTree.node 417 651 (FastTree.node 416 177 (FastTree.node 415 654 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 419 43 (FastTree.node 418 472 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 423 650 (FastTree.node 422 652 (FastTree.node 421 176 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 424 564 FastTree.empty FastTree.empty))))
def reflT10_20 : FastTree (Nat) := (FastTree.node 436 1173 (FastTree.node 431 1131 (FastTree.node 428 1 (FastTree.node 427 430 (FastTree.node 426 563 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 430 427 (FastTree.node 429 1428 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 434 1338 (FastTree.node 433 130 (FastTree.node 432 559 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 435 337 FastTree.empty FastTree.empty))) (FastTree.node 442 40 (FastTree.node 439 172 (FastTree.node 438 643 (FastTree.node 437 1041 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 441 469 (FastTree.node 440 629 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 445 1103 (FastTree.node 444 399 (FastTree.node 443 1400 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 446 531 FastTree.empty FastTree.empty))))
def reflT10_21 : FastTree (Nat) := (FastTree.node 459 698 (FastTree.node 453 1055 (FastTree.node 450 351 (FastTree.node 449 1310 (FastTree.node 448 1352 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 452 1201 (FastTree.node 451 309 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 456 1013 (FastTree.node 455 1145 (FastTree.node 454 1196 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 458 200 (FastTree.node 457 713 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 465 693 (FastTree.node 462 708 (FastTree.node 461 54 (FastTree.node 460 483 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 464 703 (FastTree.node 463 195 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 468 582 (FastTree.node 467 144 (FastTree.node 466 587 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 469 441 FastTree.empty FastTree.empty))))
def reflT10_22 : FastTree (Nat) := (FastTree.node 481 163 (FastTree.node 476 1329 (FastTree.node 473 1122 (FastTree.node 472 418 (FastTree.node 471 1419 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 475 121 (FastTree.node 474 550 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 479 1032 (FastTree.node 478 1164 (FastTree.node 477 328 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 480 634 FastTree.empty FastTree.empty))) (FastTree.node 487 404 (FastTree.node 484 31 (FastTree.node 483 460 (FastTree.node 482 620 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 486 1391 (FastTree.node 485 1405 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 490 1094 (FastTree.node 489 1108 (FastTree.node 488 390 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 491 536 FastTree.empty FastTree.empty))))
def reflT10_23 : FastTree (Nat) := (FastTree.node 503 342 (FastTree.node 498 1343 (FastTree.node 495 1362 (FastTree.node 494 93 (FastTree.node 493 522 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 497 1360 (FastTree.node 496 1315 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 501 314 (FastTree.node 500 361 (FastTree.node 499 1301 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 502 359 FastTree.empty FastTree.empty))) (FastTree.node 509 1018 (FastTree.node 506 1065 (FastTree.node 505 1226 (FastTree.node 504 300 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 508 1150 (FastTree.node 507 1220 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 512 1222 (FastTree.node 511 1063 (FastTree.node 510 1224 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 513 1218 FastTree.empty FastTree.empty))))
def reflT10_24 : FastTree (Nat) := (FastTree.node 525 219 (FastTree.node 520 225 (FastTree.node 517 1136 (FastTree.node 516 1181 (FastTree.node 515 1046 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 519 783 (FastTree.node 518 1004 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 523 64 (FastTree.node 522 493 (FastTree.node 521 765 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 524 777 FastTree.empty FastTree.empty))) (FastTree.node 531 446 (FastTree.node 528 597 (FastTree.node 527 759 (FastTree.node 526 769 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 530 595 (FastTree.node 529 149 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 534 223 (FastTree.node 533 781 (FastTree.node 532 17 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 535 763 FastTree.empty FastTree.empty))))
def reflT10_25 : FastTree (Nat) := (FastTree.node 548 182 (FastTree.node 542 773 (FastTree.node 539 775 (FastTree.node 538 779 (FastTree.node 537 62 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 541 217 (FastTree.node 540 221 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 545 767 (FastTree.node 544 771 (FastTree.node 543 761 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 547 668 (FastTree.node 546 757 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 554 664 (FastTree.node 551 45 (FastTree.node 550 474 (FastTree.node 549 662 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 553 180 (FastTree.node 552 666 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 557 135 (FastTree.node 556 569 (FastTree.node 555 660 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 558 567 FastTree.empty FastTree.empty))))
def reflT10_26 : FastTree (Nat) := (FastTree.node 570 127 (FastTree.node 565 1130 (FastTree.node 562 1425 (FastTree.node 561 1427 (FastTree.node 560 3 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 564 424 (FastTree.node 563 426 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 568 129 (FastTree.node 567 558 (FastTree.node 566 1128 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 569 556 FastTree.empty FastTree.empty))) (FastTree.node 576 1040 (FastTree.node 573 336 (FastTree.node 572 1335 (FastTree.node 571 1337 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 575 1172 (FastTree.node 574 334 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 579 642 (FastTree.node 578 1038 (FastTree.node 577 1170 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 580 171 FastTree.empty FastTree.empty))))
def reflT10_27 : FastTree (Nat) := (FastTree.node 593 1102 (FastTree.node 587 466 (FastTree.node 584 640 (FastTree.node 583 39 (FastTree.node 582 468 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 586 626 (FastTree.node 585 169 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 590 1397 (FastTree.node 589 1399 (FastTree.node 588 37 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 592 396 (FastTree.node 591 398 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 599 1351 (FastTree.node 596 101 (FastTree.node 595 530 (FastTree.node 594 1100 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 598 99 (FastTree.node 597 528 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 602 1307 (FastTree.node 601 1349 (FastTree.node 600 1309 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 603 350 FastTree.empty FastTree.empty))))
def reflT10_28 : FastTree (Nat) := (FastTree.node 615 1142 (FastTree.node 610 1144 (FastTree.node 607 1200 (FastTree.node 606 306 (FastTree.node 605 348 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 609 1195 (FastTree.node 608 1054 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 613 1052 (FastTree.node 612 1198 (FastTree.node 611 1012 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 614 1193 FastTree.empty FastTree.empty))) (FastTree.node 621 53 (FastTree.node 618 199 (FastTree.node 617 712 (FastTree.node 616 1010 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 620 482 (FastTree.node 619 697 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 624 702 (FastTree.node 623 194 (FastTree.node 622 707 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 625 692 FastTree.empty FastTree.empty))))
def reflT10_29 : FastTree (Nat) := (FastTree.node 638 700 (FastTree.node 632 197 (FastTree.node 629 440 (FastTree.node 628 581 (FastTree.node 627 143 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 631 710 (FastTree.node 630 11 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 635 51 (FastTree.node 634 480 (FastTree.node 633 695 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 637 192 (FastTree.node 636 705 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 644 9 (FastTree.node 641 141 (FastTree.node 640 584 (FastTree.node 639 690 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 643 438 (FastTree.node 642 579 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 647 1423 (FastTree.node 646 1418 (FastTree.node 645 1424 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 648 1421 FastTree.empty FastTree.empty))))
def reflT10_30 : FastTree (Nat) := (FastTree.node 660 555 (FastTree.node 655 1127 (FastTree.node 652 422 (FastTree.node 651 417 (FastTree.node 650 423 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 654 415 (FastTree.node 653 420 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 658 1124 (FastTree.node 657 1126 (FastTree.node 656 1121 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 659 1119 FastTree.empty FastTree.empty))) (FastTree.node 666 552 (FastTree.node 663 120 (FastTree.node 662 549 (FastTree.node 661 126 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 665 125 (FastTree.node 664 554 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 669 118 (FastTree.node 668 547 (FastTree.node 667 123 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 670 1334 FastTree.empty FastTree.empty))))
def reflT10_31 : FastTree (Nat) := (FastTree.node 682 1163 (FastTree.node 677 332 (FastTree.node 674 1326 (FastTree.node 673 1331 (FastTree.node 672 1333 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 676 327 (FastTree.node 675 333 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 680 1169 (FastTree.node 679 325 (FastTree.node 678 330 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 681 1037 FastTree.empty FastTree.empty))) (FastTree.node 688 1161 (FastTree.node 685 1036 (FastTree.node 684 1168 (FastTree.node 683 1031 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 687 1034 (FastTree.node 686 1166 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 691 168 (FastTree.node 690 639 (FastTree.node 689 1029 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 692 625 FastTree.empty FastTree.empty))))
def reflT10_32 : FastTree (Nat) := (FastTree.node 704 35 (FastTree.node 699 30 (FastTree.node 696 162 (FastTree.node 695 633 (FastTree.node 694 36 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 698 459 (FastTree.node 697 619 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 702 624 (FastTree.node 701 167 (FastTree.node 700 638 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 703 464 FastTree.empty FastTree.empty))) (FastTree.node 710 631 (FastTree.node 707 622 (FastTree.node 706 165 (FastTree.node 705 636 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 709 33 (FastTree.node 708 462 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 713 457 (FastTree.node 712 617 (FastTree.node 711 160 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 714 28 FastTree.empty FastTree.empty))))
def reflT10_33 : FastTree (Nat) := (FastTree.node 536 491 (FastTree.node 447 102 (FastTree.node 402 210 (FastTree.node 380 852 reflT10_17 reflT10_18) (FastTree.node 425 133 reflT10_19 reflT10_20)) (FastTree.node 492 107 (FastTree.node 470 12 reflT10_21 reflT10_22) (FastTree.node 514 1183 reflT10_23 reflT10_24))) (FastTree.node 626 586 (FastTree.node 581 628 (FastTree.node 559 432 reflT10_25 reflT10_26) (FastTree.node 604 308 reflT10_27 reflT10_28)) (FastTree.node 671 1328 (FastTree.node 649 1416 reflT10_29 reflT10_30) (FastTree.node 693 465 reflT10_31 reflT10_32))))
def reflT10_34 : FastTree (Nat) := (FastTree.node 727 1402 (FastTree.node 721 1395 (FastTree.node 718 1404 (FastTree.node 717 1412 (FastTree.node 716 1396 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 720 1414 (FastTree.node 719 1390 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 724 1408 (FastTree.node 723 1411 (FastTree.node 722 1413 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 726 1407 (FastTree.node 725 1393 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 733 389 (FastTree.node 730 395 (FastTree.node 729 414 (FastTree.node 728 1388 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 732 403 (FastTree.node 731 411 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 736 412 (FastTree.node 735 394 (FastTree.node 734 413 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 737 410 FastTree.empty FastTree.empty))))
def reflT10_35 : FastTree (Nat) := (FastTree.node 749 1098 (FastTree.node 744 1099 (FastTree.node 741 401 (FastTree.node 740 406 (FastTree.node 739 392 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 743 1118 (FastTree.node 742 387 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 747 1093 (FastTree.node 746 1107 (FastTree.node 745 1115 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 748 1117 FastTree.empty FastTree.empty))) (FastTree.node 755 1105 (FastTree.node 752 1111 (FastTree.node 751 1114 (FastTree.node 750 1116 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 754 1110 (FastTree.node 753 1096 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 758 117 (FastTree.node 757 546 (FastTree.node 756 1091 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 759 527 FastTree.empty FastTree.empty))))
def reflT10_36 : FastTree (Nat) := (FastTree.node 772 115 (FastTree.node 766 92 (FastTree.node 763 535 (FastTree.node 762 114 (FastTree.node 761 543 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 765 521 (FastTree.node 764 106 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 769 526 (FastTree.node 768 116 (FastTree.node 767 545 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 771 544 (FastTree.node 770 97 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 778 95 (FastTree.node 775 539 (FastTree.node 774 113 (FastTree.node 773 542 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 777 524 (FastTree.node 776 110 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 781 533 (FastTree.node 780 109 (FastTree.node 779 538 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 782 104 FastTree.empty FastTree.empty))))
def reflT10_37 : FastTree (Nat) := (FastTree.node 794 1359 (FastTree.node 789 1306 (FastTree.node 786 1325 (FastTree.node 785 1387 (FastTree.node 784 90 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 788 1348 (FastTree.node 787 1378 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 792 1380 (FastTree.node 791 1322 (FastTree.node 790 1384 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 793 1375 FastTree.empty FastTree.empty))) (FastTree.node 800 1324 (FastTree.node 797 1342 (FastTree.node 796 1358 (FastTree.node 795 1314 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 799 1386 (FastTree.node 798 1300 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 803 1305 (FastTree.node 802 1347 (FastTree.node 801 1377 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 804 1385 FastTree.empty FastTree.empty))))
def reflT10_38 : FastTree (Nat) := (FastTree.node 817 1303 (FastTree.node 811 1379 (FastTree.node 808 1382 (FastTree.node 807 1321 (FastTree.node 806 1323 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 810 1381 (FastTree.node 809 1376 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 814 1318 (FastTree.node 813 1368 (FastTree.node 812 1374 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 816 1345 (FastTree.node 815 1365 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 823 1312 (FastTree.node 820 1366 (FastTree.node 819 1317 (FastTree.node 818 1367 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 822 1355 (FastTree.node 821 1364 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 826 1298 (FastTree.node 825 1340 (FastTree.node 824 1354 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 827 386 FastTree.empty FastTree.empty))))
def reflT10_39 : FastTree (Nat) := (FastTree.node 839 341 (FastTree.node 834 379 (FastTree.node 831 305 (FastTree.node 830 347 (FastTree.node 829 377 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 833 321 (FastTree.node 832 383 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 837 313 (FastTree.node 836 358 (FastTree.node 835 374 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 838 357 FastTree.empty FastTree.empty))) (FastTree.node 845 304 (FastTree.node 842 323 (FastTree.node 841 385 (FastTree.node 840 299 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 844 346 (FastTree.node 843 376 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 848 322 (FastTree.node 847 382 (FastTree.node 846 384 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 849 320 FastTree.empty FastTree.empty))))
def reflT10_40 : FastTree (Nat) := (FastTree.node 861 316 (FastTree.node 856 317 (FastTree.node 853 378 (FastTree.node 852 380 (FastTree.node 851 375 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 855 367 (FastTree.node 854 373 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 859 302 (FastTree.node 858 344 (FastTree.node 857 364 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 860 366 FastTree.empty FastTree.empty))) (FastTree.node 867 339 (FastTree.node 864 354 (FastTree.node 863 363 (FastTree.node 862 365 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 866 353 (FastTree.node 865 311 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 870 1090 (FastTree.node 869 1297 (FastTree.node 868 297 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 871 1269 FastTree.empty FastTree.empty))))
def reflT10_41 : FastTree (Nat) := (FastTree.node 883 1294 (FastTree.node 878 1192 (FastTree.node 875 1081 (FastTree.node 874 1288 (FastTree.node 873 1028 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 877 1260 (FastTree.node 876 1274 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 881 1141 (FastTree.node 880 1190 (FastTree.node 879 1051 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 882 1009 FastTree.empty FastTree.empty))) (FastTree.node 889 1285 (FastTree.node 886 1157 (FastTree.node 885 1266 (FastTree.node 884 1087 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 888 1290 (FastTree.node 887 1025 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 892 1278 (FastTree.node 891 1078 (FastTree.node 890 1083 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 893 1262 FastTree.empty FastTree.empty))))
def reflT10_42 : FastTree (Nat) := (FastTree.node 906 1180 (FastTree.node 900 1149 (FastTree.node 897 1217 (FastTree.node 896 1257 (FastTree.node 895 1271 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 899 1214 (FastTree.node 898 1062 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 903 1061 (FastTree.node 902 1216 (FastTree.node 901 1017 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 905 1213 (FastTree.node 904 1215 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 912 1089 (FastTree.node 909 1135 (FastTree.node 908 1179 (FastTree.node 907 1045 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 911 1296 (FastTree.node 910 1003 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 915 1027 (FastTree.node 914 1159 (FastTree.node 913 1268 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 916 1287 FastTree.empty FastTree.empty))))
def reflT10_43 : FastTree (Nat) := (FastTree.node 928 1086 (FastTree.node 923 1140 (FastTree.node 920 1191 (FastTree.node 919 1259 (FastTree.node 918 1273 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 922 1189 (FastTree.node 921 1050 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 926 1293 (FastTree.node 925 1295 (FastTree.node 924 1008 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 927 1088 FastTree.empty FastTree.empty))) (FastTree.node 934 1024 (FastTree.node 931 1158 (FastTree.node 930 1265 (FastTree.node 929 1267 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 933 1156 (FastTree.node 932 1026 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 937 1291 (FastTree.node 936 1286 (FastTree.node 935 1292 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 938 1289 FastTree.empty FastTree.empty))))
def reflT10_44 : FastTree (Nat) := (FastTree.node 951 1263 (FastTree.node 945 1283 (FastTree.node 942 1084 (FastTree.node 941 1079 (FastTree.node 940 1085 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 944 1077 (FastTree.node 943 1082 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 948 1272 (FastTree.node 947 1280 (FastTree.node 946 1264 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 950 1282 (FastTree.node 949 1258 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 957 1270 (FastTree.node 954 1276 (FastTree.node 953 1279 (FastTree.node 952 1281 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 956 1275 (FastTree.node 955 1261 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 960 1071 (FastTree.node 959 1241 (FastTree.node 958 1256 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 961 1232 FastTree.empty FastTree.empty))))
def reflT10_45 : FastTree (Nat) := (FastTree.node 973 1240 (FastTree.node 968 1186 (FastTree.node 965 1068 (FastTree.node 964 1238 (FastTree.node 963 1021 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 967 1229 (FastTree.node 966 1234 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 971 1138 (FastTree.node 970 1185 (FastTree.node 969 1048 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 972 1006 FastTree.empty FastTree.empty))) (FastTree.node 979 1237 (FastTree.node 976 1152 (FastTree.node 975 1231 (FastTree.node 974 1070 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 978 1239 (FastTree.node 977 1020 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 982 1236 (FastTree.node 981 1067 (FastTree.node 980 1069 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 983 1230 FastTree.empty FastTree.empty))))
def reflT10_46 : FastTree (Nat) := (FastTree.node 996 1176 (FastTree.node 990 1147 (FastTree.node 987 1207 (FastTree.node 986 1228 (FastTree.node 985 1233 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 989 1204 (FastTree.node 988 1058 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 993 1057 (FastTree.node 992 1206 (FastTree.node 991 1015 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 995 1203 (FastTree.node 994 1205 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1002 296 (FastTree.node 999 1133 (FastTree.node 998 1175 (FastTree.node 997 1043 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1001 1000 (FastTree.node 1000 1001 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1005 89 (FastTree.node 1004 518 (FastTree.node 1003 910 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1006 972 FastTree.empty FastTree.empty))))
def reflT10_47 : FastTree (Nat) := (FastTree.node 1018 509 (FastTree.node 1013 456 (FastTree.node 1010 616 (FastTree.node 1009 882 (FastTree.node 1008 924 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1012 611 (FastTree.node 1011 159 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1016 287 (FastTree.node 1015 991 (FastTree.node 1014 27 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1017 901 FastTree.empty FastTree.empty))) (FastTree.node 1024 934 (FastTree.node 1021 963 (FastTree.node 1020 977 (FastTree.node 1019 80 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1023 259 (FastTree.node 1022 273 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1027 915 (FastTree.node 1026 932 (FastTree.node 1025 887 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1028 873 FastTree.empty FastTree.empty))))
def reflT10_48 : FastTree (Nat) := (FastTree.node 1040 576 (FastTree.node 1035 189 (FastTree.node 1032 479 (FastTree.node 1031 683 (FastTree.node 1030 191 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1034 687 (FastTree.node 1033 50 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1038 578 (FastTree.node 1037 681 (FastTree.node 1036 685 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1039 140 FastTree.empty FastTree.empty))) (FastTree.node 1046 515 (FastTree.node 1043 997 (FastTree.node 1042 8 (FastTree.node 1041 437 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1045 907 (FastTree.node 1044 293 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1049 265 (FastTree.node 1048 969 (FastTree.node 1047 86 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1050 921 FastTree.empty FastTree.empty))))
def reflT10_49 : FastTree (Nat) := (FastTree.node 1062 898 (FastTree.node 1057 993 (FastTree.node 1054 608 (FastTree.node 1053 156 (FastTree.node 1052 613 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1056 24 (FastTree.node 1055 453 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1060 284 (FastTree.node 1059 289 (FastTree.node 1058 988 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1061 903 FastTree.empty FastTree.empty))) (FastTree.node 1068 965 (FastTree.node 1065 506 (FastTree.node 1064 82 (FastTree.node 1063 511 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1067 981 (FastTree.node 1066 77 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1071 960 (FastTree.node 1070 974 (FastTree.node 1069 980 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1072 277 FastTree.empty FastTree.empty))))
def reflT10_50 : FastTree (Nat) := (FastTree.node 894 1277 (FastTree.node 805 1383 (FastTree.node 760 98 (FastTree.node 738 407 reflT10_34 reflT10_35) (FastTree.node 783 519 reflT10_36 reflT10_37)) (FastTree.node 850 381 (FastTree.node 828 324 reflT10_38 reflT10_39) (FastTree.node 872 1160 reflT10_40 reflT10_41))) (FastTree.node 984 1235 (FastTree.node 939 1284 (FastTree.node 917 1080 reflT10_42 reflT10_43) (FastTree.node 962 1153 reflT10_44 reflT10_45)) (FastTree.node 1029 689 (FastTree.node 1007 268 reflT10_46 reflT10_47) (FastTree.node 1051 879 reflT10_48 reflT10_49))))
def reflT10_51 : FastTree (Nat) := (FastTree.node 1085 940 (FastTree.node 1079 941 (FastTree.node 1076 256 (FastTree.node 1075 270 (FastTree.node 1074 276 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1078 891 (FastTree.node 1077 944 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1082 943 (FastTree.node 1081 875 (FastTree.node 1080 917 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1084 942 (FastTree.node 1083 890 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1091 756 (FastTree.node 1088 927 (FastTree.node 1087 884 (FastTree.node 1086 928 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1090 870 (FastTree.node 1089 912 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1094 490 (FastTree.node 1093 747 (FastTree.node 1092 216 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1095 61 FastTree.empty FastTree.empty))))
def reflT10_52 : FastTree (Nat) := (FastTree.node 1107 746 (FastTree.node 1102 593 (FastTree.node 1099 744 (FastTree.node 1098 749 (FastTree.node 1097 213 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1101 148 (FastTree.node 1100 594 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1105 755 (FastTree.node 1104 16 (FastTree.node 1103 445 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1106 215 FastTree.empty FastTree.empty))) (FastTree.node 1113 212 (FastTree.node 1110 754 (FastTree.node 1109 60 (FastTree.node 1108 489 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1112 214 (FastTree.node 1111 752 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1116 750 (FastTree.node 1115 745 (FastTree.node 1114 751 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1117 748 FastTree.empty FastTree.empty))))
def reflT10_53 : FastTree (Nat) := (FastTree.node 1130 565 (FastTree.node 1124 658 (FastTree.node 1121 656 (FastTree.node 1120 179 (FastTree.node 1119 659 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1123 44 (FastTree.node 1122 473 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1127 655 (FastTree.node 1126 657 (FastTree.node 1125 178 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1129 134 (FastTree.node 1128 566 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1136 517 (FastTree.node 1133 999 (FastTree.node 1132 2 (FastTree.node 1131 431 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1135 909 (FastTree.node 1134 295 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1139 267 (FastTree.node 1138 971 (FastTree.node 1137 88 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1140 923 FastTree.empty FastTree.empty))))
def reflT10_54 : FastTree (Nat) := (FastTree.node 1152 976 (FastTree.node 1147 990 (FastTree.node 1144 610 (FastTree.node 1143 158 (FastTree.node 1142 615 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1146 26 (FastTree.node 1145 455 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1150 508 (FastTree.node 1149 900 (FastTree.node 1148 286 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1151 79 FastTree.empty FastTree.empty))) (FastTree.node 1158 931 (FastTree.node 1155 258 (FastTree.node 1154 272 (FastTree.node 1153 962 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1157 886 (FastTree.node 1156 933 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1161 688 (FastTree.node 1160 872 (FastTree.node 1159 914 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1162 190 FastTree.empty FastTree.empty))))
def reflT10_55 : FastTree (Nat) := (FastTree.node 1175 998 (FastTree.node 1169 680 (FastTree.node 1166 686 (FastTree.node 1165 49 (FastTree.node 1164 478 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1168 684 (FastTree.node 1167 188 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1172 575 (FastTree.node 1171 139 (FastTree.node 1170 577 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1174 7 (FastTree.node 1173 436 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1181 516 (FastTree.node 1178 292 (FastTree.node 1177 294 (FastTree.node 1176 996 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1180 906 (FastTree.node 1179 908 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1184 85 (FastTree.node 1183 514 (FastTree.node 1182 87 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1185 970 FastTree.empty FastTree.empty))))
def reflT10_56 : FastTree (Nat) := (FastTree.node 1197 25 (FastTree.node 1192 878 (FastTree.node 1189 922 (FastTree.node 1188 264 (FastTree.node 1187 266 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1191 920 (FastTree.node 1190 880 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1195 609 (FastTree.node 1194 157 (FastTree.node 1193 614 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1196 454 FastTree.empty FastTree.empty))) (FastTree.node 1203 995 (FastTree.node 1200 607 (FastTree.node 1199 155 (FastTree.node 1198 612 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1202 23 (FastTree.node 1201 452 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1206 992 (FastTree.node 1205 994 (FastTree.node 1204 989 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1207 987 FastTree.empty FastTree.empty))))
def reflT10_57 : FastTree (Nat) := (FastTree.node 1219 84 (FastTree.node 1214 899 (FastTree.node 1211 288 (FastTree.node 1210 290 (FastTree.node 1209 285 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1213 905 (FastTree.node 1212 283 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1217 897 (FastTree.node 1216 902 (FastTree.node 1215 904 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1218 513 FastTree.empty FastTree.empty))) (FastTree.node 1225 81 (FastTree.node 1222 512 (FastTree.node 1221 78 (FastTree.node 1220 507 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1224 510 (FastTree.node 1223 83 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1228 986 (FastTree.node 1227 76 (FastTree.node 1226 505 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1229 967 FastTree.empty FastTree.empty))))
def reflT10_58 : FastTree (Nat) := (FastTree.node 1241 959 (FastTree.node 1236 982 (FastTree.node 1233 985 (FastTree.node 1232 961 (FastTree.node 1231 975 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1235 984 (FastTree.node 1234 966 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1239 978 (FastTree.node 1238 964 (FastTree.node 1237 979 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1240 973 FastTree.empty FastTree.empty))) (FastTree.node 1247 281 (FastTree.node 1244 279 (FastTree.node 1243 263 (FastTree.node 1242 282 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1246 257 (FastTree.node 1245 271 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1250 278 (FastTree.node 1249 280 (FastTree.node 1248 262 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1251 275 FastTree.empty FastTree.empty))))
def reflT10_59 : FastTree (Nat) := (FastTree.node 1264 946 (FastTree.node 1258 949 (FastTree.node 1255 255 (FastTree.node 1254 269 (FastTree.node 1253 274 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1257 896 (FastTree.node 1256 958 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1261 955 (FastTree.node 1260 877 (FastTree.node 1259 919 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1263 951 (FastTree.node 1262 893 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1270 957 (FastTree.node 1267 929 (FastTree.node 1266 885 (FastTree.node 1265 930 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1269 871 (FastTree.node 1268 913 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1273 918 (FastTree.node 1272 948 (FastTree.node 1271 895 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1274 876 FastTree.empty FastTree.empty))))
def reflT10_60 : FastTree (Nat) := (FastTree.node 1286 936 (FastTree.node 1281 952 (FastTree.node 1278 892 (FastTree.node 1277 894 (FastTree.node 1276 954 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1280 947 (FastTree.node 1279 953 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1284 939 (FastTree.node 1283 945 (FastTree.node 1282 950 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1285 889 FastTree.empty FastTree.empty))) (FastTree.node 1292 935 (FastTree.node 1289 938 (FastTree.node 1288 874 (FastTree.node 1287 916 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1291 937 (FastTree.node 1290 888 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1295 925 (FastTree.node 1294 883 (FastTree.node 1293 926 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1296 911 FastTree.empty FastTree.empty))))
def reflT10_61 : FastTree (Nat) := (FastTree.node 1308 152 (FastTree.node 1303 817 (FastTree.node 1300 798 (FastTree.node 1299 240 (FastTree.node 1298 826 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1302 70 (FastTree.node 1301 499 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1306 789 (FastTree.node 1305 803 (FastTree.node 1304 231 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1307 602 FastTree.empty FastTree.empty))) (FastTree.node 1314 795 (FastTree.node 1311 20 (FastTree.node 1310 449 (FastTree.node 1309 600 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1313 237 (FastTree.node 1312 823 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1317 819 (FastTree.node 1316 67 (FastTree.node 1315 496 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1318 814 FastTree.empty FastTree.empty))))
def reflT10_62 : FastTree (Nat) := (FastTree.node 1330 47 (FastTree.node 1325 786 (FastTree.node 1322 791 (FastTree.node 1321 807 (FastTree.node 1320 228 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1324 800 (FastTree.node 1323 806 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1328 671 (FastTree.node 1327 185 (FastTree.node 1326 674 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1329 476 FastTree.empty FastTree.empty))) (FastTree.node 1336 137 (FastTree.node 1333 672 (FastTree.node 1332 184 (FastTree.node 1331 673 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1335 572 (FastTree.node 1334 670 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1339 5 (FastTree.node 1338 434 (FastTree.node 1337 571 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1340 825 FastTree.empty FastTree.empty))))
def reflT10_63 : FastTree (Nat) := (FastTree.node 1353 19 (FastTree.node 1347 802 (FastTree.node 1344 69 (FastTree.node 1343 498 (FastTree.node 1342 797 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1346 230 (FastTree.node 1345 816 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1350 151 (FastTree.node 1349 601 (FastTree.node 1348 788 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1352 448 (FastTree.node 1351 599 FastTree.empty FastTree.empty) FastTree.empty))) (FastTree.node 1359 794 (FastTree.node 1356 238 (FastTree.node 1355 822 (FastTree.node 1354 824 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1358 796 (FastTree.node 1357 236 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1362 495 (FastTree.node 1361 68 (FastTree.node 1360 497 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1363 66 FastTree.empty FastTree.empty))))
def reflT10_64 : FastTree (Nat) := (FastTree.node 1375 793 (FastTree.node 1370 229 (FastTree.node 1367 818 (FastTree.node 1366 820 (FastTree.node 1365 815 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1369 235 (FastTree.node 1368 813 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1373 227 (FastTree.node 1372 232 (FastTree.node 1371 234 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1374 812 FastTree.empty FastTree.empty))) (FastTree.node 1381 810 (FastTree.node 1378 787 (FastTree.node 1377 801 (FastTree.node 1376 809 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1380 792 (FastTree.node 1379 811 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1384 790 (FastTree.node 1383 805 (FastTree.node 1382 808 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1385 804 FastTree.empty FastTree.empty))))
def reflT10_65 : FastTree (Nat) := (FastTree.node 1397 590 (FastTree.node 1392 57 (FastTree.node 1389 206 (FastTree.node 1388 728 (FastTree.node 1387 785 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1391 486 (FastTree.node 1390 719 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1395 721 (FastTree.node 1394 203 (FastTree.node 1393 725 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1396 716 FastTree.empty FastTree.empty))) (FastTree.node 1403 205 (FastTree.node 1400 443 (FastTree.node 1399 589 (FastTree.node 1398 146 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1402 727 (FastTree.node 1401 14 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1406 56 (FastTree.node 1405 485 (FastTree.node 1404 718 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1407 726 FastTree.empty FastTree.empty))))
def reflT10_66 : FastTree (Nat) := (FastTree.node 1419 471 (FastTree.node 1414 720 (FastTree.node 1411 723 (FastTree.node 1410 202 (FastTree.node 1409 204 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1413 722 (FastTree.node 1412 717 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1417 175 (FastTree.node 1416 649 (FastTree.node 1415 715 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1418 646 FastTree.empty FastTree.empty))) (FastTree.node 1425 562 (FastTree.node 1422 174 (FastTree.node 1421 648 (FastTree.node 1420 42 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1424 645 (FastTree.node 1423 647 FastTree.empty FastTree.empty) FastTree.empty)) (FastTree.node 1428 429 (FastTree.node 1427 561 (FastTree.node 1426 132 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 1429 0 FastTree.empty FastTree.empty))))
def reflT10_67 : FastTree (Nat) := (FastTree.node 1252 260 (FastTree.node 1163 682 (FastTree.node 1118 743 (FastTree.node 1096 753 reflT10_51 reflT10_52) (FastTree.node 1141 881 reflT10_53 reflT10_54)) (FastTree.node 1208 291 (FastTree.node 1186 968 reflT10_55 reflT10_56) (FastTree.node 1230 983 reflT10_57 reflT10_58))) (FastTree.node 1341 239 (FastTree.node 1297 869 (FastTree.node 1275 956 reflT10_59 reflT10_60) (FastTree.node 1319 233 reflT10_61 reflT10_62)) (FastTree.node 1386 799 (FastTree.node 1364 821 reflT10_63 reflT10_64) (FastTree.node 1408 724 reflT10_65 reflT10_66))))
def reflT10Root : FastTree (Nat) := (FastTree.node 715 1415 (FastTree.node 357 838 reflT10_16 reflT10_33) (FastTree.node 1073 261 reflT10_50 reflT10_67))
def ekrEarBits10 : List Nat := [0, 6, 7, 13, 14, 20, 25, 29, 32, 34]
def ekrTarget10 : Nat := 429
def rotBitMap10 : List Nat := [7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 0, 20, 21, 22, 23, 24, 1, 25, 26, 27, 28, 2, 29, 30, 31, 3, 32, 33, 4, 34, 5, 6]
def rotInvBitMap10 : List Nat := [13, 19, 24, 28, 31, 33, 34, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 14, 15, 16, 17, 18, 20, 21, 22, 23, 25, 26, 27, 29, 30, 32]
def reflBitMap10 : List Nat := [34, 33, 31, 28, 24, 19, 13, 32, 30, 27, 23, 18, 12, 6, 29, 26, 22, 17, 11, 5, 25, 21, 16, 10, 4, 20, 15, 9, 3, 14, 8, 2, 7, 1, 0]
def reflInvBitMap10 : List Nat := [34, 33, 31, 28, 24, 19, 13, 32, 30, 27, 23, 18, 12, 6, 29, 26, 22, 17, 11, 5, 25, 21, 16, 10, 4, 20, 15, 9, 3, 14, 8, 2, 7, 1, 0]
def genPerms10WP0 : List (List Nat) := [
  [
    0x33b3ea3653e9596, 0x3ed3ec3663eb311, 0x2cb2d92f62e72f5, 0x31233c3ef3673ee, 0x3f23693683f13f0,
    0x2b23f63f53f43f3, 0x2b429e2a32b32a8, 0x28f2942b62b52a9, 0x36a3f728528a295, 0x36b3f931333d3f8,
    0x2f82e82f73fb3fa, 0x36c3fd3fc2cc2da, 0x31433e3ff3fe36d, 0x40240140031533f, 0x37036f36e404403,
    0x407406405372371, 0x40c40b40a409408, 0x41141040f40e40d, 0x25b26a25f269412, 0x26d26c26026b257,
    0x24d24f254251253, 0x25825c26f26126e, 0x272263262271270, 0x243276275274273, 0x24523b23d24423f,
    0x235237247246240, 0x373413231233238, 0x374415316340414, 0x2fa2e92f9417416, 0x4193754182cd2db,
    0x37641b41a317341, 0x41f41e41d41c377, 0x2a42b82aa2b7420, 0x2bb2ba2ab2b929f, 0x28628b297290296,
    0x423379378422421, 0x319343318342424, 0x42737b37a426425, 0x2ea2fb42a429428, 0x2eb2fd2ce2dc2fc
  ],
  [
    0x42c42b2cf2dd2fe, 0x37d37c42f42e42d, 0x43143038037f37e, 0x31a344434433432, 0x34731c34631b345,
    0x43643531e34831d, 0x43b43a439438437, 0x44043f43e43d43c, 0x383382381442441, 0x388387386385384,
    0x38d38c38b38a389, 0x44644544444338e, 0x44b44a449448447, 0x45044f44e44d44c, 0x455454453452451,
    0x45a459458457456, 0x45f45e45d45c45b, 0x464463462461460, 0x469468467466465, 0x1f920746c46b46a,
    0x1fa2091ef1f4208, 0x1ec1e91eb20b20a, 0x20d1fb20c1e51e7, 0x1fc20f20e1f01f5, 0x2132122112101fd,
    0x1dd1e11de1e0214, 0x1e41e31df1e21dc, 0x1d71d81db1d91da, 0x1f11f62161fe215, 0x1ed2192181ff217,
    0x21a1e61e81ee1ea, 0x21d21c20120021b, 0x21e1f31f81f21f7, 0x20222222122021f, 0x223206205204203,
    0x228227226225224, 0x22d22c22b22a229, 0x1c41c923022f22e, 0x1c51cb1c01c21ca, 0x1bf1bd1be1cd1cc
  ],
  [
    0x1cf1c61ce1bb1bc, 0x1c71d11d01c11c3, 0x1d51d41d31d21c8, 0x1b31b71b41b61d6, 0x1ba1b91b51b81b2,
    0x1ad1ae1b11af1b0, 0x31f34946e38f46d, 0x2ff47147039046f, 0x4722d02de3002ec, 0x47432034a473391,
    0x477476393392475, 0x2ac2bc47a479478, 0x2ad2be2a02a52bd, 0x2992912982c02bf, 0x47c39447b28728c,
    0x47e39547d32134b, 0x2df3022ed30147f, 0x3973964814802d1, 0x34d32234c483482, 0x487486485484323,
    0x39b39a399398488, 0x48c48b48a48939c, 0x49149048f48e48d, 0x496495494493492, 0x25925d278264277,
    0x25527b27a265279, 0x27c24e250256252, 0x27e25a25e27d266, 0x28128026826727f, 0x241248284283282,
    0x24224a23c23e249, 0x23a23623924c24b, 0x39d498497232234, 0x32434e49a49939e, 0x39f49c49b32534f,
    0x4a049f49e49d3a0, 0x2d22e03042ee303, 0x2d32e13062ef305, 0x4a33a23a14a24a1, 0x3273513263504a4
  ],
  [
    0x3a34a84a74a64a5, 0x4aa4a93a63a53a4, 0x4af4ae4ad4ac4ab, 0x2ae2c14b24b14b0, 0x2af2c32a12a62c2,
    0x29b29229a2c52c4, 0x2c72b02c628828d, 0x2c92b12c82a22a7, 0x28e29d29329c2ca, 0x4b64b54b44b3289,
    0x3aa3a93a83a74b7, 0x4bb4ba4b94b83ab, 0x3293533283524bc, 0x35632b35532a354, 0x4c04bf4be4bd32c,
    0x3af3ae3ad3ac4c1, 0x4c54c44c34c23b0, 0x4ca4c94c84c74c6, 0x2e23082f03074cb, 0x2e330a2f13092d4,
    0x2e430c2f230b2d5, 0x2e530e2f330d2d6, 0x2e63102f430f2d7, 0x4cf4ce4cd4cc2d8, 0x4d44d34d24d14d0,
    0x4d94d84d74d64d5, 0x3b53b43b33b23b1, 0x3ba3b93b83b73b6, 0x4da3be3bd3bc3bb, 0x4df4de4dd4dc4db,
    0x4e44e34e24e14e0, 0x32d3574e74e64e5, 0x35a32f35932e358, 0x33235c33135b330, 0x35f33435e33335d,
    0x337361336360335, 0x364339363338362, 0x4eb4ea4e94e833a, 0x4f04ef4ee4ed4ec, 0x4f54f44f34f24f1
  ],
  [
    0x4fa4f94f84f74f6, 0x4ff4fe4fd4fc4fb, 0x504503502501500, 0x509508507506505, 0x50e50d50c50b50a,
    0x3c03bf51151050f, 0x3c53c43c33c23c1, 0x3ca3c93c83c73c6, 0x3cf3ce3cd3cc3cb, 0x3d43d33d23d13d0,
    0x3d93d83d73d63d5, 0x3de3dd3dc3db3da, 0x3e33e23e13e03df, 0x3e83e73e63e53e4, 0x516515514513512,
    0x51b51a519518517, 0x52051f51e51d51c, 0x525524523522521, 0x52a529528527526, 0x52f52e52d52c52b,
    0x534533532531530, 0x539538537536535, 0x53e53d53c53b53a, 0x54354254154053f, 0x548547546545544,
    0x54d54c54b54a549, 0x55255155054f54e, 0x557556555554553, 0x55c55b55a559558, 0x56156055f55e55d,
    0x566565564563562, 0x56b56a569568567, 0x57056f56e56d56c, 0x575574573572571, 0x57a579578577576,
    0x57f57e57d57c57b, 0x584583582581580, 0x589588587586585, 0x58e58d58c58b58a, 0x59359259159058f
  ],
  [
    0x12a0ff129595594, 0x12c10012b0e30f1, 0xcf0da0d40d912d, 0xf212f10112e0ca, 0x1031021311300e4,
    0x136135134133132, 0xb80ba0c10bc0c0, 0xb40c40c30bd0c2, 0x1370ae0b00b50b2, 0x1390e50f3138104,
    0xd50db13b13a105, 0x13d13c0cb0d00dc, 0xf413f13e107106, 0x1411400e70f50e6, 0x109108144143142,
    0x14614510c10b10a, 0x14b14a149148147, 0x15014f14e14d14c, 0xa109b0a0152151, 0xa309c0a2097099,
    0x930960940950a4, 0x9a0a609d0a5092, 0x9f09e0a80a7098, 0xad0ac0ab0aa0a9, 0x8908a08e08b08d,
    0x8709109008c08f, 0x153084085088086, 0x1550e80f615410d, 0xd60dd15715610e, 0x10f1580cc0d10de,
    0x15b15a0e90f7159, 0x15e15d15c111110, 0xc60be0c516015f, 0xc80bf0c70b90bb, 0xb10b70b30b60c9,
    0x1131121621610af, 0xf90ea0f8164163, 0x1151141661650eb, 0xdf16a169168167, 0xe10cd0d20e00d7
  ]
]
def genPerms10WP1 : List (List Nat) := [
  [
    0x16b0ce0d30e20d8, 0x11616f16e16d16c, 0x17011a119118117, 0xfa174173172171, 0xee0fc0ed0fb0ec,
    0x1750f00fe0ef0fd, 0x17a179178177176, 0x17f17e17d17c17b, 0x11c11b182181180, 0x12112011f11e11d,
    0x126125124123122, 0x185184183128127, 0x18a189188187186, 0x18f18e18d18c18b, 0x194193192191190,
    0x199198197196195, 0x19e19d19c19b19a, 0x1a31a21a11a019f, 0x1a81a71a61a51a4, 0x5a1ac1ab1aa1a9,
    0x5c04204705b04c, 0x3c03e05e05d04d, 0x4e05f03803a03f, 0x62061043048060, 0x6506406305004f,
    0x34031033067066, 0x3603203502f030, 0x2b02e02c02d037, 0x4906905106802a, 0x6c06b05206a044,
    0x3903b04103d040, 0x6f05405306e06d, 0x4604b04504a070, 0x75074073072071, 0x59058057056055,
    0x7a079078077076, 0x7f07e07d07c07b, 0x1c083082081080, 0x1e01301501d017, 0x1001102001f018
  ],
  [
    0x1902100e00f012, 0x24023014016022, 0x2702602501b01a, 0xa007009029028, 0xc00800b005006,
    0x100400200300d, 0x23046c1ac595000, 0x41249615253b083, 0x291d62760ad284, 0x67214450190579,
    0x4b213616051f549, 0x2ca3f647a4ad420, 0x2c50371e42bb0c9, 0x9124c2b62c00c4, 0x1a358c00d1ba247,
    0x14953207a227463, 0x26d0a427b40948d, 0x19557057e0201cd, 0x6c219447455187, 0x55152455305e20b,
    0x16813b16a516540, 0x4c542a4cb12d157, 0x4c74284c93fb47f, 0x47149e4174a04c3, 0x1ee2fe0e23103ed,
    0x2f83020dc30a041, 0x121bf254096256, 0x3f1ec2fc0e030e, 0x3060da0de30830c, 0x29d2f63003042fa,
    0x29b02e1db2970b7, 0x8823a2952990b5, 0x1a95920041b1238, 0x14f53808022d469, 0x2730aa28140f493,
    0x44d18d5760261d3, 0x15d51c546064211, 0x4774aa41d4af133, 0x1e12b80c62c73f3, 0x2b32bd0c12c2034
  ],
  [
    0xa1b724408e249, 0x4651a01a558958e, 0x7722407c229460, 0x48f14614b52f534, 0xa627d40648a40b,
    0xa12780221cf26f, 0x57258201d1ca26a, 0x18919956d57b581, 0x449459184192198, 0x7021d444452458,
    0x21606f21c06020d, 0x52855d05b208069, 0x52755c51854255a, 0x54c52154d55955b, 0x17113f17451353d,
    0x17213e17312f159, 0x154163138164170, 0x4834de4344e712a, 0x4db4e04314e43ff, 0x3ef4734a34194a4,
    0x3fe4824dd4334e6, 0x4e24304324e34e5, 0x4bc4da4df4e14dc, 0x4bb3f847c4b9424, 0x41449a4b84ba423,
    0xfe3643ea46e499, 0xf535b04b1f8348, 0x25c09a25e33f34d, 0x3450fb3610161c3, 0xf735835d0481f5,
    0x34a3503413510f2, 0x1dd2a40bb2a733c, 0x2a32a50ba2a6030, 0x61b323d08a23e, 0x4a1f73470fd363,
    0x25d33e34c0f435a, 0x3620151c225b099, 0x3443460fa0fc360, 0x35f0471f40491f6, 0xf935735c35e359
  ],
  [
    0x3560f10f60f80f3, 0x35533d34b353343, 0x34034f352354342, 0xd32e633b34934e, 0xd02e303b1e82dd,
    0x24f0932502da2df, 0x2dc0d22e500f1bc, 0xd12e22e403a1e7, 0x2de2e02db2e10cf, 0x1d828b0b128e2d9,
    0x28a28c0b028d02b, 0x11ae233085234, 0x8222f46b1ab594, 0x28341149515153a, 0x5780281d52750ac,
    0x54806621344f18f, 0x41f4b113515f51e, 0xc82c93f54794ac, 0xc32c40361e32ba, 0x24609024b2b52bf,
    0x4621a258b00c1b9, 0x48c148531079226, 0x1cc26c0a327a408, 0x18619456f57d01f, 0x20a06b218446454,
    0x53f55052355205d, 0x15616713a169515, 0x47e4c44294ca12c, 0x4c24c64274c83fa, 0x3ec47049d41649f,
    0x401ed2fd0e130f, 0x2552f73010db309, 0x30d0111be253095, 0x30b03e1eb2fb0df, 0x2f93050d90dd307,
    0xb629c2f52ff303, 0xb429a02d1da296, 0x237087239294298, 0x1aa5915930031b0, 0x8122e46846a1a8
  ],
  [
    0x15053753907f22c, 0x40e49241049414e, 0x271d42740ab282, 0x251d22720a9280, 0x44e18c18e575577,
    0x6321006521244c, 0x15e51b54551d547, 0x41e4b013215c134, 0x41c4ae3f44784ab, 0xc72c83f24764a9,
    0xc22c30351e22b9, 0x24508f24a2b42be, 0x2b70c52c600b1b8, 0x2bc0c02c10331e0, 0x1b624308d2482b2,
    0x58d58f58a590009, 0x1a41a61a11a7588, 0x46446646146719f, 0x7822507e22b45f, 0x22307b22807d22a,
    0x533535530536076, 0x14a14c14714d52e, 0x40748b40d491145, 0x48940a48e40c490, 0x1d12710a827f405,
    0x1cb26b0a2279024, 0x1d02700a727e01e, 0x1ce26e0a527c023, 0x1c92690a0277021, 0x57c58457458701c,
    0x58358557358656e, 0x56c57a57f571580, 0x18519319b18b19e, 0x19719a19c18a19d, 0x45e183191196188,
    0x45d44545345b44b, 0x44845745a45c44a, 0x75222443451456, 0x21707221f06220f, 0x7422105c20906a
  ],
  [
    0x21e07322006120e, 0x5f20c06e21b071, 0x20706821506d21a, 0x54456252d56b05a, 0x55f56452a56851a,
    0x51453e54e52254f, 0x51954356152c56a, 0x56652952b567569, 0x55855e563565560, 0x557517541555526,
    0x52054b554556525, 0x14418251253c54a, 0x14117f13115b179, 0x16513916617617b, 0x17814318112b155,
    0x14217e18013015a, 0x17a17c17717d140, 0x15816c13d16f175, 0x16b16d13c16e12e, 0x129153161137162,
    0x4044884f5442511, 0x4a84ec4fa439508, 0x50e3f14754a641b, 0x50a4014854f243f, 0x4ee4fe43643b505,
    0x4264c14e94f74fd, 0x4254c03f947d4be, 0x49b41549c4bd4bf, 0x4f44415103eb46f, 0x4f9438507403487,
    0x4744a541a4a74eb, 0x43e44050d50f3f0, 0x4844024864f14f3, 0x50950b50650c400, 0x43a43c43743d504,
    0x4f85004f0503435, 0x4ff5014ef5024ea, 0x4e84f64fb4ed4fc, 0x3fd4814d042f4d9, 0x4a24cd4d242c4d6
  ]
]
def genPerms10WP2 : List (List Nat) := [
  [
    0x4d83ee4724a1418, 0x4d73fc4804cf42e, 0x4ce4d442b42d4d5, 0x4224b74cc4d14d3, 0x4214b63f747b4b4,
    0x4974134984b34b5, 0x38e1283e83e946d, 0x39c10c3cc059206, 0x1c826309f268372, 0x1fd38511f3df01b,
    0x1031113c33d1050, 0x3693933a43773a6, 0x321df2ab0bf2b1, 0x2422a92ad0bd2af, 0x3e50081b524008c,
    0x3c905620338b125, 0x9c26536f399109, 0x3dc3e10181c5260, 0x1ff38238711c121, 0x3c53d504d1fa052,
    0x1051153c03ce3d4, 0x37b3b010010e114, 0x37a3af36b3953ad, 0x39f3743a03ac3ae, 0x2eb0d82f4366390,
    0x2ed0d52f103d1ea, 0x1bd2510942522e8, 0x1e92ea0d72f3010, 0xd40d62f02f203c, 0x2e72ec2ee2e92ef,
    0x2c1d92900b3293, 0x23628f2910b2292, 0x3e70021af235086, 0x3cb05820538d127, 0x9e26737139b10b,
    0x11e3de01a1c7262, 0x3c23d004f1fc384, 0x3a33763a5102110, 0x2aa0be2b0368392, 0x2ac0bc2ae0311de
  ],
  [
    0x1b423f08b2412a8, 0x1241263e43e6007, 0x20205720438a38c, 0x10810a3c83ca055, 0x26636e39837039a,
    0x2640191c626109d, 0x3e30171c425f09b, 0x1233db3e03e23dd, 0x38911b12012211d, 0x201381386388383,
    0x5320004e1fb054, 0x3da04c1f90511fe, 0x3d93c13cf3d73c7, 0x3c43d33d63d83c6, 0x10711a3bf3cd3d2,
    0x10611910110f117, 0x112104113116118, 0x3b53803be0ff10d, 0x3b737d3bb36d397, 0x3913a13753a23b2,
    0x3963b437f3bd367, 0x37c37e3ba3bc36c, 0x3b13b63b83b33b9, 0x36a3943a83793ab, 0x39e3a73a93783aa,
    0x33a36538f39d373, 0x3310461f331e0f0, 0x9825a3153230e7, 0xed3370141c1258, 0x32e3330431f031b,
    0x3263173270e40e9, 0x29f0b92a2312320, 0x2a00b82a102f1dc, 0x1b223b08923c29e, 0x1f231d0ef339005,
    0x3143220e6330045, 0x131c0257097259, 0x31c0ec0ee336338, 0x421ef0441f131a, 0x32d33233432f335
  ],
  [
    0xe30e80ea0e50eb, 0x31332132931932c, 0x32532832a31832b, 0x2d831131f324316, 0x2d50391e62cf0ce,
    0x9224e2cc2d10cb, 0xcd2d700e1bb24d, 0x2d42d60381e52ce, 0x2d22cd2d30ca0cc, 0x2860af2892cb2d0,
    0x2870ae28802a1d7, 0x1ad231084232285, 0x0
  ]
]
def genPerms10W : List (List Nat) := concatLists [genPerms10WP0, genPerms10WP1, genPerms10WP2]
def ekrSpec10_0 : List Nat × Nat × List Nat := ([
    0xc914a452064a452, 0x81929148000e828, 0x32452004a452914, 0x5540f82520ca, 0x400000000007ffe, 0x1902948a40c140a,
    0x903252290001f05, 0x2948a40c948a522, 0x252290001d05192, 0x519290651922903, 0x7c122948a40078, 0x4a5294800f82aa,
    0x5555540007ffe00, 0xfff800000000015, 0x1fffffff, 0x0, 0x948a40000000000, 0x1d051900948a400,
    0xa52290305001000, 0xa4194648a400948, 0xfffc000aa81f04, 0x828148000000000, 0x3e0a3205291481, 0x2452064a45200
  ], 408, [
    0x0, 0x1000, 0x400000000, 0x0, 0x0, 0x2000000008080,
    0x0, 0x0, 0x200000, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000022000000c,
    0x20228000, 0xc000, 0x0, 0x101000000000000, 0x40000000, 0x0
  ])
def ekrSpec10_1 : List Nat × Nat × List Nat := ([
    0xc914a452064a452, 0x81929148000e828, 0x32452024a452914, 0x5540f82520ca, 0x400000000007ffe, 0x1902948a40c140a,
    0x903252290001f05, 0x2948a40c948a522, 0x252290001d05192, 0x519290651922903, 0x7c122948a40078, 0x4a5294800f82aa,
    0x5555540007ffe00, 0xfff800000000015, 0x1fffffff, 0x0, 0x948a40000000000, 0x1d051900948a400,
    0xa52290305001000, 0xa4194648a400948, 0xfffc000aa81f04, 0x828148000000000, 0x3e0a3205291481, 0x2452064a45200
  ], 409, [
    0x0, 0x1000, 0x400000000, 0x0, 0x0, 0x2000000008080,
    0x0, 0x0, 0x200000, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000022000000c,
    0x20228000, 0xc000, 0x0, 0x101000000000000, 0x40000000, 0x0
  ])
def ekrSpec10_2 : List Nat × Nat × List Nat := ([
    0xc914a452064a452, 0x81929148000e828, 0x32452004a452914, 0x5540f82520ca, 0x400000000007ffe, 0x1902948000c140a,
    0x903252290001f05, 0x2948a40c948a522, 0x252290001d05192, 0x519290651922903, 0x7c122948a40078, 0x4a5294800f82aa,
    0x5555540007ffe00, 0xfff800000000015, 0x1fffffff, 0x0, 0x148a40000000000, 0x1d0019009480000,
    0xa52290305001000, 0xa41946480000148, 0xfffc000aa81f04, 0x28048000000000, 0x3e0a3201290000, 0x2452064a45200
  ], 388, [
    0x0, 0x1000, 0x600000000, 0x0, 0x0, 0x20000a0008080,
    0x0, 0x0, 0x200000, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x800000000000000, 0x2050022000a40c,
    0x20228000, 0xa40c800, 0x0, 0x901100000000000, 0x44001481, 0x0
  ])
def ekrSpec10_3 : List Nat × Nat × List Nat := ([
    0xc914a452064a452, 0x81929148000e828, 0x32452004a452914, 0x5540f82520ca, 0x400000000007ffe, 0x1902948040c140a,
    0x903252290001f05, 0x2948a40c948a522, 0x252290001d05192, 0x519290651922903, 0x7c122948a40078, 0x4a5294800f82aa,
    0x5555540007ffe00, 0xfff800000000015, 0x1fffffff, 0x0, 0x148a40000000000, 0x1d0019009480000,
    0xa52290305001000, 0xa41946480000148, 0xfffc000aa81f04, 0x28048000000000, 0x3e0a3201290000, 0x2452064a45200
  ], 389, [
    0x0, 0x1000, 0x600000000, 0x0, 0x0, 0x20000a0008080,
    0x0, 0x0, 0x200000, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x800000000000000, 0x2050022000a40c,
    0x20228000, 0xa40c800, 0x0, 0x901100000000000, 0x44001481, 0x0
  ])
def ekrSpec10_4 : List Nat × Nat × List Nat := ([
    0xc904a452064a452, 0x81929148000e828, 0x32452004a452914, 0x5540f825200a, 0x400000000007f4a, 0x190094800001402,
    0x903252290001f05, 0x948a40c948a522, 0x252290001d05192, 0x519290651922903, 0x7c122948a40078, 0x4a5294800f82aa,
    0x5555540007ffe00, 0xfff800000000015, 0x1fffffff, 0x0, 0x148a40000000000, 0x1d0019009480000,
    0xa52290000000000, 0x241946480000148, 0xfffc000aa81f04, 0x28048000000000, 0x3e0a3201290000, 0x2452064a01200
  ], 368, [
    0x1000000000000, 0x1000, 0x600000000, 0xc0, 0xb4, 0x22000a40c8088,
    0x0, 0x200000000000000, 0x200000, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x800000000000000, 0x2050022000a40c,
    0x325229000, 0xa40c800, 0x0, 0x901100000000000, 0x44001481, 0x44000
  ])
def ekrSpec10_5 : List Nat × Nat × List Nat := ([
    0xc904a452064a452, 0x81929148000e828, 0x32452004a452914, 0x5540f825200a, 0x400000000007f4a, 0x190094800001402,
    0x903252290001f05, 0x948a40c948a522, 0x252290001d05192, 0x519290651922903, 0x7c122948a40078, 0x4a5294800f82aa,
    0x5555540007ffe00, 0xfff800000000015, 0x1fffffff, 0x0, 0x148a40000000000, 0x1d0019009480000,
    0xa52290000000000, 0xa41946480000148, 0xfffc000aa81f04, 0x28048000000000, 0x3e0a3201290000, 0x2452064a01200
  ], 369, [
    0x1000000000000, 0x1000, 0x600000000, 0xc0, 0xb4, 0x22000a40c8088,
    0x0, 0x200000000000000, 0x200000, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x800000000000000, 0x2050022000a40c,
    0x325229000, 0xa40c800, 0x0, 0x901100000000000, 0x44001481, 0x44000
  ])
def ekrSpec10_6 : List Nat × Nat × List Nat := ([
    0xc904a452064a452, 0x81928048000e828, 0x32452000a452914, 0x5440f825200a, 0x400000000007f4a, 0x190094800001402,
    0x903250090001f05, 0x948a40c948a522, 0x250090001d05192, 0x519290651922903, 0x7c122948a40078, 0x4a5294800f82aa,
    0x5555540007ffe00, 0xfff800000000015, 0x1fffffff, 0x0, 0x140240000000000, 0x18009480000,
    0x252290000000000, 0x200146480000140, 0xfffc000aa81f04, 0x28048000000000, 0x3e0a3201290000, 0x2452064a01200
  ], 348, [
    0x1000000000000, 0x11000001000, 0x600000000, 0x100000000c0, 0xb4, 0x22000a40c8088,
    0x2200000000, 0x200000000000000, 0x2200000200000, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x808800000000000, 0x1f050122000a40c,
    0x800000325229000, 0x84180000a40c808, 0x0, 0x901100000000000, 0x44001481, 0x44000
  ])
def ekrSpec10_7 : List Nat × Nat × List Nat := ([
    0xc904a452064a452, 0x81928048000e828, 0x32452004a452914, 0x5440f825200a, 0x400000000007f4a, 0x190094800001402,
    0x903250090001f05, 0x948a40c948a522, 0x250090001d05192, 0x519290651922903, 0x7c122948a40078, 0x4a5294800f82aa,
    0x5555540007ffe00, 0xfff800000000015, 0x1fffffff, 0x0, 0x140240000000000, 0x18009480000,
    0x252290000000000, 0x200146480000140, 0xfffc000aa81f04, 0x28048000000000, 0x3e0a3201290000, 0x2452064a01200
  ], 349, [
    0x1000000000000, 0x11000001000, 0x600000000, 0x100000000c0, 0xb4, 0x22000a40c8088,
    0x2200000000, 0x200000000000000, 0x2200000200000, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x808800000000000, 0x1f050122000a40c,
    0x800000325229000, 0x84180000a40c808, 0x0, 0x901100000000000, 0x44001481, 0x44000
  ])
def ekrSpec10_8 : List Nat × Nat × List Nat := ([
    0xc904a452064a452, 0x81928048000e828, 0x324520002452914, 0x5440e825200a, 0x400000000007f4a, 0x190094800001402,
    0x903250090001f05, 0x948a40c948a522, 0x250090001d05192, 0x519290651922903, 0x7c122948a40078, 0x4a5294800f82aa,
    0x5555540007ffe00, 0xddf800000000015, 0x1fffffff, 0x0, 0x140240000000000, 0x1400000,
    0x252000000000000, 0x200146400000140, 0xfe94000a881f04, 0x8048000000000, 0x3a0a3201280000, 0x2452064a01200
  ], 328, [
    0x1000000000000, 0x11000001000, 0x648000000, 0x100100000c0, 0xb4, 0x22000a40c8088,
    0x2200000000, 0x200000000000000, 0x2200000200000, 0x0, 0x0, 0x0,
    0x0, 0x220000000000000, 0x0, 0x0, 0x808800000000000, 0x1f051122808a40c,
    0x800290325229000, 0x84180008a40c808, 0x1680000200000, 0x921100000000000, 0x4000044011481, 0x44000
  ])
def ekrSpec10_9 : List Nat × Nat × List Nat := ([
    0xc904a452064a452, 0x81928048000e828, 0x324520002452914, 0x5440e825200a, 0x400000000007f4a, 0x190094800001402,
    0x903250090001f05, 0x948a40c948a522, 0x250090001d05192, 0x519290651922903, 0x7c122948a40078, 0x4a5294800f82aa,
    0x5555540007ffe00, 0xddf800000000015, 0x1fffffff, 0x0, 0x140240000000000, 0x8001400000,
    0x252000000000000, 0x200146400000140, 0xfe94000a881f04, 0x8048000000000, 0x3a0a3201280000, 0x2452064a01200
  ], 329, [
    0x1000000000000, 0x11000001000, 0x648000000, 0x100100000c0, 0xb4, 0x22000a40c8088,
    0x2200000000, 0x200000000000000, 0x2200000200000, 0x0, 0x0, 0x0,
    0x0, 0x220000000000000, 0x0, 0x0, 0x808800000000000, 0x1f051122808a40c,
    0x800290325229000, 0x84180008a40c808, 0x1680000200000, 0x921100000000000, 0x4000044011481, 0x44000
  ])
def ekrSpec10_10 : List Nat × Nat × List Nat := ([
    0xc804a452064a452, 0x81928048000e828, 0x324000002412914, 0x5440e821000a, 0x400000000007742, 0x190094000000402,
    0x903250090001d05, 0x948a40c948a522, 0x250090001d05190, 0x519290651922903, 0x7c122948a40078, 0x4a5294800e82aa,
    0x5555540007ffe00, 0xddf800000000015, 0x1fffffff, 0x0, 0x40240000000000, 0x1400000,
    0x250000000000000, 0x200146400000040, 0xee84000a881d04, 0x8048000000000, 0x3a0a3201280000, 0x2452064a01200
  ], 308, [
    0x11000000000000, 0x11000001000, 0x520648040000, 0x100100420c0, 0x8bc, 0x22008a40c9088,
    0x2200000200, 0x200000000000000, 0x2200000200002, 0x0, 0x0, 0x10000,
    0x0, 0x220000000000000, 0x0, 0x0, 0x908800000000000, 0x1f051922808a40c,
    0x802290325229000, 0x84180008a40c908, 0x11780000200000, 0x921100000000000, 0x4000044011481, 0x44000
  ])
def ekrSpec10_11 : List Nat × Nat × List Nat := ([
    0xc804a452064a452, 0x81928048000e828, 0x324000002412914, 0x5440e821000a, 0x400000000007742, 0x190094000000402,
    0x903250090001d05, 0x948a40c948a522, 0x250090001d05190, 0x519290651922903, 0x7c122948a40078, 0x4a5294800e82aa,
    0x5555540007ffe00, 0xddf800000000015, 0x1fffffff, 0x0, 0x40240000000000, 0x1400000,
    0x250000000000000, 0x200146400000040, 0xee84000a881f04, 0x8048000000000, 0x3a0a3201280000, 0x2452064a01200
  ], 309, [
    0x11000000000000, 0x11000001000, 0x520648040000, 0x100100420c0, 0x8bc, 0x22008a40c9088,
    0x2200000200, 0x200000000000000, 0x2200000200002, 0x0, 0x0, 0x10000,
    0x0, 0x220000000000000, 0x0, 0x0, 0x908800000000000, 0x1f051922808a40c,
    0x802290325229000, 0x84180008a40c908, 0x11780000200000, 0x921100000000000, 0x4000044011481, 0x44000
  ])
def ekrSpec10_12 : List Nat × Nat × List Nat := ([
    0xc804a452064a452, 0x81928048000e828, 0x320000002012914, 0x5440e821000a, 0x400000000007742, 0x180014000000000,
    0x903050010001d00, 0x948a40c948a522, 0x250090001d05190, 0x519290651922903, 0x7c122948a40078, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xddf800000000015, 0x1fffffff, 0x0, 0x40240000000000, 0x400000,
    0x250000000000000, 0x200146400000040, 0xee84000a881d04, 0x8000000000, 0x3a003000280000, 0x2452060a00200
  ], 288, [
    0x11000000000000, 0x11000001000, 0x4520648440000, 0x100100420c0, 0x8bc, 0x122808a40c9488,
    0x202280000205, 0x200000000000000, 0x2200000200002, 0x0, 0x0, 0x1000010000,
    0x0, 0x220000000000000, 0x0, 0x0, 0x908800000000000, 0x1f051922908a40c,
    0x802290325229000, 0x84180008a40c908, 0x11780000200200, 0x929140000000000, 0x40a0245011481, 0x4045000
  ])
def ekrSpec10_13 : List Nat × Nat × List Nat := ([
    0xc804a452064a452, 0x81928048000e828, 0x320000002012914, 0x5440e821000a, 0x400000000007742, 0x180014000000002,
    0x903050010001d00, 0x948a40c948a522, 0x250090001d05190, 0x519290651922903, 0x7c122948a40078, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xddf800000000015, 0x1fffffff, 0x0, 0x40240000000000, 0x400000,
    0x250000000000000, 0x200146400000040, 0xee84000a881d04, 0x8000000000, 0x3a003000280000, 0x2452060a00200
  ], 289, [
    0x11000000000000, 0x11000001000, 0x4520648440000, 0x100100420c0, 0x8bc, 0x122808a40c9488,
    0x202280000205, 0x200000000000000, 0x2200000200002, 0x0, 0x0, 0x1000010000,
    0x0, 0x220000000000000, 0x0, 0x0, 0x908800000000000, 0x1f051922908a40c,
    0x802290325229000, 0x84180008a40c908, 0x11780000200200, 0x929140000000000, 0x40a0245011481, 0x4045000
  ])
def ekrSpec10_14 : List Nat × Nat × List Nat := ([
    0xc804a452064a452, 0x818280080000000, 0x320000002012914, 0x5440e821000a, 0x400000000007742, 0x180014000000000,
    0x903050010001d00, 0x948a40c948a522, 0x50010000000190, 0x519290651922903, 0x7c122948a40078, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xdd3800000000015, 0x1fffffcf, 0x0, 0x40240000000000, 0x400000,
    0x250000000000000, 0x200146400000040, 0xee84000a881d04, 0x8000000000, 0x3a003000280000, 0x2452060a00200
  ], 268, [
    0x11000000000000, 0x101140000f028, 0x4520648440000, 0x100100420c0, 0x8bc, 0x122808a40c948a,
    0x202280000205, 0x200000000000000, 0x202280001f05002, 0x0, 0x0, 0x1000010000,
    0x0, 0x22c000000000000, 0x30, 0x0, 0x908800000000000, 0x1f051922908a40c,
    0x802290325229000, 0x84180008a40c908, 0x11780000200200, 0x929140000000000, 0x40a0245011481, 0x4045000
  ])
def ekrSpec10_15 : List Nat × Nat × List Nat := ([
    0xc804a452064a452, 0x818280080000800, 0x320000002012914, 0x5440e821000a, 0x400000000007742, 0x180014000000000,
    0x903050010001d00, 0x948a40c948a522, 0x50010000000190, 0x519290651922903, 0x7c122948a40078, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xdd3800000000015, 0x1fffffcf, 0x0, 0x40240000000000, 0x400000,
    0x250000000000000, 0x200146400000040, 0xee84000a881d04, 0x8000000000, 0x3a003000280000, 0x2452060a00200
  ], 269, [
    0x11000000000000, 0x101140000f028, 0x4520648440000, 0x100100420c0, 0x8bc, 0x122808a40c948a,
    0x202280000205, 0x200000000000000, 0x202280001f05002, 0x0, 0x0, 0x1000010000,
    0x0, 0x22c000000000000, 0x30, 0x0, 0x908800000000000, 0x1f051922908a40c,
    0x802290325229000, 0x84180008a40c908, 0x11780000200200, 0x929140000000000, 0x40a0245011481, 0x4045000
  ])
def ekrSpec10_16 : List Nat × Nat × List Nat := ([
    0x804a452004a452, 0x818280080000000, 0x320000002012914, 0x5440e821000a, 0x400000000007742, 0x180014000000000,
    0x903050010001d00, 0x948a400948a522, 0x50010000000010, 0x519290651922903, 0x7c122948a40000, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xdd3800000000015, 0x1fffffcf, 0x0, 0x40240000000000, 0x400000,
    0x250000000000000, 0x146400000000, 0xee84000a881d00, 0x8000000000, 0x3a003000280000, 0x2452000000000
  ], 248, [
    0xc11000000600000, 0x101140000f828, 0x4520648440000, 0x100100420c0, 0x8bc, 0x122808a40c948a,
    0x202280000205, 0x2000000c0000000, 0x202280001f05182, 0x0, 0x78, 0x1000010000,
    0x0, 0x22c000000000000, 0x30, 0x0, 0x908800000000000, 0x1f051922908a40c,
    0x802290325229000, 0xa4180008a40c908, 0x11780000200204, 0x929140000000000, 0x40a0245011481, 0x64a45200
  ])
def ekrSpec10_17 : List Nat × Nat × List Nat := ([
    0x804a452004a452, 0x818280080000000, 0x320000002012914, 0x5440e821000a, 0x400000000007742, 0x180014000000000,
    0x903050010001d00, 0x948a400948a522, 0x50010000000010, 0x519290651922903, 0x7c122948a40000, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xdd3800000000015, 0x1fffffcf, 0x0, 0x40240000000000, 0x400000,
    0x250000000000000, 0x146400000040, 0xee84000a881d00, 0x8000000000, 0x3a003000280000, 0x2452000000000
  ], 249, [
    0xc11000000600000, 0x101140000f828, 0x4520648440000, 0x100100420c0, 0x8bc, 0x122808a40c948a,
    0x202280000205, 0x2000000c0000000, 0x202280001f05182, 0x0, 0x78, 0x1000010000,
    0x0, 0x22c000000000000, 0x30, 0x0, 0x908800000000000, 0x1f051922908a40c,
    0x802290325229000, 0xa4180008a40c908, 0x11780000200204, 0x929140000000000, 0x40a0245011481, 0x64a45200
  ])
def ekrSpec10_18 : List Nat × Nat × List Nat := ([
    0x804a452004a452, 0x800000000000000, 0x320000002012914, 0xe821000a, 0x400000000007742, 0x180014000000000,
    0x900000000001d00, 0x948a400948a522, 0x10, 0x519290651922900, 0x7c122948a40000, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xdd3800000000015, 0x1fffffcf, 0x0, 0x240000000000, 0x400000,
    0x250000000000000, 0x146400000000, 0xee84000a881d00, 0x8000000000, 0x3a003000280000, 0x2452000000000
  ], 228, [
    0xc11000000600000, 0x1929148000f828, 0x4520648440000, 0x5500100420c0, 0x8bc, 0x122808a40c948a,
    0x3252290000205, 0x2000000c0000000, 0x252290001f05182, 0x3, 0x78, 0x1000010000,
    0x0, 0x22c000000000000, 0x30, 0x0, 0x948800000000000, 0x1f051922908a40c,
    0x802290325229000, 0xa4180008a40c948, 0x11780000200204, 0x929140000000000, 0x40a0245011481, 0x64a45200
  ])
def ekrSpec10_19 : List Nat × Nat × List Nat := ([
    0x804a452004a452, 0x800000000000000, 0x320000002012914, 0x40e821000a, 0x400000000007742, 0x180014000000000,
    0x900000000001d00, 0x948a400948a522, 0x10, 0x519290651922900, 0x7c122948a40000, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xdd3800000000015, 0x1fffffcf, 0x0, 0x240000000000, 0x400000,
    0x250000000000000, 0x146400000000, 0xee84000a881d00, 0x8000000000, 0x3a003000280000, 0x2452000000000
  ], 229, [
    0xc11000000600000, 0x1929148000f828, 0x4520648440000, 0x5500100420c0, 0x8bc, 0x122808a40c948a,
    0x3252290000205, 0x2000000c0000000, 0x252290001f05182, 0x3, 0x78, 0x1000010000,
    0x0, 0x22c000000000000, 0x30, 0x0, 0x948800000000000, 0x1f051922908a40c,
    0x802290325229000, 0xa4180008a40c948, 0x11780000200204, 0x929140000000000, 0x40a0245011481, 0x64a45200
  ])
def ekrSpec10_20 : List Nat × Nat × List Nat := ([
    0x804a4520002452, 0x800000000000000, 0x320000002012914, 0x21000a, 0x400000000007742, 0x180014000000000,
    0x900000000001d00, 0x948a400048a522, 0x10, 0x1290651922900, 0x7c122948a40000, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xd2800000000015, 0x1ffffcca, 0x0, 0x240000000000, 0x400000,
    0x250000000000000, 0x146400000000, 0xee84000a881d00, 0x8000000000, 0x3a003000280000, 0x2452000000000
  ], 208, [
    0xc11000000640000, 0x1929148000f828, 0x4520648440000, 0x5540f80420c0, 0x8bc, 0x122808a40c948a,
    0x3252290000205, 0x2000000c9000000, 0x252290001f05182, 0x518000000000003, 0x78, 0x1000010000,
    0x0, 0xf2d000000000000, 0x335, 0x0, 0x948800000000000, 0x1f051922908a40c,
    0x802290325229000, 0xa4180008a40c948, 0x11780000200204, 0x929140000000000, 0x40a0245011481, 0x64a45200
  ])
def ekrSpec10_21 : List Nat × Nat × List Nat := ([
    0x804a452000a452, 0x800000000000000, 0x320000002012914, 0x21000a, 0x400000000007742, 0x180014000000000,
    0x900000000001d00, 0x948a400048a522, 0x10, 0x1290651922900, 0x7c122948a40000, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xd2800000000015, 0x1ffffcca, 0x0, 0x240000000000, 0x400000,
    0x250000000000000, 0x146400000000, 0xee84000a881d00, 0x8000000000, 0x3a003000280000, 0x2452000000000
  ], 209, [
    0xc11000000640000, 0x1929148000f828, 0x4520648440000, 0x5540f80420c0, 0x8bc, 0x122808a40c948a,
    0x3252290000205, 0x2000000c9000000, 0x252290001f05182, 0x518000000000003, 0x78, 0x1000010000,
    0x0, 0xf2d000000000000, 0x335, 0x0, 0x948800000000000, 0x1f051922908a40c,
    0x802290325229000, 0xa4180008a40c948, 0x11780000200204, 0x929140000000000, 0x40a0245011481, 0x64a45200
  ])
def ekrSpec10_22 : List Nat × Nat × List Nat := ([
    0x804a4520002452, 0x800000000000000, 0x320000002012914, 0x21000a, 0x400000000007742, 0x180014000000000,
    0x900000000001d00, 0x948a400048a522, 0x10, 0x1290651922900, 0x7c122948a40000, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xd2800000000015, 0x1ffffcca, 0x0, 0x240000000000, 0x0,
    0x250000000000000, 0x6000000000, 0xee840000001d00, 0x0, 0x0, 0x2400000000000
  ], 188, [
    0xc11000000648000, 0x1929148000f828, 0x4520648440000, 0x5540f80420c0, 0x8bc, 0x122808a40c948a,
    0x3252290000205, 0x2000000c9000000, 0x252290001f05182, 0x518000000000003, 0x78, 0x1000010000,
    0x0, 0xf2d000000000000, 0x335, 0x0, 0x948800000000000, 0x1f051922948a40c,
    0x802290325229000, 0xa4190048a40c948, 0x1178000aa80204, 0x929148000000000, 0x3e0a3245291481, 0x52064a45200
  ])
def ekrSpec10_23 : List Nat × Nat × List Nat := ([
    0x804a4520002452, 0x800000000000000, 0x320000002012914, 0x21000a, 0x400000000007742, 0x180014000000000,
    0x900000000001d00, 0x948a400048a522, 0x10, 0x1290651922900, 0x7c122948a40000, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xd2800000000015, 0x1ffffcca, 0x0, 0x240000000000, 0x0,
    0x250000000000000, 0x46000000000, 0xee840000001d00, 0x0, 0x0, 0x2400000000000
  ], 189, [
    0xc11000000648000, 0x1929148000f828, 0x4520648440000, 0x5540f80420c0, 0x8bc, 0x122808a40c948a,
    0x3252290000205, 0x2000000c9000000, 0x252290001f05182, 0x518000000000003, 0x78, 0x1000010000,
    0x0, 0xf2d000000000000, 0x335, 0x0, 0x948800000000000, 0x1f051922948a40c,
    0x802290325229000, 0xa4190048a40c948, 0x1178000aa80204, 0x929148000000000, 0x3e0a3245291481, 0x52064a45200
  ])
def ekrSpec10_24 : List Nat × Nat × List Nat := ([
    0x804a4520002452, 0x0, 0x320000002012900, 0x21000a, 0x7742, 0x0,
    0x0, 0x948a400048a520, 0x10, 0x1290651920000, 0x7c122948a40000, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xd2800000000015, 0x1ffffcca, 0x0, 0x40000000000, 0x0,
    0x50000000000000, 0x6000000000, 0xee840000001d00, 0x0, 0x0, 0x2400000000000
  ], 168, [
    0xc11000000648000, 0x1929148000f828, 0x4520648440014, 0x5540f80420c0, 0x4000000000008bc, 0x1922948a40c948a,
    0x903252290001f05, 0x2000000c9000002, 0x252290001f05182, 0x518000000002903, 0x78, 0x1000010000,
    0x0, 0xf2d000000000000, 0x335, 0x0, 0x948a00000000000, 0x1f051922948a40c,
    0xa02290325229000, 0xa4194048a40c948, 0x1178000aa80204, 0x929148000000000, 0x3e0a3245291481, 0x52064a45200
  ])
def ekrSpec10_25 : List Nat × Nat × List Nat := ([
    0x804a4520002452, 0x800000000000000, 0x320000002012900, 0x21000a, 0x7742, 0x0,
    0x0, 0x948a400048a520, 0x10, 0x1290651920000, 0x7c122948a40000, 0x4a5284800e82aa,
    0x5555540007ffe00, 0xd2800000000015, 0x1ffffcca, 0x0, 0x40000000000, 0x0,
    0x50000000000000, 0x6000000000, 0xee840000001d00, 0x0, 0x0, 0x2400000000000
  ], 169, [
    0xc11000000648000, 0x1929148000f828, 0x4520648440014, 0x5540f80420c0, 0x4000000000008bc, 0x1922948a40c948a,
    0x903252290001f05, 0x2000000c9000002, 0x252290001f05182, 0x518000000002903, 0x78, 0x1000010000,
    0x0, 0xf2d000000000000, 0x335, 0x0, 0x948a00000000000, 0x1f051922948a40c,
    0xa02290325229000, 0xa4194048a40c948, 0x1178000aa80204, 0x929148000000000, 0x3e0a3245291481, 0x52064a45200
  ])
def ekrSpec10_26 : List Nat × Nat × List Nat := ([
    0x4a4000002452, 0x0, 0x320000002012900, 0xa, 0x7742, 0x0,
    0x0, 0x9480000048a520, 0x0, 0x1290651920000, 0x7c120048000000, 0x4a5284800e82aa,
    0x5510440007ffe00, 0xd2800000000015, 0x1ffffcca, 0x0, 0x40000000000, 0x0,
    0x50000000000000, 0x6000000000, 0xee840000001d00, 0x0, 0x0, 0x2400000000000
  ], 148, [
    0xc91000520648000, 0x81929148000f828, 0x4520648440014, 0x5540f82520c0, 0x4000000000008bc, 0x1922948a40c948a,
    0x903252290001f05, 0x2000a40c9000002, 0x252290001f05192, 0x518000000002903, 0x2900a40078, 0x1000010000,
    0x4500000000000, 0xf2d000000000000, 0x335, 0x0, 0x948a00000000000, 0x1f051922948a40c,
    0xa02290325229000, 0xa4194048a40c948, 0x1178000aa80204, 0x929148000000000, 0x3e0a3245291481, 0x52064a45200
  ])
def ekrSpec10_27 : List Nat × Nat × List Nat := ([
    0x4a4000002452, 0x0, 0x320000002012900, 0xa, 0x7742, 0x0,
    0x0, 0x9480000048a520, 0x0, 0x1290651920000, 0x7c120048000000, 0x4a5284800e82aa,
    0x5510540007ffe00, 0xd2800000000015, 0x1ffffcca, 0x0, 0x40000000000, 0x0,
    0x50000000000000, 0x6000000000, 0xee840000001d00, 0x0, 0x0, 0x2400000000000
  ], 149, [
    0xc91000520648000, 0x81929148000f828, 0x4520648440014, 0x5540f82520c0, 0x4000000000008bc, 0x1922948a40c948a,
    0x903252290001f05, 0x2000a40c9000002, 0x252290001f05192, 0x518000000002903, 0x2900a40078, 0x1000010000,
    0x4500000000000, 0xf2d000000000000, 0x335, 0x0, 0x948a00000000000, 0x1f051922948a40c,
    0xa02290325229000, 0xa4194048a40c948, 0x1178000aa80204, 0x929148000000000, 0x3e0a3245291481, 0x52064a45200
  ])
def ekrSpec10_28 : List Nat × Nat × List Nat := ([
    0xa4000002452, 0x0, 0x320000002012900, 0x0, 0x0, 0x0,
    0x0, 0x1480000048a520, 0x0, 0x1290651920000, 0x7c120048000000, 0x4a5284800e82aa,
    0x5510440007ffe00, 0x10800000000015, 0x1fd2fcc2, 0x0, 0x40000000000, 0x0,
    0x50000000000000, 0x6000000000, 0xee840000001d00, 0x0, 0x0, 0x2400000000000
  ], 128, [
    0xc91400520648000, 0x81929148000f828, 0x4520648440014, 0x5540f82520ca, 0x400000000007ffc, 0x1922948a40c948a,
    0x903252290001f05, 0x2800a40c9000002, 0x252290001f05192, 0x518000000002903, 0x2900a40078, 0x1000010000,
    0x4510000000000, 0xfef000000000000, 0x2d033d, 0x0, 0x948a00000000000, 0x1f051922948a40c,
    0xa02290325229000, 0xa4194048a40c948, 0x1178000aa80204, 0x929148000000000, 0x3e0a3245291481, 0x52064a45200
  ])
def ekrSpec10_29 : List Nat × Nat × List Nat := ([
    0xa4000002452, 0x0, 0x320000002012900, 0x0, 0x2, 0x0,
    0x0, 0x1480000048a520, 0x0, 0x1290651920000, 0x7c120048000000, 0x4a5284800e82aa,
    0x5510440007ffe00, 0x10800000000015, 0x1fd2fcc2, 0x0, 0x40000000000, 0x0,
    0x50000000000000, 0x6000000000, 0xee840000001d00, 0x0, 0x0, 0x2400000000000
  ], 129, [
    0xc91400520648000, 0x81929148000f828, 0x4520648440014, 0x5540f82520ca, 0x400000000007ffc, 0x1922948a40c948a,
    0x903252290001f05, 0x2800a40c9000002, 0x252290001f05192, 0x518000000002903, 0x2900a40078, 0x1000010000,
    0x4510000000000, 0xfef000000000000, 0x2d033d, 0x0, 0x948a00000000000, 0x1f051922948a40c,
    0xa02290325229000, 0xa4194048a40c948, 0x1178000aa80204, 0x929148000000000, 0x3e0a3245291481, 0x52064a45200
  ])
def ekrSpec10_30 : List Nat × Nat × List Nat := ([
    0x24000002412, 0x0, 0x20000002012900, 0x0, 0x0, 0x0,
    0x0, 0x4800000482520, 0x0, 0x1290051920000, 0x7c120048000000, 0x4a5284800002aa,
    0x5510440007f4a00, 0x10800000000015, 0x1fd2fcc2, 0x0, 0x40000000000, 0x0,
    0x40000000000000, 0x6000000000, 0x2e840000001d00, 0x0, 0x0, 0x2000000000000
  ], 108, [
    0xc91480520648040, 0x81929148000f828, 0x304520648440014, 0x5540f82520ca, 0x400000000007ffe, 0x1922948a40c948a,
    0x903252290001f05, 0x2900a40c9008002, 0x252290001f05192, 0x518000600002903, 0x2900a40078, 0x10000f8000,
    0x451000000b400, 0xfef000000000000, 0x2d033d, 0x0, 0x948a00000000000, 0x1f051922948a40c,
    0xa12290325229000, 0xa4194048a40c948, 0x9178000aa80204, 0x929148000000000, 0x3e0a3245291481, 0x452064a45200
  ])
def ekrSpec10_31 : List Nat × Nat × List Nat := ([
    0x24000002412, 0x0, 0x20000002012900, 0x0, 0x0, 0x0,
    0x0, 0x4800000482520, 0x0, 0x1290051920000, 0x7c120048000000, 0x4a5284800002aa,
    0x5510440007f4a00, 0x10800000000015, 0x1fd2fcc2, 0x0, 0x40000000000, 0x0,
    0x40000000000000, 0x6000000000, 0x6e840000001d00, 0x0, 0x0, 0x2000000000000
  ], 109, [
    0xc91480520648040, 0x81929148000f828, 0x304520648440014, 0x5540f82520ca, 0x400000000007ffe, 0x1922948a40c948a,
    0x903252290001f05, 0x2900a40c9008002, 0x252290001f05192, 0x518000600002903, 0x2900a40078, 0x10000f8000,
    0x451000000b400, 0xfef000000000000, 0x2d033d, 0x0, 0x948a00000000000, 0x1f051922948a40c,
    0xa12290325229000, 0xa4194048a40c948, 0x9178000aa80204, 0x929148000000000, 0x3e0a3245291481, 0x452064a45200
  ])
def ekrSpec10_32 : List Nat × Nat × List Nat := ([
    0x24000002412, 0x0, 0x2012800, 0x0, 0x0, 0x0,
    0x0, 0x4800000482500, 0x0, 0x1290051900000, 0x7c100040000000, 0x4a5284800002aa,
    0x5510440007f4a00, 0x10800000000015, 0x1fd2fcc2, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 88, [
    0xc91480520648040, 0x81929148000f828, 0x304520648440114, 0x5540f82520ca, 0x400000000007ffe, 0x1922948a40c948a,
    0x903252290001f05, 0x2900a40c9008022, 0x252290001f05192, 0x518000600022903, 0x22908a40078, 0x10000f8000,
    0x451000000b400, 0xfef000000000000, 0x2d033d, 0x0, 0x948a40000000000, 0x1f051922948a40c,
    0xa52290325229000, 0xa4194648a40c948, 0xfffc000aa81f04, 0x929148000000000, 0x3e0a3245291481, 0x452064a45200
  ])
def ekrSpec10_33 : List Nat × Nat × List Nat := ([
    0x24000002412, 0x0, 0x20000002012800, 0x0, 0x0, 0x0,
    0x0, 0x4800000482500, 0x0, 0x1290051900000, 0x7c100040000000, 0x4a5284800002aa,
    0x5510440007f4a00, 0x10800000000015, 0x1fd2fcc2, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 89, [
    0xc91480520648040, 0x81929148000f828, 0x304520648440114, 0x5540f82520ca, 0x400000000007ffe, 0x1922948a40c948a,
    0x903252290001f05, 0x2900a40c9008022, 0x252290001f05192, 0x518000600022903, 0x22908a40078, 0x10000f8000,
    0x451000000b400, 0xfef000000000000, 0x2d033d, 0x0, 0x948a40000000000, 0x1f051922948a40c,
    0xa52290325229000, 0xa4194648a40c948, 0xfffc000aa81f04, 0x929148000000000, 0x3e0a3245291481, 0x452064a45200
  ])
def ekrSpec10_34 : List Nat × Nat × List Nat := ([
    0x20000002012, 0x0, 0x2800, 0x0, 0x0, 0x0,
    0x0, 0x4000000402500, 0x0, 0x1080051900000, 0x7c100040000000, 0x421004000002a2,
    0x1510040007f4a00, 0x800000000015, 0x1dd0f4c2, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 68, [
    0xc91484520648440, 0x81929148000f828, 0x32452064a450114, 0x5540f82520ca, 0x400000000007ffe, 0x1922948a40c948a,
    0x903252290001f05, 0x2908a40c9088022, 0x252290001f05192, 0x518210600022903, 0x22908a40078, 0x84290800f8008,
    0x40455000000b400, 0xfef000000000000, 0x22f0b3d, 0x0, 0x948a40000000000, 0x1f051922948a40c,
    0xa52290325229000, 0xa4194648a40c948, 0xfffc000aa81f04, 0x929148000000000, 0x3e0a3245291481, 0x452064a45200
  ])
def ekrSpec10_35 : List Nat × Nat × List Nat := ([
    0x20000002012, 0x0, 0x2800, 0x0, 0x0, 0x0,
    0x0, 0x4000000402500, 0x0, 0x1080051900000, 0x7c100040000000, 0x421004000002a2,
    0x1510040007f4a00, 0x10800000000015, 0x1dd0f4c2, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 69, [
    0xc91484520648440, 0x81929148000f828, 0x32452064a450114, 0x5540f82520ca, 0x400000000007ffe, 0x1922948a40c948a,
    0x903252290001f05, 0x2908a40c9088022, 0x252290001f05192, 0x518210600022903, 0x22908a40078, 0x84290800f8008,
    0x40455000000b400, 0xfef000000000000, 0x22f0b3d, 0x0, 0x948a40000000000, 0x1f051922948a40c,
    0xa52290325229000, 0xa4194648a40c948, 0xfffc000aa81f04, 0x929148000000000, 0x3e0a3245291481, 0x452064a45200
  ])
def ekrSpec10_36 : List Nat × Nat × List Nat := ([
    0x12, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x2400, 0x0, 0x51800000, 0x74000000000000, 0x2a2,
    0x151004000774200, 0x800000000005, 0x1dd0f4c2, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 48, [
    0xc914a452064a440, 0x81929148000f828, 0x32452064a452914, 0x5540f82520ca, 0x400000000007ffe, 0x1922948a40c948a,
    0x903252290001f05, 0x2948a40c9488122, 0x252290001f05192, 0x519290600122903, 0x8122948a40078, 0x4a5294800f8008,
    0x40455000008bc00, 0xfff000000000000, 0x22f0b3d, 0x0, 0x948a40000000000, 0x1f051922948a40c,
    0xa52290325229000, 0xa4194648a40c948, 0xfffc000aa81f04, 0x929148000000000, 0x3e0a3245291481, 0x452064a45200
  ])
def ekrSpec10_37 : List Nat × Nat × List Nat := ([
    0x12, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x2400, 0x0, 0x51800000, 0x74000000000000, 0x2a2,
    0x151004000774200, 0x800000000015, 0x1dd0f4c2, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 49, [
    0xc914a452064a440, 0x81929148000f828, 0x32452064a452914, 0x5540f82520ca, 0x400000000007ffe, 0x1922948a40c948a,
    0x903252290001f05, 0x2948a40c9488122, 0x252290001f05192, 0x519290600122903, 0x8122948a40078, 0x4a5294800f8008,
    0x40455000008bc00, 0xfff000000000000, 0x22f0b3d, 0x0, 0x948a40000000000, 0x1f051922948a40c,
    0xa52290325229000, 0xa4194648a40c948, 0xfffc000aa81f04, 0x929148000000000, 0x3e0a3245291481, 0x452064a45200
  ])
def ekrSpec10_38 : List Nat × Nat × List Nat := ([
    0x2, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x400, 0x0, 0x1800000, 0x74000000000000, 0x0,
    0x774200, 0x800000000000, 0x110f4c2, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 28, [
    0xc914a452064a450, 0x81929148000f828, 0x32452064a452914, 0x5540f82520ca, 0x400000000007ffe, 0x1922948a40c948a,
    0x903252290001f05, 0x2948a40c948a122, 0x252290001f05192, 0x519290650122903, 0x8122948a40078, 0x4a5294800f82aa,
    0xd7555400008bc00, 0xfff00000000001f, 0x1eaf0b3d, 0x0, 0x948a40000000000, 0x1f051922948a40c,
    0xa52290325229000, 0xa4194648a40c948, 0xfffc000aa81f04, 0x929148000000000, 0x3e0a3245291481, 0x452064a45200
  ])
def ekrSpec10_39 : List Nat × Nat × List Nat := ([
    0x2, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x400, 0x0, 0x1800000, 0x74000000000000, 0x0,
    0x774200, 0x800000000000, 0x150f4c2, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 29, [
    0xc914a452064a450, 0x81929148000f828, 0x32452064a452914, 0x5540f82520ca, 0x400000000007ffe, 0x1922948a40c948a,
    0x903252290001f05, 0x2948a40c948a122, 0x252290001f05192, 0x519290650122903, 0x8122948a40078, 0x4a5294800f82aa,
    0xd7555400008bc00, 0xfff00000000001f, 0x1eaf0b3d, 0x0, 0x948a40000000000, 0x1f051922948a40c,
    0xa52290325229000, 0xa4194648a40c948, 0xfffc000aa81f04, 0x929148000000000, 0x3e0a3245291481, 0x452064a45200
  ])
def ekrSpec10_40 : List Nat × Nat × List Nat := ([
    0x2, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x400, 0x0, 0x1800000, 0x14000000000000, 0x0,
    0x0, 0x0, 0x1000000, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 8, [
    0xcf96a452064a450, 0x81929148000f83c, 0x32452064a452914, 0x7f40f83f20ce, 0x400000000007ffe, 0x1922948a40c948a,
    0x903252290001f05, 0x2d48a40c948a122, 0x252290001f0799f, 0x519290650122903, 0x48122948a40078, 0x7e52fc800f83ae,
    0xd757f40007ffe00, 0xfff80000000001f, 0x1effffff, 0x0, 0x948a40000000000, 0x1f051922948a40c,
    0xa52290325229000, 0xa4194648a40c948, 0xfffc000aa81f04, 0x929148000000000, 0x3e0a3245291481, 0x452064a45200
  ])
def ekrSpec10_41 : List Nat × Nat × List Nat := ([
    0x2, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x400, 0x0, 0x1800000, 0x34000000000000, 0x0,
    0x0, 0x0, 0x1000000, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 9, [
    0xcf96a452064a450, 0x81929148000f83c, 0x32452064a452914, 0x7f40f83f20ce, 0x400000000007ffe, 0x1922948a40c948a,
    0x903252290001f05, 0x2d48a40c948a122, 0x252290001f0799f, 0x519290650122903, 0x48122948a40078, 0x7e52fc800f83ae,
    0xd757f40007ffe00, 0xfff80000000001f, 0x1effffff, 0x0, 0x948a40000000000, 0x1f051922948a40c,
    0xa52290325229000, 0xa4194648a40c948, 0xfffc000aa81f04, 0x929148000000000, 0x3e0a3245291481, 0x452064a45200
  ])
def ekrSpec10_42 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xffffe0000000000, 0xfdffffd1fffffd3,
    0xfffffffcfdd3fff, 0xffffffffffd3fff, 0xfffffffffffffff, 0xe7effffffffffff, 0xfffffffbfffffff, 0x3ffffffffffff
  ], 408, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x200002a000002c,
    0x3022c000, 0x2c000, 0x0, 0x181000000000000, 0x40000000, 0x0
  ])
def ekrSpec10_43 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xffffe0000000000, 0xfdffffd5fffffd3,
    0xfffffffcfdd3fff, 0xffffffffffd3fff, 0xfffffffffffffff, 0xe7effffffffffff, 0xfffffffbfffffff, 0x3ffffffffffff
  ], 409, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x200002a000002c,
    0x3022c000, 0x2c000, 0x0, 0x181000000000000, 0x40000000, 0x0
  ])
def ekrSpec10_44 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xffffe0000000000, 0xfdf87fd1fff4bd3,
    0xfffffffcfdd3fff, 0xffffffff4bd3fff, 0xfffffffffffffff, 0x67eefffffffffff, 0xfffffffbbffe97e, 0x3ffffffffffff
  ], 388, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x207002e000b42c,
    0x3022c000, 0xb42c000, 0x0, 0x981100000000000, 0x44001681, 0x0
  ])
def ekrSpec10_45 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xffffe0000000000, 0xfdf8ffd1fff4bd3,
    0xfffffffcfdd3fff, 0xffffffff4bd3fff, 0xfffffffffffffff, 0x67eefffffffffff, 0xfffffffbbffe97e, 0x3ffffffffffff
  ], 389, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x207002e000b42c,
    0x3022c000, 0xb42c000, 0x0, 0x981100000000000, 0x44001681, 0x0
  ])
def ekrSpec10_46 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x1fffe0000000000, 0xbdf81fd1fff4bd3,
    0xfffffffce0d3ff4, 0xffffffff4bd31ff, 0xfffffffffffffff, 0x63eefffffffffff, 0xfffffffbbffe97a, 0x3fffffffbbfff
  ], 368, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xe00000000000000, 0x4207e02e000b42c,
    0x31e2c00b, 0xb42ce00, 0x0, 0x9c1100000000000, 0x44001685, 0x44000
  ])
def ekrSpec10_47 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x1fffe0000000000, 0xbdf81fd1fff4bd3,
    0xfffffffce1d3ff4, 0xffffffff4bd31ff, 0xfffffffffffffff, 0x63eefffffffffff, 0xfffffffbbffe97a, 0x3fffffffbbfff
  ], 369, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xe00000000000000, 0x4207e02e000b42c,
    0x31e2c00b, 0xb42ce00, 0x0, 0x9c1100000000000, 0x44001685, 0x44000
  ])
def ekrSpec10_48 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x1f77e0000000000, 0xa0f81e01fff4bd3,
    0x7fffffcca0d2ff4, 0x7be7ffff4bd31f7, 0xfffffffffffffff, 0x63eefffffffffff, 0xfffffffbbffe97a, 0x3fffffffbbfff
  ], 348, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xe08000000000000, 0x5f07e1fe000b42c,
    0x800000335f2d00b, 0x84180000b42ce08, 0x0, 0x9c1100000000000, 0x44001685, 0x44000
  ])
def ekrSpec10_49 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x1f7fe0000000000, 0xa0f81e01fff4bd3,
    0x7fffffcca0d2ff4, 0x7be7ffff4bd31f7, 0xfffffffffffffff, 0x63eefffffffffff, 0xfffffffbbffe97a, 0x3fffffffbbfff
  ], 349, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xe08000000000000, 0x5f07e1fe000b42c,
    0x800000335f2d00b, 0x84180000b42ce08, 0x0, 0x9c1100000000000, 0x44001685, 0x44000
  ])
def ekrSpec10_50 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x1f77e0000000000, 0xa0e81e00ff743d3,
    0x7ffd2fcc2010ff4, 0x7be7fff743d31f7, 0xfffffffffffffff, 0x61eefffffffffbb, 0xffbffffbbfee87a, 0x3fffffffbbfff
  ], 328, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xe08800000000000, 0x5f17e1ff008b42c,
    0x8002d033dfef00b, 0x84180008bc2ce08, 0x0, 0x9e1100000000044, 0x4000044011785, 0x44000
  ])
def ekrSpec10_51 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x1f77e0000000000, 0xa0e81e00ff74bd3,
    0x7ffd2fcc2010ff4, 0x7be7fff743d31f7, 0xfffffffffffffff, 0x61eefffffffffbb, 0xffbffffbbfee87a, 0x3fffffffbbfff
  ], 329, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xe08800000000000, 0x5f17e1ff008b42c,
    0x8002d033dfef00b, 0x84180008bc2ce08, 0x0, 0x9e1100000000044, 0x4000044011785, 0x44000
  ])
def ekrSpec10_52 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf77e0000000000, 0x20e806001f743d3,
    0x7fdd0f4c2000f74, 0x7be7fff743d30f7, 0xffe97ffffcfbfff, 0x61eefffffffffbb, 0xffbffffbbfee87a, 0x3fffffffbbfff
  ], 308, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf08800000000000, 0xdf17f9ffe08bc2c,
    0x8022f0b3dfef08b, 0x84180008bc2cf08, 0x1680000304000, 0x9e1100000000044, 0x4000044011785, 0x44000
  ])
def ekrSpec10_53 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf77e0000000000, 0x20e806001f743d3,
    0x7fdd0f4c2010f74, 0x7be7fff743d30f7, 0xffe97ffffcfbfff, 0x61eefffffffffbb, 0xffbffffbbfee87a, 0x3fffffffbbfff
  ], 309, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf08800000000000, 0xdf17f9ffe08bc2c,
    0x8022f0b3dfef08b, 0x84180008bc2cf08, 0x1680000304000, 0x9e1100000000044, 0x4000044011785, 0x44000
  ])
def ekrSpec10_54 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf77e0000000000, 0x20e806000f743d3,
    0x7fdd0f4c2000f74, 0x7be7fff743d30f7, 0xfee87ffffcfbdff, 0x6106fffffffffbb, 0xffbf0fc1bfee87a, 0x3fffff9fba7ff
  ], 288, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf08800000000000, 0xdf17f9fff08bc2c,
    0x8022f0b3dfff08b, 0x84180008bc2cf08, 0x11780000304200, 0x9ef900000000044, 0x40e03e4011785, 0x6045800
  ])
def ekrSpec10_55 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf77e0000000000, 0x20e806000f743d3,
    0x7fdd0f4c2000f74, 0x7be7fff743d30f7, 0xfee87ffffcfbdff, 0x6106fffffffffbb, 0xffbf1fc1bfee87a, 0x3fffff9fba7ff
  ], 289, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf08800000000000, 0xdf17f9fff08bc2c,
    0x8022f0b3dfff08b, 0x84180008bc2cf08, 0x11780000304200, 0x9ef900000000044, 0x40e03e4011785, 0x6045800
  ])
def ekrSpec10_56 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf77e0000000000, 0x20e806000f74203,
    0x7fdd0f4c2000f74, 0x7be7fff742030f7, 0x7ee87ffffcfbdff, 0x61009ffffff9fba, 0xffbf0fc027ee87a, 0x3fffff9fba7ff
  ], 268, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf08800000000000, 0xdf17f9fff08bdec,
    0x8022f0b3dfff08b, 0x84180008bdfcf08, 0x811780000304200, 0x9eff60000006045, 0x40f03fd811785, 0x6045800
  ])
def ekrSpec10_57 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf77e0000000000, 0x20e806000f74213,
    0x7fdd0f4c2000f74, 0x7be7fff742030f7, 0x7ee87ffffcfbdff, 0x61009ffffff9fba, 0xffbf0fc027ee87a, 0x3fffff9fba7ff
  ], 269, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf08800000000000, 0xdf17f9fff08bdec,
    0x8022f0b3dfff08b, 0x84180008bdfcf08, 0x811780000304200, 0x9eff60000006045, 0x40f03fd811785, 0x6045800
  ])
def ekrSpec10_58 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf47e0000000000, 0x20e806000f74200,
    0x7fdd0f4c2000f74, 0x7a07fff742000f4, 0x7ee87ffffcfbdff, 0x61009ffffff9fba, 0xffbf0fc027ee87a, 0x3ffff9941a5ff
  ], 248, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf0b800000000000, 0xdf17f9fff08bdff,
    0x8022f0b3dfff08b, 0x85f80008bdfff0b, 0x811780000304200, 0x9eff60000006045, 0x40f03fd811785, 0x66be5800
  ])
def ekrSpec10_59 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf47e0000000000, 0x20e806000f74200,
    0x7fdd0f4c2000f74, 0x7a07fff742000f4, 0x7ee87ffffcfbdff, 0x61009ffffff9fba, 0xffbf0fc027ee87a, 0x3ffff9941a7ff
  ], 249, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf0b800000000000, 0xdf17f9fff08bdff,
    0x8022f0b3dfff08b, 0x85f80008bdfff0b, 0x811780000304200, 0x9eff60000006045, 0x40f03fd811785, 0x66be5800
  ])
def ekrSpec10_60 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf47e0000000000, 0x20e806000f74200,
    0x7fdd0f4c2000f74, 0x7fff74200080, 0x7ee87ffffcfbdf8, 0x61008ffffff9fba, 0xffbf03c023ee840, 0x3ffff9941a5ff
  ], 228, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf0b800000000000, 0xdf17f9fff08bdff,
    0x8022f0b3dfff08b, 0xfff80008bdfff7b, 0x811780000304207, 0x9eff70000006045, 0x40fc3fdc117bf, 0x66be5a00
  ])
def ekrSpec10_61 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf47e0000000000, 0x20e806000f74200,
    0x7fdd0f4c2000f74, 0x7fff74200084, 0x7ee87ffffcfbdf8, 0x61008ffffff9fba, 0xffbf03c023ee840, 0x3ffff9941a5ff
  ], 229, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf0b800000000000, 0xdf17f9fff08bdff,
    0x8022f0b3dfff08b, 0xfff80008bdfff7b, 0x811780000304207, 0x9eff70000006045, 0x40fc3fdc117bf, 0x66be5a00
  ])
def ekrSpec10_62 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x803e0000000000, 0x200006000f74200,
    0x3fdd0f4c2000f74, 0x1fff74200080, 0x5ee87ffffcfbdf8, 0x61008fffff9941a, 0xffbf03c023ee840, 0x3ffff9941a5ff
  ], 208, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf7f800000000000, 0xdffff9fff08bdff,
    0xc022f0b3dfff08b, 0xfffe0008bdfff7f, 0xa11780000304207, 0x9eff70000066be5, 0x40fc3fdc117bf, 0x66be5a00
  ])
def ekrSpec10_63 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x807e0000000000, 0x200006000f74200,
    0x3fdd0f4c2000f74, 0x1fff74200080, 0x5ee87ffffcfbdf8, 0x61008fffff9941a, 0xffbf03c023ee840, 0x3ffff9941a5ff
  ], 209, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf7f800000000000, 0xdffff9fff08bdff,
    0xc022f0b3dfff08b, 0xfffe0008bdfff7f, 0xa11780000304207, 0x9eff70000066be5, 0x40fc3fdc117bf, 0x66be5a00
  ])
def ekrSpec10_64 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x803e0000000000, 0x200006000f74200,
    0x3fdd0f4c2000f74, 0x1fff74200080, 0x5ee87ffffcfbdf8, 0x61008fffff9941a, 0xfc1f03c02300000, 0x3fa5f984021ff
  ], 188, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf7fc00000000000, 0xdffff9fff08bdff,
    0xc022f0b3dfff08b, 0xfffe0008bdfff7f, 0xa11780000304207, 0x9eff70000066be5, 0x3c0fc3fdcfffff, 0x5a067bfde00
  ])
def ekrSpec10_65 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x803e0000000000, 0x200006000f74200,
    0x3fdd0f4c2000f74, 0x1fff74200080, 0x5ee87ffffcfbdf8, 0x61008fffff9941a, 0xfc3f03c02300000, 0x3fa5f984021ff
  ], 189, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf7fc00000000000, 0xdffff9fff08bdff,
    0xc022f0b3dfff08b, 0xfffe0008bdfff7f, 0xa11780000304207, 0x9eff70000066be5, 0x3c0fc3fdcfffff, 0x5a067bfde00
  ])
def ekrSpec10_66 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x803e0000000000, 0x200006000f74200,
    0x3fdd0f4c2000f74, 0x1ff800000080, 0x5ee87ffffcfbdf8, 0x10007ffff9941a, 0x941f00c00100000, 0x3fa5f984021fe
  ], 168, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf7fc00000000000, 0xdffff9fff08bdff,
    0xc022f0b3dfff08b, 0xfffe007ffdfff7f, 0xa11780000304207, 0xfefff8000066be5, 0x6be0ff3ffefffff, 0x5a067bfde01
  ])
def ekrSpec10_67 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x803e0000000000, 0x200006000f74200,
    0x3fdd0f4c2000f74, 0x1ff800200080, 0x5ee87ffffcfbdf8, 0x10007ffff9941a, 0x941f00c00100000, 0x3fa5f984021fe
  ], 169, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf7fc00000000000, 0xdffff9fff08bdff,
    0xc022f0b3dfff08b, 0xfffe007ffdfff7f, 0xa11780000304207, 0xfefff8000066be5, 0x6be0ff3ffefffff, 0x5a067bfde01
  ])
def ekrSpec10_68 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x803e0000000000, 0x200006000800000,
    0x3fdd0f4c2000f74, 0x1f800000080, 0x5ee87fff003bdf8, 0x10007ffff9941a, 0x941f00c00100000, 0x3fa5f984021fe
  ], 148, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf7fc00000000000, 0xdffff9fff7fffff,
    0xc022f0b3dfff08b, 0xffffc07ffffff7f, 0xa1178000ffc4207, 0xfefff8000066be5, 0x6be0ff3ffefffff, 0x5a067bfde01
  ])
def ekrSpec10_69 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x803e0000000000, 0x200006000800000,
    0x3fdd0f4c2000f74, 0x3f800000080, 0x5ee87fff003bdf8, 0x10007ffff9941a, 0x941f00c00100000, 0x3fa5f984021fe
  ], 149, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf7fc00000000000, 0xdffff9fff7fffff,
    0xc022f0b3dfff08b, 0xffffc07ffffff7f, 0xa1178000ffc4207, 0xfefff8000066be5, 0x6be0ff3ffefffff, 0x5a067bfde01
  ])
def ekrSpec10_70 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x800e0000000000, 0x6000800000,
    0xfdd0f4c2000800, 0x1f800000080, 0x1ee87fff003bdf8, 0x10007fa5f98402, 0x941f00c00100000, 0x3fa5f984021fe
  ], 128, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf7ff00000000000, 0xdffff9fff7fffff,
    0xf022f0b3dfff7ff, 0xffffe07ffffff7f, 0xe1178000ffc4207, 0xfefff805a067bfd, 0x6be0ff3ffefffff, 0x5a067bfde01
  ])
def ekrSpec10_71 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x800e0000000000, 0x200006000800000,
    0xfdd0f4c2000800, 0x1f800000080, 0x1ee87fff003bdf8, 0x10007fa5f98402, 0x941f00c00100000, 0x3fa5f984021fe
  ], 129, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xf7ff00000000000, 0xdffff9fff7fffff,
    0xf022f0b3dfff7ff, 0xffffe07ffffff7f, 0xe1178000ffc4207, 0xfefff805a067bfd, 0x6be0ff3ffefffff, 0x5a067bfde01
  ])
def ekrSpec10_72 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x60000000000, 0x800000,
    0x7dd0f4c2000800, 0x7800000000, 0x1ee87fa50001df8, 0x10007fa5f98402, 0x941f00c00100000, 0x3ba1e984001fe
  ], 108, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xffff80000000000, 0xfffffffff7fffff,
    0xf822f0b3dfff7ff, 0xfffff87ffffffff, 0xe117805afffe207, 0xfefff805a067bfd, 0x6be0ff3ffefffff, 0x45e167bfde01
  ])
def ekrSpec10_73 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x60000000000, 0x800000,
    0x7dd0f4c2000800, 0x7800000000, 0x1ee87fa50001df8, 0x10007fa5f98402, 0x941f00c00100000, 0x3ba1e984021fe
  ], 109, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xffff80000000000, 0xfffffffff7fffff,
    0xf822f0b3dfff7ff, 0xfffff87ffffffff, 0xe117805afffe207, 0xfefff805a067bfd, 0x6be0ff3ffefffff, 0x45e167bfde01
  ])
def ekrSpec10_74 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x60000000000, 0x800000,
    0x60000000000000, 0x7800000000, 0x1ee87fa50001df8, 0x7fa5f98402, 0x841d00c00100000, 0x3ba1e984001ee
  ], 88, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xffff80000000000, 0xfffffffff7fffff,
    0xf9ffffffffff7ff, 0xfffff87ffffffff, 0xe117805afffe207, 0xfffff805a067bfd, 0x7be2ff3ffefffff, 0x45e167bffe11
  ])
def ekrSpec10_75 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x60000000000, 0x800000,
    0x60000000000800, 0x7800000000, 0x1ee87fa50001df8, 0x7fa5f98402, 0x841d00c00100000, 0x3ba1e984001ee
  ], 89, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xffff80000000000, 0xfffffffff7fffff,
    0xf9ffffffffff7ff, 0xfffff87ffffffff, 0xe117805afffe207, 0xfffff805a067bfd, 0x7be2ff3ffefffff, 0x45e167bffe11
  ])
def ekrSpec10_76 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x800000,
    0x20000000000000, 0x1800000000, 0x10003fa500000f8, 0x7ba1e98400, 0x841d00c00100000, 0x3ba1e984001ee
  ], 68, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xffffc0000000000, 0xfffffffff7fffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc05afffff07, 0xfffff845e167bfd, 0x7be2ff3ffefffff, 0x45e167bffe11
  ])
def ekrSpec10_77 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x800000,
    0x20000000000000, 0x1800000000, 0x10003fa500000f8, 0x7ba1e98402, 0x841d00c00100000, 0x3ba1e984001ee
  ], 69, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xffffc0000000000, 0xfffffffff7fffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc05afffff07, 0xfffff845e167bfd, 0x7be2ff3ffefffff, 0x45e167bffe11
  ])
def ekrSpec10_78 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x0,
    0x20000000000000, 0x1800000000, 0x10003ba100000e8, 0x7ba1e98400, 0x841d00c00100000, 0x200000000006e
  ], 48, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xffffc0000000000, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc45efffff17, 0xfffff845e167bff, 0x7be2ff3ffefffff, 0x1ffffffffff11
  ])
def ekrSpec10_79 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x0,
    0x20000000000000, 0x1800000000, 0x10003ba100000e8, 0x7ba1e98400, 0x841d00c00100000, 0x20000000000ee
  ], 49, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0xffffc0000000000, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc45efffff17, 0xfffff845e167bff, 0x7be2ff3ffefffff, 0x1ffffffffff11
  ])
def ekrSpec10_80 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x0,
    0x20000000000000, 0x1800000000, 0x10003ba100000e8, 0xa1e98400, 0x0, 0x2000000000000
  ], 28, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0xe800000, 0x0, 0xffffc0000000000, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc45efffff17, 0xffffffe5e167bff, 0xfffffffffffffff, 0x1ffffffffffff
  ])
def ekrSpec10_81 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x0,
    0x20000000000000, 0x1800000000, 0x10003ba100000e8, 0x1a1e98400, 0x0, 0x2000000000000
  ], 29, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0xe000000, 0x0, 0xffffc0000000000, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc45efffff17, 0xffffffe5e167bff, 0xfffffffffffffff, 0x1ffffffffffff
  ])
def ekrSpec10_82 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x0,
    0x20000000000000, 0x1800000000, 0xe8, 0x0, 0x0, 0x2000000000000
  ], 9, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0xfffffe0007ffe00, 0xfff80000000001f, 0xeffffff, 0x0, 0xffffc0000000000, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xfffffffefffff17, 0xfffffffffffffff, 0xfffffffffffffff, 0x1ffffffffffff
  ])
def ekrSpec10_83 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x0,
    0x20000000000000, 0x1800000000, 0x68, 0x0, 0x0, 0x2000000000000
  ], 8, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x40000000000000, 0x7c000000080300,
    0xfffffe0007ffe00, 0xfff80000000001f, 0xeffffff, 0x0, 0xffffc0000000000, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xfffffffffffff17, 0xfffffffffffffff, 0xfffffffffffffff, 0x1ffffffffffff
  ])
def ekrSpec10_84 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x0,
    0x20000000000000, 0x1800000000, 0xe8, 0x0, 0x0, 0x2000000000000
  ], 9, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0xfffffe0007ffe00, 0xfff80000000001f, 0xeffffff, 0x0, 0xffffc0000000000, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xfffffffffffff17, 0xfffffffffffffff, 0xfffffffffffffff, 0x1ffffffffffff
  ])
def ekrSpec10_85 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x0,
    0x20000000000000, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 3, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x799ff8679800000, 0x7c1ffffffe0078, 0x7fffffc00f83ff,
    0xfffffe0007ffe00, 0xfff80000000001f, 0xeffffff, 0x0, 0xffffc0000000000, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xffffff7ffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0x1ffffffffffff
  ])
def ekrSpec10_86 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 2, [
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x2d7ffe0cd7cb400, 0xfffff8001f0799f, 0x799ff86799fffff, 0x7c1ffffffe0078, 0x7fffffc00f83ff,
    0xfffffe0007ffe00, 0xfff80000000001f, 0xeffffff, 0x0, 0xffffc0000000000, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0x1ffffffffffff
  ])
def ekrSpec10_87 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 1, [
    0xcf96bfff066be58, 0xfffffffc000f83c, 0x33fff066be5afff, 0x7fe0f83ff0cf, 0xe00000000007ffe, 0xfffffffffffffff,
    0xfffffffffffffff, 0x2d7ffe0cd7cb5ff, 0xfffff8001f0799f, 0x799ff86799fffff, 0x7c1ffffffe0078, 0x7fffffc00f83ff,
    0xfffffe0007ffe00, 0xfff80000000001f, 0xeffffff, 0x0, 0xffffc0000000000, 0xfffffffffffffff,
    0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0x1ffffffffffff
  ])
def ekrSpec10_88 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 1, [
    0xcf96bfff066be58, 0xfffffffc000f83c, 0x33fff066be5afff, 0x7fe0f83ff0cf, 0xe00000000007ffe, 0xfffffffffffffff,
    0xfffffffffffffff, 0x2d7ffe0cd7cb5ff, 0xfffff8001f0799f, 0x799ff86799fffff, 0x7c1ffffffe0078, 0x7fffffc00f83ff,
    0xfffffe0007ffe00, 0xfff80000000001f, 0xeffffff, 0x0, 0xffffe0000000000, 0xfffffffffffffff,
    0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0x1ffffffffffff
  ])
def ekrSpec10_89 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 1, [
    0xcf96bfff066be5a, 0xfffffffc000f83c, 0x33fff066be5afff, 0x7fe0f83ff0cf, 0xe00000000007ffe, 0xfffffffffffffff,
    0xfffffffffffffff, 0x2d7ffe0cd7cb5ff, 0xfffff8001f0799f, 0x799ff86799fffff, 0x7c1ffffffe0078, 0x7fffffc00f83ff,
    0xfffffe0007ffe00, 0xfff80000000001f, 0x1effffff, 0x0, 0xffffe0000000000, 0xfffffffffffffff,
    0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0x1ffffffffffff
  ])
def ekrSpec10_90 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000000
  ], 1, [
    0xcf96bfff066be5a, 0xfffffffc000f83c, 0x33fff066be5afff, 0x7fe0f83ff0cf, 0xe00000000007ffe, 0xfffffffffffffff,
    0xfffffffffffffff, 0x2d7ffe0cd7cb5ff, 0xfffff8001f0799f, 0x799ff86799fffff, 0x7c1ffffffe0078, 0x7fffffc00f83ff,
    0xfffffe0007ffe00, 0xfff80000000001f, 0x1fffffff, 0x0, 0xffffe0000000000, 0xfffffffffffffff,
    0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0x1ffffffffffff
  ])
def ekrSpec10_91 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x1000000000000
  ], 1, [
    0xfc73fff9073f14, 0xfffffffe452003f, 0xc3fff9073f1cfff, 0x7fff003ffa0f, 0xd22903252290000, 0xfffffffffffffff,
    0xfffffffffffffff, 0x8e7fff20e7e39ff, 0xfffff48a4007e1f, 0x7e1ffd07e1fffff, 0xf801fff7fff2900, 0x7bffffeaa003ff,
    0x7ffffffff800000, 0x17, 0x40c948a40000000, 0x1f051922948a, 0xffffc2290325229, 0xfffffffffffffff,
    0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xffffffffffff
  ])
def ekrSpec10_92 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x1000000000000
  ], 1, [
    0xfc73fff9073f1c, 0xfffffffe452003f, 0xc3fff9073f1cfff, 0x7fff003ffa0f, 0xd22903252290000, 0xfffffffffffffff,
    0xfffffffffffffff, 0x8e7fff20e7e39ff, 0xfffff48a4007e1f, 0x7e1ffd07e1fffff, 0xf801fff7fff2900, 0x7bffffeaa003ff,
    0xfffffffff800000, 0x17, 0x40c948a40000000, 0x1f051922948a, 0xffffc2290325229, 0xfffffffffffffff,
    0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xffffffffffff
  ])
def ekrSpec10_93 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x800000000000
  ], 1, [
    0xfe33fffd033f8c, 0xfffffffb45a0017, 0xc3fffd033f8cfff, 0x2abf003fff05, 0xda2d0335a2d0000, 0xfffff7fffffffff,
    0xfffffffffffffff, 0xc67fffa067f18ff, 0xfdfff68b4002e1f, 0x2e1fff82e1fffff, 0xf801fef7ffdad00, 0x6bdffffff00155,
    0xaaaaabfff800000, 0x0, 0x40cd68b40000000, 0x1f0799a2d68b, 0xffffc22d0335a2d, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffffffffffff, 0xfffffffffffffff, 0xfffff9fffffffff, 0xfffffffffffffff, 0x7fffffffffff
  ])
def ekrSpec10_94 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x200000000000
  ], 1, [
    0xff83fffe503fe0, 0xfffffffb91c9480, 0x3fffe503fe07ff, 0x2290000003ffff0, 0xdc8e4839c8e48a5, 0xfdfff7fffffffff,
    0xffffffff7ffffff, 0xf07ffdca07fc0ff, 0xbdfff723929001f, 0x1ffff801fffff, 0x1faf7ffdce55, 0x4bdefffffffc00,
    0x0, 0x22908a40c948a40, 0x920e72382290325, 0x8a4007e1c8e723, 0xffffc08e4839c8e, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xffffff7ffffffff, 0xeffffffffffffff, 0xfffff9fffffffff, 0xfffffffffffffff, 0x5fffffffff7f
  ])
def ekrSpec10_95 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x100000000000
  ], 1, [
    0x6e33ffef831b84, 0xfffffffbe5a0017, 0xc3ffff831b8c7ff, 0x2abf001adf05, 0xdf2d0335f2d0000, 0xf9fff7fffffffff,
    0xffffffff3ffffff, 0xc67ffdf063718ff, 0x3dfff7cb4002e0d, 0x2e0d6f82e0fffff, 0xf801f2f7ffdff80, 0x18c6b3ff00155,
    0x22aaabfff800000, 0x0, 0x40cd7cb40000000, 0x1f0799f2d7cb, 0xffffc22d0335f2d, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffdffffffffff, 0xfffff9fffffffff, 0xfffffffffffffff, 0x4ffffffffe7f
  ])
def ekrSpec10_96 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x80000000000
  ], 1, [
    0x3f81ffefd00fe0, 0xfffffffbf1c9480, 0x3ffffd00fe07ff, 0x2290000000e7ff0, 0xdf8e4839f8e48a5, 0xf9fff7fffffffff,
    0xffffffff3ffdff7, 0xf07ffdfa01fc0ff, 0x3dfff7e39290007, 0x63ff800fff7b, 0x1e2f7ffdffd5, 0x8c639bffffc00,
    0x0, 0x22908a40c948a40, 0x920e7e382290325, 0x8a4007e1f8e7e3, 0xffffc20e0839f8e, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffdffeffffff7, 0xfffff9fffffffff, 0xfffffffffffffff, 0x47f7fffffe7f
  ])
def ekrSpec10_97 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x20000000000
  ], 1, [
    0x1b81ffeff806e0, 0xbffffffbf8cd680, 0x3fffff806e07ff, 0xa2d0000000635f0, 0xdfc66819fc668b5, 0xf9fff7fffffffff,
    0xfbffffff3ffdfd7, 0x703ffdff00dc0ff, 0x3dfff7f19ad0003, 0x800212f800fff6b, 0x1a2f7ffdffff, 0x84218955ffc00,
    0x0, 0xa2d28b40cd68b40, 0x9a067f1822d0335, 0x28b4002e1fc67f1, 0xffffc2062819fc6, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffdffefffffd7, 0xfffff9fff7fffff, 0xfbfffffffffffff, 0x45f7fffffe7f
  ])
def ekrSpec10_98 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x1000000000
  ], 1, [
    0xa0001ffefffc000, 0x9ffffffbfe0e732, 0x3ffffffc0007ff, 0xc8e619294800000, 0xdff07281ff07239, 0xf9fff7fffffffff,
    0xf3ffffff3ffdf97, 0x3ffdfff8000ff, 0x3dfff7fc1ce6540, 0xffe0000000fff4b, 0x122f3ffdffff, 0x900000000000000,
    0x60661922908a422, 0xc8e323820e72380, 0x1ca07fc000e0839, 0x323921001ff07fc, 0xffffc2203281ff0, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffdffefffff97, 0xfffff9ffe7fffff, 0xfbeffffffffffff, 0x45e7fffffe7f
  ])
def ekrSpec10_99 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x400000000
  ], 1, [
    0x3f80fe4fd005e0, 0x9ffffffbfff9480, 0xfe5fd00fe07ff, 0x2290000000e7ff0, 0xdfffc839f8e48a5, 0xf9fff7fffffffff,
    0xf3ffffff3ffdf17, 0xf01fc9fa01bc0ff, 0x3dfff7fff290007, 0x637f800fff0b, 0x2221fc9ffd5, 0x8c639bffffc00,
    0x0, 0x22908a40c948a40, 0xf20e7e382290325, 0x8a4007e1f8e7ff, 0xffffc22f0839f8e, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffdffefffff17, 0xfffff9ffe7fffff, 0xfbeffffffffffff, 0x45e3fffffe7f
  ])
def ekrSpec10_100 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x200000000
  ], 1, [
    0x1b807e6ff804e0, 0x9dfffffbfffd680, 0x7e7ff806e07ff, 0xa2d0000000635f0, 0xdfffe819fc668b5, 0xf9fff7fffffffff,
    0xf3ffffff3fbdf17, 0x700fcdff009c0f7, 0x3dfff7fffad0003, 0x800212f800fef0b, 0x2230bcdffff, 0x84218955ffc00,
    0x0, 0xa2d28b40cd68b40, 0xfa067f1822d0335, 0x28b4002e1fc67ff, 0xffffc22f0819fc6, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffdfdefffff17, 0xfffff9efe7fffff, 0xfbeefffffffffff, 0x45e1fffffe7f
  ])
def ekrSpec10_101 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x80000000
  ], 1, [
    0xa00001fefffc000, 0x9dfffffbfffe732, 0x1fffffc0007bf, 0xc8e619294800000, 0xdffff281ff07239, 0xf9fff7fffffffff,
    0xf3bfffff3ebdf17, 0x3fdfff8000f7, 0x3dfff7fffce6540, 0xffe0000000faf0b, 0x2f03fdffff, 0x900000000000000,
    0x60661922908a422, 0xc8e303820e72380, 0xfca07fc000e0839, 0x303921001ff07ff, 0xffffc22f0281ff0, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffdf5efffff17, 0xfffff9efe77ffff, 0xfbeefffffffffff, 0x45e17ffffe7b
  ])
def ekrSpec10_102 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x10000000
  ], 1, [
    0x1b804e26f804e0, 0x9dfffffbfffffc0, 0x6e36f806e07bf, 0xf2d0000000635f0, 0xdffffc18dc67cb5, 0xf9fff7fffffffff,
    0xf3bfffff3cbdf17, 0x7009c4df009c0f7, 0x3dfff7fffff8003, 0x800212f800f2f0b, 0x22109c4d6ff, 0x84218955ffc00,
    0x0, 0xf2d3cb40cd7cb40, 0xff06371822d0335, 0x3cb4002e0dc67ff, 0xffffc22f0818dc6, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffde5efffff17, 0xfffff9efe77ffff, 0xfbeefffffffffff, 0x45e16ffffe7b
  ])
def ekrSpec10_103 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x8000000
  ], 1, [
    0xa000007e3ffc000, 0x9dfffffbffffff2, 0x7f3ffc0007bf, 0xf8e619294800000, 0xdffffe807f07e39, 0xf9fff7fffffffff,
    0xf3bfffff38bdf17, 0xfc7ff8000f7, 0x3dfff7fffffe540, 0xffe0000000e2f0b, 0x2f00fc73ff, 0x900000000000000,
    0x60661922908a422, 0xf8e3c3820e7e380, 0xffa01fc020e0839, 0x3c39210007f07ff, 0xffffc22f0a007f0, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffdc5efffff17, 0xfffff9efe77ffff, 0xfbeefffffffffff, 0x45e167fffe7b
  ])
def ekrSpec10_104 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x400000
  ], 1, [
    0xf000001e1afc000, 0x9dfffffbfffffff, 0x1f1afc00073f, 0xfc6799ad6800000, 0xdfffffc03707f19, 0xf9fff7fffffffff,
    0xf3b7ffff28bdf17, 0x3c35f8000f7, 0x3dfff7fffffffe0, 0xffe0000000a2f0b, 0xf003c31aa, 0xd00000000000000,
    0x606799a2d28b4a2, 0xfc63d18a067f184, 0xfff00dc02060819, 0x3919a50003707ff, 0xffffc22f0b00370, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffd45efffff17, 0xfffff9efe76ffff, 0xfbeefffffffffff, 0x45e167bffe73
  ])
def ekrSpec10_105 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x40
  ], 1, [
    0x3f80444fd005e0, 0x1d253f93fff9480, 0xfe5fd00fe0339, 0x2290000000e7ff0, 0xdffffffffffc8a5, 0xf9fff7fffffffff,
    0xf3b7ffff08bdf17, 0xf019c9fa01bc0e7, 0x87f27fff290007, 0x237f8002220a, 0x22219c9ffd5, 0x8c638bffffc00,
    0x0, 0x22908a40c948a40, 0xf20e7e382290325, 0x8a4007e1f8e7ff, 0xffffc22f0b3dfff, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc45efffff17, 0xfffff9cfe76ffff, 0xfbeeff7ffffffff, 0x45e167bffe33
  ])
def ekrSpec10_106 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x20
  ], 1, [
    0x1b80446ff804e0, 0x9d851f93fffd680, 0x7e7ff806e0139, 0xa2d0000000635f0, 0xdffffffffffe8b5, 0xf9fff7fffffffff,
    0xf3b7dfff08bdf17, 0x70098dff009c0a7, 0x83f27fffad0003, 0x800212f8002230b, 0x22308cdffff, 0x84218955ffc00,
    0x0, 0xa2d28b40cd68b40, 0xfa067f1822d0335, 0x8b4002e1fc67ff, 0xffffc22f0b3dfff, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc45efffff17, 0xfffff94fe76fbff, 0xfbeeff3ffffffff, 0x45e167bffe13
  ])
def ekrSpec10_107 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2
  ], 1, [
    0xa000005e3ffc000, 0x9d9f079bffffff2, 0x7f3ffc00001f, 0xf8e619294800000, 0xdfffffffffffe39, 0xf9fff7fffffffff,
    0xf3b3dfff08bdf17, 0xbc7ff8000a7, 0x3c0f37fffffe540, 0xffe000000002f0b, 0x2f00fc73ff, 0x900000000000000,
    0x60661922908a422, 0xf8e283820e7e380, 0xffa01fc020e0839, 0x839210007f07ff, 0xffffc22f0b3dfff, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc45efffff17, 0xfffff94fe767bff, 0xfbeeff3ffffffff, 0x45e167bffe11
  ])
def ekrSpec10_108 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x800000000000000, 0x0
  ], 1, [
    0xf000001e1afc000, 0x9d9f07fbfffffff, 0x1f1afc000007, 0xfc6799ad6800000, 0xdffffffffffff19, 0xf9fff7fffffffff,
    0xf2b3dfff08bdf17, 0x3c35f8000a7, 0x3c0ff7fffffffe0, 0xffe000000000f0b, 0xf003c31aa, 0xd00000000000000,
    0x606799a2d08b422, 0xfc62918a067f184, 0xfff00dc02060819, 0x819a50003707ff, 0xffffc22f0b3dfff, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc45efffff17, 0xfffff94fe567bff, 0x7beeff3ffffffff, 0x45e167bffe11
  ])
def ekrSpec10_109 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x800000000000, 0x0
  ], 1, [
    0xa000005e3ffc000, 0x859f0188fe5fff2, 0x7f3ffc000017, 0xfffe19294800000, 0xdffffffffffffff, 0xf9fff7fffffffff,
    0xf0b3dfff08bdf17, 0xbc7ff8000a3, 0x3c0311fcbffe540, 0xffe000000002f0b, 0x2f00fc73ff, 0x900000000000000,
    0x60661922908a422, 0xf8e28fc20e7e380, 0xbfa01fc022f0839, 0x8bd210007f01fc, 0xffffc22f0b3dfff, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc45efffff17, 0xfffff947e167bff, 0x7be2ff3ffffffff, 0x45e167bffe11
  ])
def ekrSpec10_110 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x100000, 0x0
  ], 1, [
    0x5fffc0000000000, 0xfff801f18cd, 0xfc0000000000000, 0xfffffffffffffff, 0xdffffffffffffff, 0xf9fff7fffffffff,
    0xf0b3dfff08bdf17, 0xff80000000000a2, 0x1fff003e319abf, 0x0, 0xd08400000000000, 0x608c0f83ccd680c,
    0x6001e1fc6081820, 0x37028bc2c00dc04, 0xe35f800022f0b00, 0x8bdf17f8000003, 0xffffc22f0b3dfff, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc45efffff17, 0xfffff945e167bff, 0x7be2ff3ffefffff, 0x45e167bffe11
  ])
def ekrSpec10_111 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x400000000000
  ], 1, [
    0xcfbc845e67484e0, 0x859efff990cfca8, 0x33fff674bef2117, 0x2295540f83ff5fa, 0xcc864818c867fff, 0xf9fff7fffffffff,
    0xf0b3dfff08bdf17, 0x7908bcce909c022, 0x3dfff3219f9519f, 0x518212f80022f0b, 0x8022f08bcc67d, 0x842f8955ffc08,
    0x40455000008bc00, 0xfff08a40c948a40, 0x9206321822f0b3d, 0x8a4002e0c86321, 0xffffc0060818c86, 0xfffffffffffffff,
    0xfdfffffffffffff, 0xfffffe7ffffffff, 0xefffc45efffff17, 0xfffff845e167bff, 0x7be2ff3ffefffff, 0x5e167bffe11
  ])
def ekrSpec10_112 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x4000000000
  ], 1, [
    0xa643045efafc100, 0x859efffbef26337, 0xc3ffefafd90c117, 0xc866bbf9498ca05, 0xcf7933a5f793218, 0xf9fff7ffffff7ff,
    0xf0b3dfff08bdf17, 0x8608bdf5f820822, 0x3dfef7de4c66f4c, 0xffe005006022f0b, 0xf80022d08bdffaa, 0x90000602aa00004,
    0x4066b8fff88a422, 0xc86001820632180, 0x4ce97de40060818, 0x19f1519f797de, 0xffff80290325f79, 0xfffffffff7fffff,
    0xfcffffffffff7ff, 0xfffffe7ffffffff, 0xe7ffc45efffff17, 0xfffff845e167bff, 0x7be2ff3ffefffff, 0x5a167bffe11
  ])
def ekrSpec10_113 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x100000000
  ], 1, [
    0xa643001efafc100, 0x859efffbfff6337, 0xc19befafd90c117, 0xc866bbf9498ca05, 0xcfff33a5f793218, 0xf9fff7ffffff7ff,
    0xf0b3dfff08bdf07, 0x86003df5f820822, 0x3dfef7ffec66f4c, 0xffe005006022f03, 0x780000d003dffaa, 0x90000602aa00004,
    0x406698fff08a422, 0xc86001820632180, 0xece97de40040818, 0x19f1519f797ff, 0xffff802d0325f79, 0xfffffffff7fffff,
    0xfcfff3ffffff7ff, 0xfffffe7ffffffff, 0xe7ff845efffef07, 0xfffff845e167bff, 0x7be2ff3ffefffff, 0x5a067bffe11
  ])
def ekrSpec10_114 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000
  ], 1, [
    0x5fffc04065000e0, 0x859efffbfffffcd, 0xa84e065004e0117, 0xf791e0c633e3dfc, 0xcf7f397ec867de5, 0xf9fff7ffffff7ff,
    0xf0b3dfff08b5f07, 0xff8880ca009c022, 0x3dfef7fffff9abf, 0x12f80022d03, 0x10800200880c655, 0x40042f0b5dffc08,
    0x1c0c06001800, 0xf7908a40c97de40, 0xff5fb2180290325, 0x8a4c06f0c867ff, 0xffff802d013cc86, 0xfffffffff7fffff,
    0xfcf7f3bfffff7ff, 0xfffffe7ffffffff, 0xe7bf845afffee07, 0xfffff845e167bff, 0x7be2ff3ffefffff, 0x5a067bfde11
  ])
def ekrSpec10_115 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x10
  ], 1, [
    0xa643001afafc100, 0x849e66b3fff6337, 0xc18befafd904007, 0xc866bbf9498ca05, 0xce7f3b7ffff3218, 0xf9fff7ffffff7ff,
    0xf0b3dfff00b5f07, 0x86003df5f820822, 0x3ccc67ffec66f4c, 0xffe005002000d01, 0x700000d003dffaa, 0x90000602aa00000,
    0x406698e7f08a402, 0xc86001820632180, 0xece97de40040018, 0x19f1519f797ff, 0xffff802d033dfef, 0xfffffffff7fffff,
    0xfce7f3b7ffff7ff, 0xfffffa7ffffffff, 0xe73f805afffee07, 0xfffff845e167bff, 0x7be2ff3ffefffff, 0x5a067bfde01
  ])
def ekrSpec10_116 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x100000000000000, 0x0
  ], 1, [
    0x5fffc04065000e0, 0x586fffbfffffcd, 0xa846065004e0010, 0xf791e0c633e3dfc, 0xca7f3b3ffff7de5, 0xf9fff7ffffff7ff,
    0xf0b3dfef00b5f07, 0xff8880ca009c022, 0xdfef7fffff9abf, 0x12f80002003, 0x10800200880c655, 0x400403035dffc08,
    0x1c0806001800, 0xf6908a40c97da40, 0xff5fb2180290325, 0xa4c06f0c867ff, 0xffff802d033dfef, 0xfffffffff7fffff,
    0xfca7f3b3ffff7ff, 0xfffff87ffffffff, 0xe53f805afffee07, 0xfffff845e167bfd, 0x6be2ff3ffefffff, 0x5a067bfde01
  ])
def ekrSpec10_117 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x200000000000, 0x0
  ], 1, [
    0x5fffc04065000e0, 0x182fff99bfffcd, 0xa846065004e0010, 0xfff9e0c633e3dfc, 0xca3f2b3ffff7fff, 0xf9fff7ffffff7ff,
    0xf033dfef00b5f07, 0xff8080ca009c022, 0x5fef337fff9abf, 0x2f80002003, 0x10800200880c655, 0x400403035dffc00,
    0x1c0806001000, 0xf6908bc0c97da40, 0xff5fb21802d0325, 0xb4c06f0c86337, 0xffff802d033dfef, 0xfffffffff7fffff,
    0xfca3f2b3ffff7ff, 0xfffff87ffffffff, 0xe51f805afffea07, 0xfffff845e067bfd, 0x6be0ff3ffefffff, 0x5a067bfde01
  ])
def ekrSpec10_118 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x10000000000000, 0x0, 0x0
  ], 1, [
    0xa000001a1afc000, 0x809e00006e06332, 0x5447efffc5e6006, 0xfffffffffc1f353, 0xca2f0b3ffff7fff, 0xf9fff7ffffff7ff,
    0xd033dfef00b5f07, 0x3435f800022, 0x3c0000dc0c66540, 0xffe006500000d01, 0x2d003df1ee, 0x90040000f063000,
    0x406618a2900a402, 0xc8608b404f32180, 0xca00dc002d013c, 0xb5f01a9fff0dc, 0xffff802d033dfef, 0xfffffffff7fffff,
    0xfca2f0b3ffff7ff, 0xfffff87ffffffff, 0xe517805afffe207, 0xfefff845a067bfd, 0x6be0ff3ffefffff, 0x5a067bfde01
  ])
def ekrSpec10_119 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x10000000000
  ], 1, [
    0xed16805a1efc040, 0x819eff786e0fb3e, 0x3045e1efc440016, 0xc867ff2fcb5a0cf, 0xc22002003707ffe, 0xf9fff7ffffff7ff,
    0xd033dfef00b5f07, 0x2d00b43df808002, 0x3dfef0dc1f67dda, 0xffe000600002d03, 0x2d00b431fa, 0x9000010000f8000,
    0x679822900b402, 0xfef001000632180, 0xca00dc002d033d, 0x11200003700dc, 0xffff80200200360, 0xfffffffff7fffff,
    0xf822f0b3dfff7ff, 0xfffff87ffffffff, 0xe117805afffe207, 0xfefff805a067bfd, 0x6be0ff3ffefffff, 0x4a067bfde01
  ])
def ekrSpec10_120 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x8000000000
  ], 1, [
    0xae47005a9afc100, 0x819eff7a6f2633f, 0xc045e9afc104016, 0xc867fff94b9ca0f, 0x822903253793218, 0xf9fff7ffffff7fb,
    0xd033dfef00b5f07, 0x8e00b535f820002, 0x3dfed4de4c67f5c, 0xffe005000002d03, 0x100002c00b539aa, 0x90000002aa00000,
    0x659822f00a402, 0xc86001000632180, 0x4ce94de40040018, 0x11f05193790de, 0xf7ff00210325369, 0xfffffffff7fffff,
    0xf822f0b3dfff7ff, 0xfffff87ffdfffff, 0xe117805abffe207, 0xfefff805a067bfd, 0x6be0ff3ffe7ffff, 0x42067bfde01
  ])
def ekrSpec10_121 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x40000000000
  ], 1, [
    0xc9bc805a6fc8080, 0x819eff79b8cfea8, 0x3045e6fc84e0016, 0xa2d5540f82525fa, 0x80060818dc63ffe, 0xf9fef3ffffff7fb,
    0xd033dfef00b5f07, 0x7900b4df901c002, 0x35fed3719fd5193, 0xd18002f80002d03, 0xc00b4d6ff, 0x10055ffc00,
    0x451000000b400, 0xfef00b40cd68b40, 0x9a063718021033d, 0xb4002e0dc6371, 0xf7ff00000018dc6, 0xfffffffff7ffdff,
    0xf822f0b3dfff3ff, 0xfffff87ffdfff7f, 0xe117805a3ffe207, 0xfefff005a067bfd, 0x6be0ff3ffe7ffff, 0x2067bfde01
  ])
def ekrSpec10_122 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000000
  ], 1, [
    0xe914805a3ffc000, 0x819eff78fe0ff3a, 0x3045e3ffc440016, 0xc8e75d2fca520ca, 0x822002007f03ffe, 0xf9fef3ffdfef7fb,
    0xd033dfef00b5f07, 0x2900b47ff808002, 0x35fad1fc1fe75d2, 0xffe000600002d03, 0x800b473ff, 0x900001000078000,
    0x451822900b402, 0xfef003000e72380, 0x1ca01fc0001033d, 0x30200007f01fc, 0xf7fd000002007e0, 0xdffffdfff3ffdff,
    0xf822f0b3dfff3ff, 0xfffff87ffdfff7f, 0xe117805a3ffe207, 0xfefff005a067bfd, 0x69e0ff3ffe7ffff, 0x67bfde01
  ])
def ekrSpec10_123 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x10000
  ], 1, [
    0x5f7f8008d030000, 0x819eff79ffe18df, 0xe000cd030184016, 0x3703ebf633ccfad, 0x822f0b3da2d0dc0, 0xf9fef3ffdfcf7fb,
    0xd033dfef00b4f07, 0xff0011a06030002, 0x35f2d3ffc31bebe, 0x2e0007800002d03, 0x10000000011ad00, 0x40000100ff10800,
    0x10022f001000, 0x36000800800d800, 0xc3df68b00000200, 0x80f07d9a2d3ff, 0xf7fc0000033da2d, 0xdffff9fff3ffdff,
    0xf822f0b3dfff3ff, 0xfffff83ffdfff7f, 0xe117805a3fde207, 0xfefff005a067bfd, 0x69e0ff3ffe7ffbf, 0x67bede01
  ])
def ekrSpec10_124 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x8000
  ], 1, [
    0x577f8040e500000, 0x819eff79ffe9ccd, 0xa0440e5005e0016, 0x3791e0c633c6ff8, 0x822f093dc8e0de4, 0xf9fef3ffdfcf7fb,
    0xd033dfef00b0e07, 0xff0081ca003c002, 0x35f2d3bfd399abe, 0x5f80002c03, 0x10000000081ce55, 0x40000100ff7b800,
    0x100006001000, 0x36900a40c94da40, 0xd35f72380000325, 0xa4c07f1c8e3df, 0xf7fc0000013dc0e, 0xdffff9fff3ffdff,
    0xf822f0b3dfff3ff, 0xffff783bfdfff7f, 0xe11780583fdc207, 0xfefff005a067bfd, 0x69e0ff3ffe7bfbf, 0x67be5e01
  ])
def ekrSpec10_125 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x1000000
  ], 1, [
    0xf64300029afc000, 0x819eff79dfe6b7f, 0xc001e9afc104016, 0xd467bbfd698ca00, 0x822f03253793518, 0xf9fef3dfdfcf7fb,
    0xd033dfef0030e07, 0x86003535f820002, 0x35f2d3bfcd6ffec, 0xffe001000000c03, 0x1000000003539aa, 0xc0000000aa00000,
    0x451022f00b400, 0xd06001000637180, 0xcdf94de00000018, 0x10e05193793df, 0xf7fc00000325329, 0xdffff9fff3bfdff,
    0xf822f0b3dfff3df, 0xfffe783bfdfff7f, 0xe11780183fdc207, 0xfefff005a067bfd, 0x69c0ff3ffe7bfbf, 0x66be5e01
  ])
def ekrSpec10_126 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x400
  ], 1, [
    0xf77f80009030000, 0x819eff79cfe39ff, 0xe000c9030104016, 0x6707ebfe73ccea8, 0x822f0b3d2291dc0, 0xf9fef39fdfcf7fb,
    0xd033dfef0020e07, 0xfb0011206020002, 0x35f2d3bfc73ffee, 0x2e0001000000803, 0x100000000112900, 0x80000100ac10800,
    0x50022f003000, 0x72000800801f800, 0xc7ff48a00000200, 0x80e07492293df, 0xf7fc00000335229, 0xdffff9fff39fdff,
    0xf822f0b3dfff39f, 0xfffe783bfdfff7f, 0xe11780103f5c207, 0xfefff005a067bfd, 0x69c0fd3ffe7bfbf, 0x66be5a01
  ])
def ekrSpec10_127 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x40000, 0x0
  ], 1, [
    0x74500009070000, 0x801cfc70452003f, 0xd045efffc5e4016, 0xf7fff18dceb5a, 0x82290325fff003c, 0xe9fef39fdfcf7fb,
    0xd033dfef0000e07, 0x8a00b520e020002, 0x31f0c08a4007e0e, 0x7f4001000000000, 0x100000000b5f966, 0x100f863000,
    0x451022f008000, 0x3404f00000, 0x40c948a00000134, 0x34e05a9fff08a, 0xf7fc00000325f2d, 0xdffff9fff39fdff,
    0xf822f0b3dfff39f, 0xfffe6839fdfff7f, 0xe11780003f1c207, 0xfefff005a067bfd, 0x69c0fd3ffe33fbf, 0x66be5a01
  ])
def ekrSpec10_128 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000, 0x0
  ], 1, [
    0x7610000d030000, 0x800cfe2145a0017, 0xd045efffc5e4016, 0xf2bff18d4ef52, 0x822d0335fff003c, 0xe9fee39fdfcf7fb,
    0x5033dfef0000e07, 0xc200b5a06030002, 0x11f0428b4002e0e, 0x6f4001800000000, 0x100000000b1fd66, 0x100bc63000,
    0x400022f008000, 0x1404f00000, 0x40cd68b00000134, 0x34e07a9fff08b, 0xf7fc00000335f2d, 0xdffff9fff39fdff,
    0xf022f0b3dfff39f, 0xfffe6839bdfff7f, 0xe11780002f1c207, 0xfeff7004a067bfd, 0x69c0fd3ffe13fbf, 0x66be5a01
  ])
def ekrSpec10_129 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x2000, 0x0
  ], 1, [
    0x3780000fd00000, 0x81003f01c1c9480, 0x5045efffc5e4012, 0x22f01e318c4eff2, 0x820e0839fff08bc, 0xe1fee39fdfcf7fb,
    0x5033dfed0000e07, 0xf000b1fa0038002, 0x7203839290006, 0x654001a00000002, 0xb1fff7, 0x100ac73800,
    0x4000220008000, 0x22900940cf48a40, 0x920e7e380000335, 0x94207e9fff083, 0xf7fc00000031f2d, 0xdffff9fff39fdff,
    0xf022f0b3dfff39f, 0xfffe6038bdfff7f, 0xa11780002b1c207, 0xfeff7004a067bfd, 0x29c0fd3ffe11fbf, 0x66be5a01
  ])
def ekrSpec10_130 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x800, 0x0
  ], 1, [
    0x1380000ff80000, 0x1801b01c8cd680, 0x5045efffc5e4012, 0xa2f01e318c4e7f2, 0x82060819fff08bc, 0xe1fee39fdfcf7fb,
    0x5033df6d0000a07, 0x700091ff0018002, 0x3202819ad0002, 0xe54000200000003, 0xb1ffff, 0x100a472800,
    0x4000220008000, 0xa2d00940cf68b40, 0x9a067f180000335, 0x90203e9fff081, 0xf7fc00000011f2d, 0xdffff9fff39fdff,
    0xf022f0b3dfff39f, 0xfffe4028bdfff7f, 0xa11780002b14207, 0xfeff7004a067bed, 0x21c0fd3ffe117bf, 0x66be5a01
  ])
def ekrSpec10_131 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x10000000000000, 0x0
  ], 1, [
    0xe11000003ffc000, 0x19e9148ce4fffa, 0x1045e3ffc440012, 0xe7f75d2fc8420c2, 0x82220a087f208bc, 0xe1fee39fdfcf7fb,
    0x4033df6d0000207, 0x2900907ff808002, 0x352290889fff5c2, 0xffe000200000003, 0x9073ff, 0x1000070000,
    0x4100229009000, 0xf2d009000e7c300, 0x9f801f800000335, 0x90200007f0088, 0xf7fc00000200720, 0xdffff9fff39fdff,
    0xe022f0b3dfff39f, 0xfffe4008bdfff7f, 0xa11780002b04207, 0xbeff70048067bed, 0x20c0fd3ffe117bf, 0x66be5a01
  ])
def ekrSpec10_132 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x8000000000000, 0x0
  ], 1, [
    0xf11000001efc000, 0x19e91684e6ffff, 0x45e1efc440012, 0xe6f7ddafe8420c2, 0x82230b083f208bc, 0xe1fee39bdfcf7fb,
    0x4033df6d0000207, 0x2900903df808000, 0x3522d088dffffe2, 0xffe000200000003, 0x8031fa, 0x1000030000,
    0x10022d009000, 0xf2d00100067d100, 0xdfc00d800000335, 0x9020000370088, 0xf7fc00000300320, 0xdffff9fff19fdff,
    0xc022f0b3dfff39b, 0xfffe4008bdfff7f, 0xa11780002b04207, 0x9eff70008067bed, 0x2040fd3ffe117bf, 0x66be5a01
  ])
def ekrSpec10_133 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x1000000000, 0x0
  ], 1, [
    0xf17900000648000, 0x19ef96807ef9ff, 0x804520648440000, 0xe2f7fffffc42ce0, 0x802f0b3c0f308bc, 0xe1fee38bdfcf7fb,
    0x4033df2d0000207, 0xfb00800c9008000, 0x35f2d00bdf3ffe2, 0x518000200000003, 0x100000000800078, 0x1000c10800,
    0x10020e001000, 0xf2d00100801c800, 0xc7cf00000000335, 0x102064000000b, 0xf7fc00000334021, 0xdffff9fff09fdff,
    0xc022f0b3dfff38b, 0xfffe0008bdfff7f, 0xa11780002b04207, 0x9eff70008067be5, 0x2040fc3ffe117bf, 0x66be5a00
  ])
def ekrSpec10_134 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x200000, 0x0
  ], 1, [
    0xd17900000648000, 0x192f96801ef8ed, 0xc04520648440000, 0xa2f7fffffc46ff0, 0x800f0b3c0ff08bc, 0xe1fee28bdfcf7fb,
    0x40335f2d0000207, 0xf300000c9008000, 0x25f2d003df1dba2, 0x518000000000003, 0x100000000800078, 0x1008c10800,
    0x100206000000, 0xf2d00100c00c800, 0xc34f00000000335, 0x207e0000003, 0xf7fc0000033402d, 0xdffff9fff08fdff,
    0xc022f0b3dfff28b, 0xfffe0008bdfff7f, 0xa11780002304207, 0x9eff70008066be5, 0x40fc3ffc117bf, 0x66be5a00
  ])
def ekrSpec10_135 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x200000
  ], 1, [
    0xd17900000668000, 0x19af96801ef8fd, 0x8045a0668440000, 0x2207fecfb042ce0, 0x800f093c00008bc, 0xe1fee08bdfcf7fb,
    0x335f2d0000207, 0xf200000cd000000, 0x35f2d003df1fba2, 0x798000000000003, 0x100000000000078, 0x1000c10800,
    0x6000000, 0xf2d00000800c800, 0xc34f00000000335, 0x640000003, 0xf7fc00000134000, 0xdffff9fff08bdff,
    0xc022f0b3dfff08b, 0xfffe0008bdfff7f, 0xa11780000304207, 0x9eff70000066be5, 0x40fc3fdc117bf, 0x669e5a00
  ])
def ekrSpec10_136 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x100000
  ], 1, [
    0x517900009070000, 0x19af96845e18ff, 0xc041c9070504000, 0x2205fff63042ea0, 0x22f0b3d2290880, 0xe1fee08bdfcf7fb,
    0x335f2d0000207, 0xf2000120e000000, 0x35f2c08bc31fea2, 0x7e0000000000003, 0x100000000012900, 0x1000c10800,
    0x22f000000, 0x32000000800c800, 0xc3cf48a00000200, 0x2074122808b, 0xf7f800000334229, 0xdffff9fff08bdff,
    0xc022f0b3dfff08b, 0xbffe0008bdfff7f, 0xa11780000304207, 0x9eff70000066be5, 0x40fc3fdc117bf, 0x668e5a00
  ])
def ekrSpec10_137 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x80000
  ], 1, [
    0x51790000d030000, 0x19af96045e18df, 0xc040cd030584000, 0x22016bf63042fa0, 0x22f0b3da2d0880, 0xe1fec08bdfcf7fb,
    0x334f2d0000207, 0xf20001a06000000, 0x31f2c08bc31bea2, 0x2e0000000000003, 0x10000000001ad00, 0x1000c10800,
    0x22f000000, 0x32000000800c800, 0xc3cf68b00000200, 0x207c1a2c08b, 0xf7f80000033422d, 0xdffff9fff08bdff,
    0x8022f0b3dfff08b, 0xbdfe0008bdfff7f, 0xa11780000304206, 0x9eff600000669e5, 0x40fc3fdc117bf, 0x66865a00
  ])
def ekrSpec10_138 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x20000
  ], 1, [
    0x51790000e500000, 0x19a796001e9ccd, 0x80440e5005e0000, 0x229140c63042ff0, 0xf093dc8e08a4, 0xc1fec08bdfcf7fb,
    0x334f2c0000207, 0xf20001ca0000000, 0x31f2c003d399aa2, 0x2, 0x100000000010e55, 0x1000c10800,
    0x6000000, 0x32900000c90ca00, 0xc34f72300000324, 0x7e1c8e003, 0xf7f80000013400c, 0xdffff9fff08bdff,
    0x8022f0b3dfff08b, 0xbdfc0008bdfff7b, 0x811780000304204, 0x9eff600000669e5, 0x40fc3fdc1179f, 0x66845a00
  ])
def ekrSpec10_139 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x40000000
  ], 1, [
    0xc13800006780000, 0x19a796000cffe8, 0x4526fc84e0000, 0x22d1540780425f0, 0x60818dc608bc, 0x81fec08bcfcf7fb,
    0x334f2c0000207, 0x700000cf9000000, 0x30f2c0019ffd182, 0xd18000000000000, 0x67f, 0x1000410800,
    0x0, 0x22c00000cd3cb00, 0x8f0637100000334, 0x2e0dc6001, 0xf7b800000010004, 0xdf7ff9fff08bdff,
    0x8022f0b3dfff08b, 0xbdf80008bdfff7b, 0x811780000304200, 0x9eff600000669e5, 0x40fc3fdc1179f, 0x26845800
  ])
def ekrSpec10_140 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x20000000
  ], 1, [
    0xe11000003790000, 0x19a7960444fffa, 0x45e3ffc440000, 0x20e15d2788420c0, 0x2220a007f008bc, 0x81fec08bcecf7fb,
    0x334f2c0000207, 0x2000006ff000000, 0x30e2c0889fff5c2, 0xdf8000000000000, 0x237f, 0x1000010000,
    0x229000000, 0x22c000000c3c300, 0x8f801f800000134, 0x200007e0088, 0xf3b800000000220, 0xdf77f9fff08bdff,
    0x8022f0b3dfff08b, 0xbdf80008bdfff7b, 0x811780000304200, 0x9eff600000669e5, 0x40fc3fdc1179f, 0x6845800
  ])
def ekrSpec10_141 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x800000
  ], 1, [
    0xf11000001690000, 0x19a7160446ffff, 0x45e1efc440000, 0x20615da728420c0, 0x2230b0037008bc, 0x81fec08bcacf7fb,
    0x134f2c0000207, 0x2000002df000000, 0x30a2c088dffffe2, 0x978000000000000, 0x217a, 0x1000010000,
    0x22d000000, 0x22c00000043c100, 0xcec00d800000034, 0x20000360088, 0xf1b800000000220, 0xdf57f9fff08bdff,
    0x8022f0b3dfff08b, 0xbdf80008bdfff3b, 0x811780000304200, 0x9eff600000269e5, 0x40fc3fdc1179d, 0x6045800
  ])
def ekrSpec10_142 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x10, 0x0
  ], 1, [
    0x17800001500000, 0x310041c9480, 0x4045efffc5e4000, 0x22f018310842ff0, 0x22f0b3dfff08bc, 0x81fec08bc2cf7fb,
    0x134e2c0000207, 0xf00000ea0000000, 0x2200839290002, 0x40000000000000, 0x2777, 0x1000c10800,
    0x220000000, 0x228000004d08a00, 0x820e7e300000030, 0x207a1fee083, 0xf0b80000003022c, 0xdf17f9fff08bdff,
    0x8022f0b3dfff08b, 0x9df80008bdfff3b, 0x811780000304200, 0x9eff600000269c5, 0x40f43fdc1178d, 0x6045800
  ])
def ekrSpec10_143 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x8, 0x0
  ], 1, [
    0x13800001780000, 0x110040cd680, 0x4045efffc5e4000, 0x22f0183108427f0, 0x22f0b3dfff08bc, 0x81fec08bc2cf7fb,
    0x130a2c0000207, 0x700000af0000000, 0x2200819ad0002, 0x840000000000000, 0x237f, 0x1000410800,
    0x220000000, 0x22c000004c28b00, 0x82067f100000030, 0x20381fee081, 0xf0b80000003022c, 0xdf17f9fff08bdff,
    0x8022f0b3dfff08b, 0x8df80008bdfff2b, 0x811780000304200, 0x9eff60000026145, 0x40f03fdc11785, 0x6045800
  ])
def ekrSpec10_144 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x400000, 0x0
  ], 1, [
    0x517900001010000, 0x8116045e18df, 0xc000c9030104000, 0x223119f10842ff0, 0x22f0b3dfff088c, 0x81fec08bc2cf7fb,
    0x30a2c0000207, 0xf20000202000000, 0x1022c08bc31bea2, 0x60000000000000, 0x100000000002100, 0x1000c10800,
    0x22f000000, 0x220000000008800, 0xc2cf48a00000000, 0x2078122808b, 0xf0b80000003022c, 0xdf17f9fff08bdff,
    0x8022f0b3dfff08b, 0x8df80008bdfff0b, 0x811780000304200, 0x9eff60000006145, 0x40f03fd811785, 0x6045800
  ])
def ekrSpec10_145 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x4000000
  ], 1, [
    0xf11000001690000, 0x181160442fb7f, 0x45e1efc440000, 0x6019a108420c0, 0x221030037008bc, 0x81fec08bc2cf7fb,
    0x3022c0000207, 0x2000002d2000000, 0x3022c0885f6ffe2, 0x860000000000000, 0x217a, 0x1000010000,
    0x22d000000, 0x22c000000400100, 0x40c00d800000030, 0x20000360088, 0xf0b800000000220, 0xdf17f9fff08bdff,
    0x8022f0b3dfff08b, 0x85f80008bdfff0b, 0x811780000304200, 0x9eff60000006045, 0x40f03fd811785, 0x2045800
  ])
def ekrSpec10_146 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x2000000
  ], 1, [
    0xe04100001290000, 0x1811604526b7f, 0xc001e9afc104000, 0x6019f10800a00, 0x22903253790018, 0x81eec08bc2cf7e9,
    0x3022c0000207, 0x820000252000000, 0x3022808a4d65fe0, 0x860000000000000, 0x10000000000210a, 0x800000,
    0x22f000000, 0x4000000400100, 0x40c90da00000010, 0x2050136808a, 0xf09800000000228, 0xdf17f9fff08bdfe,
    0x8022f0b3dfff08b, 0x85f80008bdeff0b, 0x811780000304200, 0x9e7f60000006045, 0x40b03fd811785, 0x45800
  ])
def ekrSpec10_147 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x1000
  ], 1, [
    0xe17900000200000, 0x18116005e79bf, 0x8045a0668440000, 0x220019c10042ce0, 0x2f0b3c00008bc, 0x81eac08bc2cf3a9,
    0x3022c0000207, 0xf200000c0000000, 0x2022800bdf357c2, 0x0, 0x100000000000018, 0x1000c10800,
    0xe000000, 0x22c000000008800, 0xc2cf00000000000, 0xb, 0xf09800000000000, 0xdf17f9fff08bcee,
    0x8022f0b3dfff08b, 0x85f80008bdeef0b, 0x811780000304200, 0x9e7f20000006045, 0x40303fd811785, 0x44800
  ])
def ekrSpec10_148 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x800
  ], 1, [
    0xc17900001010000, 0x18116045e39af, 0xc001c9070104000, 0x220019f00040ea0, 0x22f0b3d2290880, 0x81eac08bc2cf388,
    0x3022c0000205, 0xf20000202000000, 0x2022008bc6357c2, 0x60000000000000, 0x100000000002100, 0x1000c10800,
    0x22f000000, 0x220000000008800, 0xc2cf08800000000, 0x2010022808b, 0xf08800000000220, 0xdf17f9fff08bcec,
    0x8022f0b3dfff08b, 0x85780008bdeef0b, 0x811780000304200, 0x9e7f20000006045, 0x40301dd811785, 0x44000
  ])
def ekrSpec10_149 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x100000000, 0x0
  ], 1, [
    0x417900001010000, 0x18116045e10ab, 0xc041c9070504000, 0x221019f00042ff0, 0x22f0b3d22f0884, 0x80e2c08bc2cf388,
    0x3022c0000201, 0xf20000202000000, 0x22008bc215682, 0x60000000000000, 0x100000000002100, 0x1000c10800,
    0x22f000000, 0x220000000008800, 0xc2cf08800000000, 0x2018022808b, 0xf08800000000220, 0xdf17f9fff08bcec,
    0x8022f0b3dfff08b, 0x84780008bcecf0b, 0x811780000304200, 0x9e7700000006045, 0x40300dd811785, 0x44000
  ])
def ekrSpec10_150 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x4000000000000, 0x0, 0x0
  ], 1, [
    0x14100001010000, 0x181020452000b, 0xc045efffc5e4000, 0x2f019f10842ff0, 0x229033dfff00bc, 0xe2808bc2cf388,
    0x302240000201, 0x820000202000000, 0x20008a4005602, 0x60000000000000, 0x100000000002100, 0x1000800000,
    0x22f000000, 0xc00000, 0x40c908800000000, 0x201802ec08a, 0xf08800000000220, 0xdf17f9fff08bcec,
    0x8022f0b3dfff08b, 0x84580008bcecf0a, 0x811780000304200, 0x9e3300000006044, 0x403005d811785, 0x44000
  ])
def ekrSpec10_151 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x2000000000000, 0x0, 0x0
  ], 1, [
    0x16100001010000, 0x8100045a0003, 0xc045efffc5e4000, 0x2f019f10842ff0, 0x22d033dfff00bc, 0xa2008bc2cf388,
    0x102240000201, 0xc20000202000000, 0x20008b4000602, 0x60000000000000, 0x100000000002100, 0x1000c00000,
    0x22f000000, 0x400000, 0x40cd08800000000, 0x201002ec08b, 0xf08800000000220, 0xdf17f9fff08bcec,
    0x8022f0b3dfff08b, 0x84580008bcacf08, 0x811780000304200, 0x9e1100000002044, 0x402005d811785, 0x44000
  ])
def ekrSpec10_152 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x20000000000, 0x0
  ], 1, [
    0x17900000000000, 0x8110005e1183, 0x8045a0668440000, 0x222019f10842ce0, 0x2f0b3c03108bc, 0x22008bc2cf388,
    0x102200000200, 0xf20000080000000, 0x22000bc211682, 0x0, 0x100000000000010, 0x1000c10800,
    0x20e000000, 0x220000000008800, 0xc2cf00000000000, 0x2000000000b, 0xf08800000000020, 0xdf17f9fff08bcec,
    0x8022f0b3dfff08b, 0x84180008bc2cf08, 0x11780000304200, 0x9e1100000002044, 0x400004d011785, 0x44000
  ])
def ekrSpec10_153 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x2000000000000, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0x13800000000000, 0x110000c1080, 0x45e67484e0000, 0x2290100100425f0, 0x60818c8608bc, 0x22008bc0c9088,
    0x2200000200, 0xf20000202000000, 0x22008bc210602, 0x20000000000000, 0x100000000000100, 0x1000c10800,
    0xf000000, 0x220000000008800, 0xc2cf08800000000, 0x8b, 0xf08800000000000, 0xdf17f9fff08bc2c,
    0x8002f0b3dfff08b, 0x84180008bc2cf08, 0x11780000304200, 0x9e1100000000044, 0x4000044011785, 0x44000
  ])
def ekrSpec10_154 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x20000000000, 0x0, 0x0, 0x0, 0x0, 0x0
  ], 1, [
    0x4100001010000, 0x11004520003, 0xc045afafc100000, 0x6019f10800a00, 0x290325f690018, 0x8bc24f000,
    0x2200000000, 0xf20000202000000, 0x22008bc210602, 0x60000000000000, 0x100000000002100, 0xc10800,
    0x2f000000, 0x220000000008800, 0xc2cf08800000000, 0x2000022008b, 0xf08800000000220, 0xdf17f9ffe08bc2c,
    0x8002d0b3dfef08b, 0x84180008bc2cf08, 0x1780000304200, 0x9e1100000000044, 0x4000044011785, 0x44000
  ])
def ekrSpec10_155 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x10000, 0x0
  ], 1, [
    0x13800000000000, 0x110000c1080, 0x4005afffc1e0000, 0x22f0183108427f0, 0x40019fef08bc, 0x22008bc2cf088,
    0x2200000200, 0x700000000000000, 0x2200018210002, 0x40000000000000, 0x2000, 0x410800,
    0x20000000, 0x220000000008800, 0x820600000000000, 0x20000220001, 0xf08800000000220, 0xdf17f9ffe08bc2c,
    0x8002d033dfef08b, 0x84180008bc2cf08, 0x1680000304000, 0x9e1100000000044, 0x4000044001785, 0x44000
  ])
def ekrSpec10_156 : List Nat × Nat × List Nat := ([
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x0, 0x0,
    0x0, 0x0, 0x0, 0x0, 0x100, 0x0
  ], 1, [
    0x4000001010000, 0x4520003, 0xc0058fffc1c0000, 0xf019f10802b50, 0x210325fed003c, 0x22008bc2ce088,
    0x2200000200, 0x820000202000000, 0x8a4000600, 0x60000000000000, 0x2100, 0x800000,
    0x25000000, 0x0, 0x40c908800000000, 0x2000022000a, 0xe08800000000220, 0xdf17f9ffc08bc2c,
    0x80025033dfed08b, 0x84180008b42cf08, 0x1280000204000, 0x9e1100000000044, 0x4000044001685, 0x44000
  ])
def subSpecT10_0 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 4 ekrSpec10_4 (FastTree.node 2 ekrSpec10_2 (FastTree.node 1 ekrSpec10_1 (FastTree.node 0 ekrSpec10_0 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 3 ekrSpec10_3 FastTree.empty FastTree.empty)) (FastTree.node 7 ekrSpec10_7 (FastTree.node 6 ekrSpec10_6 (FastTree.node 5 ekrSpec10_5 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 8 ekrSpec10_8 FastTree.empty FastTree.empty)))
def subSpecT10_1 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 14 ekrSpec10_14 (FastTree.node 12 ekrSpec10_12 (FastTree.node 11 ekrSpec10_11 (FastTree.node 10 ekrSpec10_10 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 13 ekrSpec10_13 FastTree.empty FastTree.empty)) (FastTree.node 17 ekrSpec10_17 (FastTree.node 16 ekrSpec10_16 (FastTree.node 15 ekrSpec10_15 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 18 ekrSpec10_18 FastTree.empty FastTree.empty)))
def subSpecT10_2 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 24 ekrSpec10_24 (FastTree.node 22 ekrSpec10_22 (FastTree.node 21 ekrSpec10_21 (FastTree.node 20 ekrSpec10_20 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 23 ekrSpec10_23 FastTree.empty FastTree.empty)) (FastTree.node 27 ekrSpec10_27 (FastTree.node 26 ekrSpec10_26 (FastTree.node 25 ekrSpec10_25 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 28 ekrSpec10_28 FastTree.empty FastTree.empty)))
def subSpecT10_3 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 34 ekrSpec10_34 (FastTree.node 32 ekrSpec10_32 (FastTree.node 31 ekrSpec10_31 (FastTree.node 30 ekrSpec10_30 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 33 ekrSpec10_33 FastTree.empty FastTree.empty)) (FastTree.node 37 ekrSpec10_37 (FastTree.node 36 ekrSpec10_36 (FastTree.node 35 ekrSpec10_35 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 38 ekrSpec10_38 FastTree.empty FastTree.empty)))
def subSpecT10_4 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 44 ekrSpec10_44 (FastTree.node 42 ekrSpec10_42 (FastTree.node 41 ekrSpec10_41 (FastTree.node 40 ekrSpec10_40 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 43 ekrSpec10_43 FastTree.empty FastTree.empty)) (FastTree.node 47 ekrSpec10_47 (FastTree.node 46 ekrSpec10_46 (FastTree.node 45 ekrSpec10_45 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 48 ekrSpec10_48 FastTree.empty FastTree.empty)))
def subSpecT10_5 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 54 ekrSpec10_54 (FastTree.node 52 ekrSpec10_52 (FastTree.node 51 ekrSpec10_51 (FastTree.node 50 ekrSpec10_50 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 53 ekrSpec10_53 FastTree.empty FastTree.empty)) (FastTree.node 57 ekrSpec10_57 (FastTree.node 56 ekrSpec10_56 (FastTree.node 55 ekrSpec10_55 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 58 ekrSpec10_58 FastTree.empty FastTree.empty)))
def subSpecT10_6 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 64 ekrSpec10_64 (FastTree.node 62 ekrSpec10_62 (FastTree.node 61 ekrSpec10_61 (FastTree.node 60 ekrSpec10_60 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 63 ekrSpec10_63 FastTree.empty FastTree.empty)) (FastTree.node 67 ekrSpec10_67 (FastTree.node 66 ekrSpec10_66 (FastTree.node 65 ekrSpec10_65 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 68 ekrSpec10_68 FastTree.empty FastTree.empty)))
def subSpecT10_7 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 74 ekrSpec10_74 (FastTree.node 72 ekrSpec10_72 (FastTree.node 71 ekrSpec10_71 (FastTree.node 70 ekrSpec10_70 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 73 ekrSpec10_73 FastTree.empty FastTree.empty)) (FastTree.node 76 ekrSpec10_76 (FastTree.node 75 ekrSpec10_75 FastTree.empty FastTree.empty) (FastTree.node 77 ekrSpec10_77 FastTree.empty FastTree.empty)))
def subSpecT10_8 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 39 ekrSpec10_39 (FastTree.node 19 ekrSpec10_19 (FastTree.node 9 ekrSpec10_9 subSpecT10_0 subSpecT10_1) (FastTree.node 29 ekrSpec10_29 subSpecT10_2 subSpecT10_3)) (FastTree.node 59 ekrSpec10_59 (FastTree.node 49 ekrSpec10_49 subSpecT10_4 subSpecT10_5) (FastTree.node 69 ekrSpec10_69 subSpecT10_6 subSpecT10_7)))
def subSpecT10_9 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 83 ekrSpec10_83 (FastTree.node 81 ekrSpec10_81 (FastTree.node 80 ekrSpec10_80 (FastTree.node 79 ekrSpec10_79 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 82 ekrSpec10_82 FastTree.empty FastTree.empty)) (FastTree.node 86 ekrSpec10_86 (FastTree.node 85 ekrSpec10_85 (FastTree.node 84 ekrSpec10_84 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 87 ekrSpec10_87 FastTree.empty FastTree.empty)))
def subSpecT10_10 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 93 ekrSpec10_93 (FastTree.node 91 ekrSpec10_91 (FastTree.node 90 ekrSpec10_90 (FastTree.node 89 ekrSpec10_89 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 92 ekrSpec10_92 FastTree.empty FastTree.empty)) (FastTree.node 96 ekrSpec10_96 (FastTree.node 95 ekrSpec10_95 (FastTree.node 94 ekrSpec10_94 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 97 ekrSpec10_97 FastTree.empty FastTree.empty)))
def subSpecT10_11 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 103 ekrSpec10_103 (FastTree.node 101 ekrSpec10_101 (FastTree.node 100 ekrSpec10_100 (FastTree.node 99 ekrSpec10_99 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 102 ekrSpec10_102 FastTree.empty FastTree.empty)) (FastTree.node 106 ekrSpec10_106 (FastTree.node 105 ekrSpec10_105 (FastTree.node 104 ekrSpec10_104 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 107 ekrSpec10_107 FastTree.empty FastTree.empty)))
def subSpecT10_12 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 113 ekrSpec10_113 (FastTree.node 111 ekrSpec10_111 (FastTree.node 110 ekrSpec10_110 (FastTree.node 109 ekrSpec10_109 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 112 ekrSpec10_112 FastTree.empty FastTree.empty)) (FastTree.node 116 ekrSpec10_116 (FastTree.node 115 ekrSpec10_115 (FastTree.node 114 ekrSpec10_114 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 117 ekrSpec10_117 FastTree.empty FastTree.empty)))
def subSpecT10_13 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 123 ekrSpec10_123 (FastTree.node 121 ekrSpec10_121 (FastTree.node 120 ekrSpec10_120 (FastTree.node 119 ekrSpec10_119 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 122 ekrSpec10_122 FastTree.empty FastTree.empty)) (FastTree.node 126 ekrSpec10_126 (FastTree.node 125 ekrSpec10_125 (FastTree.node 124 ekrSpec10_124 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 127 ekrSpec10_127 FastTree.empty FastTree.empty)))
def subSpecT10_14 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 133 ekrSpec10_133 (FastTree.node 131 ekrSpec10_131 (FastTree.node 130 ekrSpec10_130 (FastTree.node 129 ekrSpec10_129 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 132 ekrSpec10_132 FastTree.empty FastTree.empty)) (FastTree.node 136 ekrSpec10_136 (FastTree.node 135 ekrSpec10_135 (FastTree.node 134 ekrSpec10_134 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 137 ekrSpec10_137 FastTree.empty FastTree.empty)))
def subSpecT10_15 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 143 ekrSpec10_143 (FastTree.node 141 ekrSpec10_141 (FastTree.node 140 ekrSpec10_140 (FastTree.node 139 ekrSpec10_139 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 142 ekrSpec10_142 FastTree.empty FastTree.empty)) (FastTree.node 146 ekrSpec10_146 (FastTree.node 145 ekrSpec10_145 (FastTree.node 144 ekrSpec10_144 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 147 ekrSpec10_147 FastTree.empty FastTree.empty)))
def subSpecT10_16 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 153 ekrSpec10_153 (FastTree.node 151 ekrSpec10_151 (FastTree.node 150 ekrSpec10_150 (FastTree.node 149 ekrSpec10_149 FastTree.empty FastTree.empty) FastTree.empty) (FastTree.node 152 ekrSpec10_152 FastTree.empty FastTree.empty)) (FastTree.node 155 ekrSpec10_155 (FastTree.node 154 ekrSpec10_154 FastTree.empty FastTree.empty) (FastTree.node 156 ekrSpec10_156 FastTree.empty FastTree.empty)))
def subSpecT10_17 : FastTree (List Nat × Nat × List Nat) := (FastTree.node 118 ekrSpec10_118 (FastTree.node 98 ekrSpec10_98 (FastTree.node 88 ekrSpec10_88 subSpecT10_9 subSpecT10_10) (FastTree.node 108 ekrSpec10_108 subSpecT10_11 subSpecT10_12)) (FastTree.node 138 ekrSpec10_138 (FastTree.node 128 ekrSpec10_128 subSpecT10_13 subSpecT10_14) (FastTree.node 148 ekrSpec10_148 subSpecT10_15 subSpecT10_16)))
def subSpecT10Root : FastTree (List Nat × Nat × List Nat) := (FastTree.node 78 ekrSpec10_78 subSpecT10_8 subSpecT10_17)
def subTree10W_0 : List (List Nat) := [
  [0x14006]
]
def subTree10W_1 : List (List Nat) := [
  [
    0x12006000013006, 0x6000011006000, 0xf006000010, 0xd00600000e006, 0x600000c006000,
    0xa00600000b, 0x8006000009006, 0x6000007006000, 0x5006000006, 0x3006000004006,
    0x6000002006000, 0x6000001, 0x744d007022002, 0x43100741d007449, 0x7546007419007,
    0x45500752400751c, 0x7483007447007, 0x3fe0073ff007482, 0x713300715d007, 0x480071f500713b,
    0x9a007
  ]
]
def subTree10W_2 : List (List Nat) := [
  [0x28006]
]
def subTree10W_3 : List (List Nat) := [
  [
    0x26006000027006, 0x6000025006000, 0x23006000024, 0x21006000022006, 0x6000020006000,
    0x1e00600001f, 0x1c00600001d006, 0x600001b006000, 0x1900600001a, 0x17006000018006,
    0x6000016006000, 0x5000005000015, 0x532007099007001, 0x752f007534007, 0x542007527007528,
    0x748d007518007, 0x40900748a00748f, 0x740600740b007, 0x47f00742800742a, 0x71490073fb007,
    0x14b
  ]
]
def subTree10W_4 : List (List Nat) := [
  [0x3c006]
]
def subTree10W_5 : List (List Nat) := [
  [
    0x3a00600003b006, 0x6000039006000, 0x37006000038, 0x35006000036006, 0x6000034006000,
    0x32006000033, 0x30006000031006, 0x600002f006000, 0x2d00600002e, 0x2b00600002c006,
    0x600002a006000, 0x5002005000029, 0x13f007146007003, 0x715900713e007, 0xf40070f500712f,
    0x70f20070f7007, 0x1dd0070ba0070bb, 0x7576007030007, 0x459007450007572, 0x7452007458007,
    0x444
  ]
]
def subTree10W_6 : List (List Nat) := [
  [0x50006]
]
def subTree10W_7 : List (List Nat) := [
  [
    0x4e00600004f006, 0x600004d006000, 0x4b00600004c, 0x4900600004a006, 0x6000048006000,
    0x46006000047, 0x44006000045006, 0x6000043006000, 0x41006000042, 0x3f006000040006,
    0x600003e006000, 0x500400500003d, 0x4aa0074af007005, 0x7477007420007, 0x4330074340073f3,
    0x7430007432007, 0x4730074a30074a4, 0x718d0073ef007, 0x20d007211007189, 0x7060007064007,
    0xdc
  ]
]
def subTree10W_8 : List (List Nat) := [
  [0x64006]
]
def subTree10W_9 : List (List Nat) := [
  [
    0x62006000063006, 0x6000061006000, 0x5f006000060, 0x5d00600005e006, 0x600005c006000,
    0x5a00600005b, 0x58006000059006, 0x6000057006000, 0x55006000056, 0x53006000054006,
    0x6000052006000, 0x5006005000051, 0x345007096007007, 0x70d0007341007, 0x55a007538007093,
    0x7463007521007, 0x493007460007465, 0x74c500740f007, 0x4dd0074de007417, 0x74db0074e0007,
    0x424
  ]
]
def subTree10W_10 : List (List Nat) := [
  [0x78006]
]
def subTree10W_11 : List (List Nat) := [
  [
    0x76006000077006, 0x6000075006000, 0x73006000074, 0x71006000072006, 0x6000070006000,
    0x6e00600006f, 0x6c00600006d006, 0x600006b006000, 0x6900600006a, 0x67006000068006,
    0x6000066006000, 0x5008005000065, 0x47c007423007009, 0x714f0073f8007, 0xa4007138007171,
    0x70a10070a6007, 0x1e10070c10070c6, 0x70fb007034007, 0x8a0072a40070f3, 0x74e4007469007,
    0x4dc
  ]
]
def subTree10W_12 : List (List Nat) := [
  [0x8c006]
]
def subTree10W_13 : List (List Nat) := [
  [
    0x8a00600008b006, 0x6000089006000, 0x87006000088, 0x85006000086006, 0x6000084006000,
    0x82006000083, 0x80006000081006, 0x600007f006000, 0x7d00600007e, 0x7b00600007c006,
    0x600007a006000, 0x500a005000079, 0x4140074b900700b, 0x72b80070aa007, 0x57000757e00708e,
    0x751f007549007, 0x540007551007553, 0x7195007516007, 0x136007160007187, 0x716800716a007,
    0x157
  ]
]
def subTree10W_14 : List (List Nat) := [
  [0xa0006]
]
def subTree10W_15 : List (List Nat) := [
  [
    0x9e00600009f006, 0x600009d006000, 0x9b00600009c, 0x9900600009a006, 0x6000098006000,
    0x96006000097, 0x94006000095006, 0x6000093006000, 0x91006000092, 0x8f006000090006,
    0x600008e006000, 0x500c00500008d, 0x21900712d00700d, 0x706c00720b007, 0x1ec0071ee00705e,
    0x703f007041007, 0x33f00734c00734d, 0x71f800733e007, 0x1f40071f60071f7, 0x704a00704b007,
    0x49
  ]
]
def subTree10W_16 : List (List Nat) := [
  [0xb4006]
]
def subTree10W_17 : List (List Nat) := [
  [
    0xb20060000b3006, 0x60000b1006000, 0xaf0060000b0, 0xad0060000ae006, 0x60000ac006000,
    0xaa0060000ab, 0xa80060000a9006, 0x60000a7006000, 0xa50060000a6, 0xa30060000a4006,
    0x60000a2006000, 0x500e0050000a1, 0x25e00704700700f, 0x725c00725d007, 0x1c20071c300725b,
    0x7015007016007, 0x3b0071e70071e8, 0x757900703a007, 0x57b007581007582, 0x74b200756d007,
    0x4ad
  ]
]
def subTree10W_18 : List (List Nat) := [
  [0xc8006]
]
def subTree10W_19 : List (List Nat) := [
  [
    0xc60060000c7006, 0x60000c5006000, 0xc30060000c4, 0xc10060000c2006, 0x60000c0006000,
    0xbe0060000bf, 0xbc0060000bd006, 0x60000bb006000, 0xb90060000ba, 0xb70060000b8006,
    0x60000b6006000, 0x50100050000b5, 0x3f600747a007011, 0x7199007190007, 0x184007192007198,
    0x721d007214007, 0x20800721600721c, 0x7070007067007, 0x5b00706900706f, 0x70e00070e2007,
    0xde
  ]
]
def subTree10W_20 : List (List Nat) := [
  [0xdc006]
]
def subTree10W_21 : List (List Nat) := [
  [
    0xda0060000db006, 0x60000d9006000, 0xd70060000d8, 0xd50060000d6006, 0x60000d4006000,
    0xd20060000d3, 0xd00060000d1006, 0x60000cf006000, 0xcd0060000ce, 0xcb0060000cc006,
    0x60000ca006000, 0x50120050000c9, 0x2560070da007013, 0x71bf007254007, 0x347007348007012,
    0x7344007346007, 0x34a007350007351, 0x70d300733c007, 0xcf0070d10070d2, 0x724f007250007,
    0x1bc
  ]
]
def subTree10W_22 : List (List Nat) := [
  [0xf0006]
]
def subTree10W_23 : List (List Nat) := [
  [
    0xee0060000ef006, 0x60000ed006000, 0xeb0060000ec, 0xe90060000ea006, 0x60000e8006000,
    0xe60060000e7, 0xe40060000e5006, 0x60000e3006000, 0xe10060000e2, 0xdf0060000e0006,
    0x60000de006000, 0x50140050000dd, 0x58c00700f007015, 0x758900758e007, 0x55c00755d00753b,
    0x755900755b007, 0x53d00754c00754d, 0x7496007513007, 0x4c90074cb007412, 0x74c30074c7007,
    0x4a0
  ]
]
def subTree10W_24 : List (List Nat) := [
  [0x104006]
]
def subTree10W_25 : List (List Nat) := [
  [
    0x102006000103006, 0x6000101006000, 0xff006000100, 0xfd0060000fe006, 0x60000fc006000,
    0xfa0060000fb, 0xf80060000f9006, 0x60000f7006000, 0xf50060000f6, 0xf30060000f4006,
    0x60000f2006000, 0x50160050000f1, 0x47100749e007017, 0x71a30073ed007, 0x1520071a00071a5,
    0x7173007174007, 0x164007170007172, 0x7154007163007, 0x22900722700712a, 0x707a007224007,
    0x7c
  ]
]
def subTree10W_26 : List (List Nat) := [
  [0x118006]
]
def subTree10W_27 : List (List Nat) := [
  [
    0x116006000117006, 0x6000115006000, 0x113006000114, 0x111006000112006, 0x6000110006000,
    0x10e00600010f, 0x10c00600010d006, 0x600010b006000, 0x10900600010a, 0x107006000108006,
    0x6000106006000, 0x5018005000105, 0x27b007077007019, 0x727800727d007, 0x26a00726f00726d,
    0x71cf0071cd007, 0x220070200071ca, 0x70c900701d007, 0x370071e40070c4, 0x72fc0072fe007,
    0x302
  ]
]
def subTree10W_28 : List (List Nat) := [
  [0x12c006]
]
def subTree10W_29 : List (List Nat) := [
  [
    0x12a00600012b006, 0x6000129006000, 0x127006000128, 0x125006000126006, 0x6000124006000,
    0x122006000123, 0x120006000121006, 0x600011f006000, 0x11d00600011e, 0x11b00600011c006,
    0x600011a006000, 0x501a005000119, 0xb70072f800701b, 0x71db0070b5007, 0x35a00735b00702e,
    0x735800735d007, 0x34b007342007343, 0x70fe00733d007, 0xfa0070fc0070fd, 0x70f80070f9007,
    0xf6
  ]
]
def subTree10W_30 : List (List Nat) := [
  [0x140006]
]
def subTree10W_31 : List (List Nat) := [
  [
    0x13e00600013f006, 0x600013d006000, 0x13b00600013c, 0x13900600013a006, 0x6000138006000,
    0x136006000137, 0x134006000135006, 0x6000133006000, 0x131006000132, 0x12f006000130006,
    0x600012e006000, 0x501c00500012d, 0x2a70070f100701d, 0x72a50072a6007, 0x23d00723e0072a3,
    0x70060071b3007, 0x2df0072dc0072dd, 0x70b10072da007, 0x2b0071d80070b0, 0x746c007592007,
    0x4e7
  ]
]
def subTree10W_32 : List (List Nat) := [
  [0x154006]
]
def subTree10W_33 : List (List Nat) := [
  [
    0x152006000153006, 0x6000151006000, 0x14f006000150, 0x14d00600014e006, 0x600014c006000,
    0x14a00600014b, 0x148006000149006, 0x6000147006000, 0x145006000146, 0x143006000144006,
    0x6000142006000, 0x501e005000141, 0x4e50074e600701f, 0x74e20074e3007, 0x4da0074df0074e1,
    0x74bb0074bc007, 0x49a0074b80074ba, 0x746e007499007, 0x22d0071a90073ea, 0x7281007080007,
    0x273
  ]
]
def subTree10W_34 : List (List Nat) := [
  [0x168006]
]
def subTree10W_35 : List (List Nat) := [
  [
    0x166006000167006, 0x6000165006000, 0x163006000164, 0x161006000162006, 0x6000160006000,
    0x15e00600015f, 0x15c00600015d006, 0x600015b006000, 0x15900600015a, 0x157006000158006,
    0x6000156006000, 0x5020005000155, 0x1d30070ad007021, 0x72c7007026007, 0x2bd0072bb0072c2,
    0x72490072b3007, 0x1b7007091007244, 0x730a00700a007, 0x880072970072fa, 0x7359007361007,
    0x353
  ]
]
def subTree10W_36 : List (List Nat) := [
  [0x17c006]
]
def subTree10W_37 : List (List Nat) := [
  [
    0x17a00600017b006, 0x6000179006000, 0x177006000178, 0x175006000176006, 0x6000174006000,
    0x172006000173, 0x170006000171006, 0x600016f006000, 0x16d00600016e, 0x16b00600016c006,
    0x600016a006000, 0x5022005000169, 0x2e3007340007023, 0x728b0072db007, 0x2300071ac007085,
    0x7284007083007, 0x290071d6007276, 0x72c50072ca007, 0x24c0072b60072c0, 0x71ba007247007,
    0xd
  ]
]
def subTree10W_38 : List (List Nat) := [
  [0x305002004190006, 0x248330b002482, 0x44d30f00251c30d, 0x0]
]
def subTree10W_39 : List (List Nat) := [
  [
    0x30500200418f006, 0x248330b002482, 0x44d30f00251c30d, 0x30b00200318e006, 0x251c30d002483,
    0x218d00644d30f, 0x30f00251c30d002, 0x200118c00644d, 0x18b00644d30f, 0x18900600018a006,
    0x6000188006000, 0x186006000187, 0x184006000185006, 0x6000183006000, 0x181006000182,
    0x17f006000180006, 0x600017e006000, 0x502400500017d, 0x30e007310007025, 0x730800730c007,
    0x300007304007306, 0x729d0072f6007, 0x29500729900729b, 0x723800723a007, 0x3640070040071b1,
    0x7362007363007, 0x35f
  ]
]
def subTree10W_40 : List (List Nat) := [
  [
    0x2d0020221a4006, 0x252f033002518, 0x534036002532035, 0x4000248303e002, 0x21e009900244d,
    0x5280b60021e309a, 0xc70024550c5002, 0x23fe0c8002524, 0x4820df0023ff0dd, 0xf40024490e1002,
    0x23050f500229c, 0x1e213b0022fb133, 0x13f00230b13e002, 0x229614600230d, 0x2fd15d0022f914b,
    0x1eb0025271da002, 0x25461ed00251c, 0x48d2b900248a2b7, 0x2c600248f2ba002, 0x24092c8002406,
    0x41d30f00240b2c9, 0x0
  ]
]
def subTree10W_41 : List (List Nat) := [
  [
    0x2d0020221a3006, 0x252f033002518, 0x534036002532035, 0x4000248303e002, 0x21e009900244d,
    0x5280b60021e309a, 0xc70024550c5002, 0x23fe0c8002524, 0x4820df0023ff0dd, 0xf40024490e1002,
    0x23050f500229c, 0x1e213b0022fb133, 0x13f00230b13e002, 0x229614600230d, 0x2fd15d0022f914b,
    0x1eb0025271da002, 0x25461ed00251c, 0x48d2b900248a2b7, 0x2c600248f2ba002, 0x24092c8002406,
    0x41d30f00240b2c9, 0x2d0020221a2006, 0x252f033002518, 0x534036002532035, 0x4000248303e002,
    0x21e009900244d, 0x5280b60021e309a, 0xc70024550c5002, 0x23fe0c8002524, 0x4820df0023ff0dd,
    0xf40024490e1002, 0x23050f500229c, 0x1e213b0022fb133, 0x13f00230b13e002, 0x229614600230d,
    0x2fd15d0022f914b, 0x1eb0025271da002, 0x25461ed00251c, 0x48d2b900248a2b7, 0x2c600248f2ba002
  ],
  [
    0x24092c8002406, 0x41d30f00240b2c9, 0x2d00201c1a1006, 0x248303e002534, 0x1da09900244d040,
    0xb60021e309a002, 0x23ff0dd0023fe, 0x4490e10024820df, 0x13b0022fb133002, 0x229c14b0021e0,
    0x5241e20022fd15d, 0x1ed00251c1eb002, 0x2518296002546, 0x5322b90025272b7, 0x2c600252f2ba002,
    0x24552c800248d, 0x5282f900248f2c9, 0x30b002406305002, 0x248a30d00240b, 0x191a000641d30f,
    0x3e00253402d002, 0x244d040002483, 0x1da09a0022ba099, 0xdd0023fe0b6002, 0x24820df0023ff,
    0x2fb1330024490e1, 0x15d0022b713b002, 0x251c1eb0022fd, 0x5282960025461ed, 0x2b900240b29c002,
    0x25322c6002524, 0x5272c90024552c8, 0x30500252f2f9002, 0x248f30b00248a, 0x41d30f00251830d,
    0x2d00201919f006, 0x248303e002534, 0x2ba09900244d040, 0xb60021da09a002, 0x23ff0dd0023fe
  ],
  [
    0x4490e10024820df, 0x13b0022fb133002, 0x22fd15d0022b7, 0x5461ed00251c1eb, 0x29c002528296002,
    0x25242b900240b, 0x4552c80025322c6, 0x2f90025272c9002, 0x248a30500252f, 0x51830d00248f30b,
    0x19e00641d30f002, 0x253402d002019, 0x44d04000248303e, 0x9a0022ba099002, 0x23fe0b60021da,
    0x4820df0023ff0dd, 0x1330024490e1002, 0x22b713b0022fb, 0x51c1eb0022fd15d, 0x2960025461ed002,
    0x240b29c002528, 0x5322c60025242b9, 0x2c90024552c8002, 0x252f2f9002527, 0x48f30b00248a305,
    0x30f00251830d002, 0x201619d00641d, 0x48303e00253402d, 0x9900244d040002, 0x21da09a0022f9,
    0x3ff0dd0023fe0b6, 0xe10024820df002, 0x22fb133002449, 0x51c1eb0022fd15d, 0x2960025461ed002,
    0x240b29c00252f, 0x5242c80024552c6, 0x3050025282c9002, 0x248f30b00248a, 0x41d30f00252730d
  ],
  [
    0x2d00201619c006, 0x248303e002534, 0x2f909900244d040, 0xb60021da09a002, 0x23ff0dd0023fe,
    0x4490e10024820df, 0x15d0022fb133002, 0x251c1eb0022fd, 0x52f2960025461ed, 0x2c600240b29c002,
    0x25242c8002455, 0x48a3050025282c9, 0x30d00248f30b002, 0x641d30f002527, 0x53402d00201619b,
    0x4000248303e002, 0x22f909900244d, 0x3fe0b60021da09a, 0xdf0023ff0dd002, 0x24490e1002482,
    0x2fd15d0022fb133, 0x1ed00251c1eb002, 0x252f296002546, 0x4552c600240b29c, 0x2c90025242c8002,
    0x248a305002528, 0x52730d00248f30b, 0x19a00641d30f002, 0x253402d002013, 0x44d04000248303e,
    0x9a0022f9099002, 0x23fe0b60021da, 0x4820df0023ff0dd, 0x1330024490e1002, 0x22fd15d0022fb,
    0x5461ed00251c1eb, 0x29c00252f296002, 0x248f30500248a, 0x52830d00252730b, 0x19900641d30f002
  ],
  [
    0x229609900200c, 0x1da1330022f909a, 0x1ed00251c1eb002, 0x252f29c002546, 0x4832fd0024822fb,
    0x30b002534305002, 0x23ff30d0023fe, 0x919800644d30f, 0x9a00229c099002, 0x2482296002305,
    0x51c2fb0024832f9, 0x30b0025462fd002, 0x23ff30d0023fe, 0x919700644d30f, 0x9a00229c099002,
    0x2482296002305, 0x51c2fb0024832f9, 0x30b0025462fd002, 0x23ff30d0023fe, 0x919600644d30f,
    0x9a00229c099002, 0x2482296002305, 0x51c2fb0024832f9, 0x30b0025462fd002, 0x23ff30d0023fe,
    0x819500644d30f, 0x2f900229c09a002, 0x251c2fb002483, 0x3fe3050025462fd, 0x30d0023ff30b002,
    0x644d30f002482, 0x29c09a002008194, 0x2fb0024832f9002, 0x25462fd00251c, 0x3ff30b0023fe305,
    0x30f00248230d002, 0x200819300644d, 0x4832f900229c09a, 0x2fd00251c2fb002, 0x23fe305002546
  ],
  [
    0x48230d0023ff30b, 0x19200644d30f002, 0x24832f9002007, 0x5462fd00251c2fb, 0x30b0023fe305002,
    0x248230d0023ff, 0x419100644d30f, 0x30b002482305002, 0x251c30d002483, 0x502600544d30f,
    0x35c00735e007027, 0x7356007357007, 0x352007354007355, 0x734e00734f007, 0x2e600733b007349,
    0x72e40072e5007, 0x2e00072e10072e2, 0x72d90072de007, 0x28e
  ]
]
def subTree10W_42 : List (List Nat) := [
  [0x14006]
]
def subTree10W_43 : List (List Nat) := [
  [
    0x12006000013006, 0x6000011006000, 0xf006000010, 0xd00600000e006, 0x600000c006000,
    0xa00600000b, 0x8006000009006, 0x6000007006000, 0x5006000006, 0x3006000004006,
    0x6000002006000, 0x6000001, 0x744d00700d002, 0x43100741d007449, 0x7546007419007,
    0x52300752400751c, 0x7454007455007, 0x483007446007447, 0x73ff007482007, 0x4010074850073fe,
    0x41b007
  ]
]
def subTree10W_44 : List (List Nat) := [
  [0x28006]
]
def subTree10W_45 : List (List Nat) := [
  [
    0x26006000027006, 0x6000025006000, 0x23006000024, 0x21006000022006, 0x6000020006000,
    0x1e00600001f, 0x1c00600001d006, 0x600001b006000, 0x1900600001a, 0x17006000018006,
    0x6000016006000, 0x502a005000015, 0x53200741a00702b, 0x7534007531007, 0x52700752800752f,
    0x7518007542007, 0x48f00748c00748d, 0x740900748a007, 0x40600740b007408, 0x742900742a007,
    0x428
  ]
]
def subTree10W_46 : List (List Nat) := [
  [0x3c006]
]
def subTree10W_47 : List (List Nat) := [
  [
    0x3a00600003b006, 0x6000039006000, 0x37006000038, 0x35006000036006, 0x6000034006000,
    0x32006000033, 0x30006000031006, 0x600002f006000, 0x2d00600002e, 0x2b00600002c006,
    0x600002a006000, 0x502c005000029, 0x47f00742700702d, 0x73fb00747e007, 0x4380074390073fa,
    0x743600743b007, 0x47d007425007426, 0x75760073f9007, 0x52200752a007572, 0x744f007450007,
    0x44e
  ]
]
def subTree10W_48 : List (List Nat) := [
  [0x50006]
]
def subTree10W_49 : List (List Nat) := [
  [
    0x4e00600004f006, 0x600004d006000, 0x4b00600004c, 0x4900600004a006, 0x6000048006000,
    0x46006000047, 0x44006000045006, 0x6000043006000, 0x41006000042, 0x3f006000040006,
    0x600003e006000, 0x502e00500003d, 0x45900744c00702f, 0x7452007458007, 0x4aa0074af007444,
    0x741f007420007, 0x47700741c00741e, 0x74340073f3007, 0x430007432007433, 0x74a30074a4007,
    0x473
  ]
]
def subTree10W_50 : List (List Nat) := [
  [0x64006]
]
def subTree10W_51 : List (List Nat) := [
  [
    0x62006000063006, 0x6000061006000, 0x5f006000060, 0x5d00600005e006, 0x600005c006000,
    0x5a00600005b, 0x58006000059006, 0x6000057006000, 0x55006000056, 0x53006000054006,
    0x6000052006000, 0x5030005000051, 0x4f20073ef007031, 0x742c0074ee007, 0x530007538007418,
    0x752100755a007, 0x465007462007463, 0x744b007460007, 0x44500745300744a, 0x748b007493007,
    0x40f
  ]
]
def subTree10W_52 : List (List Nat) := [
  [0x78006]
]
def subTree10W_53 : List (List Nat) := [
  [
    0x76006000077006, 0x6000075006000, 0x73006000074, 0x71006000072006, 0x6000070006000,
    0x6e00600006f, 0x6c00600006d006, 0x600006b006000, 0x6900600006a, 0x67006000068006,
    0x6000066006000, 0x5032005000065, 0x4c5007407007033, 0x74170074c4007, 0x4dd0074de007416,
    0x74db0074e0007, 0x47c007423007424, 0x743f0073f8007, 0x4150074be007437, 0x7461007469007,
    0x45b
  ]
]
def subTree10W_54 : List (List Nat) := [
  [0x8c006]
]
def subTree10W_55 : List (List Nat) := [
  [
    0x8a00600008b006, 0x6000089006000, 0x87006000088, 0x85006000086006, 0x6000084006000,
    0x82006000083, 0x80006000081006, 0x600007f006000, 0x7d00600007e, 0x7b00600007c006,
    0x600007a006000, 0x5034005000079, 0x4e4007448007035, 0x74b90074dc007, 0x57d00757e007414,
    0x756f007570007, 0x547007548007549, 0x751f007545007, 0x51b00751d00751e, 0x7552007553007,
    0x551
  ]
]
def subTree10W_56 : List (List Nat) := [
  [0xa0006]
]
def subTree10W_57 : List (List Nat) := [
  [
    0x9e00600009f006, 0x600009d006000, 0x9b00600009c, 0x9900600009a006, 0x6000098006000,
    0x96006000097, 0x94006000095006, 0x6000093006000, 0x91006000092, 0x8f006000090006,
    0x600008e006000, 0x503600500008d, 0x540007550007037, 0x751600753f007, 0x543007544007515,
    0x751900751a007, 0x4ec0074f90074fa, 0x74880074eb007, 0x484007486007487, 0x7403007404007,
    0x402
  ]
]
def subTree10W_58 : List (List Nat) := [
  [0xb4006]
]
def subTree10W_59 : List (List Nat) := [
  [
    0xb20060000b3006, 0x60000b1006000, 0xaf0060000b0, 0xad0060000ae006, 0x60000ac006000,
    0xaa0060000ab, 0xa80060000a9006, 0x60000a7006000, 0xa50060000a6, 0xa30060000a4006,
    0x60000a2006000, 0x50380050000a1, 0x4a8007400007039, 0x74a60074a7007, 0x4740074750074a5,
    0x73f00073f1007, 0x3fd007480007481, 0x75790073fc007, 0x575007577007578, 0x7581007582007,
    0x57b
  ]
]
def subTree10W_60 : List (List Nat) := [
  [0xc8006]
]
def subTree10W_61 : List (List Nat) := [
  [
    0xc60060000c7006, 0x60000c5006000, 0xc30060000c4, 0xc10060000c2006, 0x60000c0006000,
    0xbe0060000bf, 0xbc0060000bd006, 0x60000bb006000, 0xb90060000ba, 0xb70060000b8006,
    0x60000b6006000, 0x503a0050000b5, 0x52d00756d00703b, 0x752b00752c007, 0x54e00754f007529,
    0x751400753e007, 0x4b00074b10074b2, 0x74ad0074ae007, 0x4a90074ab0074ac, 0x747900747a007,
    0x478
  ]
]
def subTree10W_62 : List (List Nat) := [
  [0xdc006]
]
def subTree10W_63 : List (List Nat) := [
  [
    0xda0060000db006, 0x60000d9006000, 0xd70060000d8, 0xd50060000d6006, 0x60000d4006000,
    0xd20060000d3, 0xd00060000d1006, 0x60000cf006000, 0xcd0060000ce, 0xcb0060000cc006,
    0x60000ca006000, 0x503c0050000c9, 0x3f600747600703d, 0x73f40073f5007, 0x4f40074f50073f2,
    0x74f10074f3007, 0x4f70074fd0074fe, 0x742f0074e9007, 0x42b00742d00742e, 0x74a10074a2007,
    0x472
  ]
]
def subTree10W_64 : List (List Nat) := [
  [0xf0006]
]
def subTree10W_65 : List (List Nat) := [
  [
    0xee0060000ef006, 0x60000ed006000, 0xeb0060000ec, 0xe90060000ea006, 0x60000e8006000,
    0xe60060000e7, 0xe40060000e5006, 0x60000e3006000, 0xe10060000e2, 0xdf0060000e0006,
    0x60000de006000, 0x503e0050000dd, 0x58c0073ee00703f, 0x758e00758b007, 0x573007574007589,
    0x756e00757c007, 0x53900753a00753b, 0x7536007537007, 0x52e007533007535, 0x755c00755d007,
    0x55b
  ]
]
def subTree10W_66 : List (List Nat) := [
  [0x104006]
]
def subTree10W_67 : List (List Nat) := [
  [
    0x102006000103006, 0x6000101006000, 0xff006000100, 0xfd0060000fe006, 0x60000fc006000,
    0xfa0060000fb, 0xf80060000f9006, 0x60000f7006000, 0xf50060000f6, 0xf30060000f4006,
    0x60000f2006000, 0x50400050000f1, 0x54d007559007041, 0x753d00754c007, 0x561007562007513,
    0x755f007564007, 0x541007525007526, 0x7496007517007, 0x492007494007495, 0x7490007491007,
    0x48e
  ]
]
def subTree10W_68 : List (List Nat) := [
  [0x118006]
]
def subTree10W_69 : List (List Nat) := [
  [
    0x116006000117006, 0x6000115006000, 0x113006000114, 0x111006000112006, 0x6000110006000,
    0x10e00600010f, 0x10c00600010d006, 0x600010b006000, 0x10900600010a, 0x107006000108006,
    0x6000106006000, 0x5042005000105, 0x412007489007043, 0x7410007411007, 0x40c00740d00740e,
    0x740500740a007, 0x4c90074ca0074cb, 0x74c70074c8007, 0x4c20074c30074c6, 0x749f0074a0007,
    0x49e
  ]
]
def subTree10W_70 : List (List Nat) := [
  [0x12c006]
]
def subTree10W_71 : List (List Nat) := [
  [
    0x12a00600012b006, 0x6000129006000, 0x127006000128, 0x125006000126006, 0x6000124006000,
    0x122006000123, 0x120006000121006, 0x600011f006000, 0x11d00600011e, 0x11b00600011c006,
    0x600011a006000, 0x5044005000119, 0x47100749d007045, 0x73ed007470007, 0x5070075080073ec,
    0x750500750a007, 0x4f80074ef0074f0, 0x74420074ea007, 0x43e007440007441, 0x743c00743d007,
    0x43a
  ]
]
def subTree10W_72 : List (List Nat) := [
  [0x140006]
]
def subTree10W_73 : List (List Nat) := [
  [
    0x13e00600013f006, 0x600013d006000, 0x13b00600013c, 0x13900600013a006, 0x6000138006000,
    0x136006000137, 0x134006000135006, 0x6000133006000, 0x131006000132, 0x12f006000130006,
    0x600012e006000, 0x504600500012d, 0x4c1007435007047, 0x74bf0074c0007, 0x49b00749c0074bd,
    0x73eb00746f007, 0x4d20074cf0074d0, 0x74220074cd007, 0x3f700747b007421, 0x758a007592007,
    0x584
  ]
]
def subTree10W_74 : List (List Nat) := [
  [0x154006]
]
def subTree10W_75 : List (List Nat) := [
  [
    0x152006000153006, 0x6000151006000, 0x14f006000150, 0x14d00600014e006, 0x600014c006000,
    0x14a00600014b, 0x148006000149006, 0x6000147006000, 0x145006000146, 0x143006000144006,
    0x6000142006000, 0x5048005000141, 0x568007571007049, 0x7555007560007, 0x46b00746c007520,
    0x746800746a007, 0x464007466007467, 0x745e00745f007, 0x45a00745c00745d, 0x7456007457007,
    0x451
  ]
]
def subTree10W_76 : List (List Nat) := [
  [0x168006]
]
def subTree10W_77 : List (List Nat) := [
  [
    0x166006000167006, 0x6000165006000, 0x163006000164, 0x161006000162006, 0x6000160006000,
    0x15e00600015f, 0x15c00600015d006, 0x600015b006000, 0x15900600015a, 0x157006000158006,
    0x6000156006000, 0x504a005000155, 0x4e700744300704b, 0x74e50074e6007, 0x4e10074e20074e3,
    0x74da0074df007, 0x4ba0074bb0074bc, 0x749a0074b8007, 0x3ea00746e007499, 0x750600750e007,
    0x500
  ]
]
def subTree10W_78 : List (List Nat) := [
  [0x17c006]
]
def subTree10W_79 : List (List Nat) := [
  [
    0x17a00600017b006, 0x6000179006000, 0x177006000178, 0x175006000176006, 0x6000174006000,
    0x172006000173, 0x170006000171006, 0x600016f006000, 0x16d00600016e, 0x16b00600016c006,
    0x600016a006000, 0x504c005000169, 0x4d60074ed00704d, 0x74b40074ce007, 0x593007594007413,
    0x7590007591007, 0x58800758d00758f, 0x7586007587007, 0x580007583007585, 0x757a00757f007,
    0x56c
  ]
]

theorem mt10_ok : checkTreeAt mt10Root 0 masks10Lit = true := by decide +kernel
theorem gen10_ok : checkDihedralGenerators60 1430 mt10Root rotT10Root reflT10Root masks10Lit ekrEarBits10 rotBitMap10 rotInvBitMap10 reflBitMap10 reflInvBitMap10 genPerms10W = true := by decide +kernel
theorem sub10_ok_0 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 0 subTree10W_0 = true := by decide +kernel
theorem sub10_ok_1 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 1 subTree10W_1 = true := by decide +kernel
theorem sub10_ok_2 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 2 subTree10W_2 = true := by decide +kernel
theorem sub10_ok_3 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 3 subTree10W_3 = true := by decide +kernel
theorem sub10_ok_4 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 4 subTree10W_4 = true := by decide +kernel
theorem sub10_ok_5 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 5 subTree10W_5 = true := by decide +kernel
theorem sub10_ok_6 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 6 subTree10W_6 = true := by decide +kernel
theorem sub10_ok_7 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 7 subTree10W_7 = true := by decide +kernel
theorem sub10_ok_8 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 8 subTree10W_8 = true := by decide +kernel
theorem sub10_ok_9 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 9 subTree10W_9 = true := by decide +kernel
theorem sub10_ok_10 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 10 subTree10W_10 = true := by decide +kernel
theorem sub10_ok_11 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 11 subTree10W_11 = true := by decide +kernel
theorem sub10_ok_12 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 12 subTree10W_12 = true := by decide +kernel
theorem sub10_ok_13 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 13 subTree10W_13 = true := by decide +kernel
theorem sub10_ok_14 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 14 subTree10W_14 = true := by decide +kernel
theorem sub10_ok_15 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 15 subTree10W_15 = true := by decide +kernel
theorem sub10_ok_16 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 16 subTree10W_16 = true := by decide +kernel
theorem sub10_ok_17 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 17 subTree10W_17 = true := by decide +kernel
theorem sub10_ok_18 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 18 subTree10W_18 = true := by decide +kernel
theorem sub10_ok_19 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 19 subTree10W_19 = true := by decide +kernel
theorem sub10_ok_20 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 20 subTree10W_20 = true := by decide +kernel
theorem sub10_ok_21 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 21 subTree10W_21 = true := by decide +kernel
theorem sub10_ok_22 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 22 subTree10W_22 = true := by decide +kernel
theorem sub10_ok_23 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 23 subTree10W_23 = true := by decide +kernel
theorem sub10_ok_24 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 24 subTree10W_24 = true := by decide +kernel
theorem sub10_ok_25 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 25 subTree10W_25 = true := by decide +kernel
theorem sub10_ok_26 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 26 subTree10W_26 = true := by decide +kernel
theorem sub10_ok_27 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 27 subTree10W_27 = true := by decide +kernel
theorem sub10_ok_28 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 28 subTree10W_28 = true := by decide +kernel
theorem sub10_ok_29 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 29 subTree10W_29 = true := by decide +kernel
theorem sub10_ok_30 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 30 subTree10W_30 = true := by decide +kernel
theorem sub10_ok_31 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 31 subTree10W_31 = true := by decide +kernel
theorem sub10_ok_32 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 32 subTree10W_32 = true := by decide +kernel
theorem sub10_ok_33 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 33 subTree10W_33 = true := by decide +kernel
theorem sub10_ok_34 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 34 subTree10W_34 = true := by decide +kernel
theorem sub10_ok_35 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 35 subTree10W_35 = true := by decide +kernel
theorem sub10_ok_36 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 36 subTree10W_36 = true := by decide +kernel
theorem sub10_ok_37 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 37 subTree10W_37 = true := by decide +kernel
theorem sub10_ok_38 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 38 subTree10W_38 = true := by decide +kernel
theorem sub10_ok_39 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 39 subTree10W_39 = true := by decide +kernel
theorem sub10_ok_40 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 40 subTree10W_40 = true := by decide +kernel
theorem sub10_ok_41 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 41 subTree10W_41 = true := by decide +kernel
theorem sub10_ok_42 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 42 subTree10W_42 = true := by decide +kernel
theorem sub10_ok_43 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 43 subTree10W_43 = true := by decide +kernel
theorem sub10_ok_44 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 44 subTree10W_44 = true := by decide +kernel
theorem sub10_ok_45 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 45 subTree10W_45 = true := by decide +kernel
theorem sub10_ok_46 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 46 subTree10W_46 = true := by decide +kernel
theorem sub10_ok_47 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 47 subTree10W_47 = true := by decide +kernel
theorem sub10_ok_48 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 48 subTree10W_48 = true := by decide +kernel
theorem sub10_ok_49 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 49 subTree10W_49 = true := by decide +kernel
theorem sub10_ok_50 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 50 subTree10W_50 = true := by decide +kernel
theorem sub10_ok_51 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 51 subTree10W_51 = true := by decide +kernel
theorem sub10_ok_52 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 52 subTree10W_52 = true := by decide +kernel
theorem sub10_ok_53 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 53 subTree10W_53 = true := by decide +kernel
theorem sub10_ok_54 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 54 subTree10W_54 = true := by decide +kernel
theorem sub10_ok_55 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 55 subTree10W_55 = true := by decide +kernel
theorem sub10_ok_56 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 56 subTree10W_56 = true := by decide +kernel
theorem sub10_ok_57 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 57 subTree10W_57 = true := by decide +kernel
theorem sub10_ok_58 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 58 subTree10W_58 = true := by decide +kernel
theorem sub10_ok_59 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 59 subTree10W_59 = true := by decide +kernel
theorem sub10_ok_60 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 60 subTree10W_60 = true := by decide +kernel
theorem sub10_ok_61 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 61 subTree10W_61 = true := by decide +kernel
theorem sub10_ok_62 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 62 subTree10W_62 = true := by decide +kernel
theorem sub10_ok_63 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 63 subTree10W_63 = true := by decide +kernel
theorem sub10_ok_64 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 64 subTree10W_64 = true := by decide +kernel
theorem sub10_ok_65 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 65 subTree10W_65 = true := by decide +kernel
theorem sub10_ok_66 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 66 subTree10W_66 = true := by decide +kernel
theorem sub10_ok_67 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 67 subTree10W_67 = true := by decide +kernel
theorem sub10_ok_68 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 68 subTree10W_68 = true := by decide +kernel
theorem sub10_ok_69 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 69 subTree10W_69 = true := by decide +kernel
theorem sub10_ok_70 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 70 subTree10W_70 = true := by decide +kernel
theorem sub10_ok_71 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 71 subTree10W_71 = true := by decide +kernel
theorem sub10_ok_72 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 72 subTree10W_72 = true := by decide +kernel
theorem sub10_ok_73 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 73 subTree10W_73 = true := by decide +kernel
theorem sub10_ok_74 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 74 subTree10W_74 = true := by decide +kernel
theorem sub10_ok_75 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 75 subTree10W_75 = true := by decide +kernel
theorem sub10_ok_76 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 76 subTree10W_76 = true := by decide +kernel
theorem sub10_ok_77 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 77 subTree10W_77 = true := by decide +kernel
theorem sub10_ok_78 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 78 subTree10W_78 = true := by decide +kernel
theorem sub10_ok_79 : checkSubgoal60 1430 mt10Root masks10Lit ekrEarBits10 429 subSpecT10Root 79 subTree10W_79 = true := by decide +kernel

end KalaiMeagher

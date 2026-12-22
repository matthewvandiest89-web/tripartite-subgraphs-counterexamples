import Mathlib

/-! # The Higman-Sims graph: adjacency rows and the finite check

Vertex 0 is joined to 1, …, 22 (the points); vertices 23, …, 99 are the 77 blocks of the Steiner system S(3,6,22). A point is
joined to the blocks containing it, and two blocks are joined if they are disjoint. Bit `j` of row `i` tells whether `i` and `j`
are adjacent. Every property that is used is checked here by the kernel. -/

namespace D3

def rows : List ℕ :=
  [0x7ffffe,
   0x12121141184ae042490000001,
   0x4142203241434d00988000001,
   0x918802509a49824085000001,
   0x628208a224c8c0a046000001,
   0x441444141210781a209000001,
   0x95000a19044520b0541000001,
   0x1a412424282b284068000001,
   0x248282841111866140a000001,
   0x4a800906848521482a2000001,
   0xc411403250852c1304000001,
   0x88224408c8182b24112000001,
   0x10c84050d42814290c0800001,
   0x50218220a8161452120800001,
   0x82448081b0a30a10a50000001,
   0x2301404c0e204710c24000001,
   0x380421286031c089031000001,
   0x80912190033e0184600800001,
   0x20700ce000c001f801c800001,
   0xe00817007fc00000803800001,
   0xf0fff80000007800000001,
   0xf80000000007fff800001,
   0xfffff80000000000000000001,
   0xf06000f0001ea000002e3000,
   0x2e300c2800a0740000290068,
   0x1155007100225090000280b10,
   0xd0860310d0132000000248418,
   0x9a090109ac2c00000002401a4,
   0x4589021607041400000254802,
   0x845a04911148082000021a280,
   0x68130524091041400002050d0,
   0xa42506882210029000020120e,
   0x229c01c412a08008000202c44,
   0x312a026848408420000224620,
   0x486c0422e0801808000228142,
   0x1cb00000001cb0e800038c004,
   0xc33000000ac62910000311500,
   0xa9c0000045a103a0000302032,
   0x7640000034414458000320888,
   0x8103920109020204d00051230,
   0x88a31024108800508204e060,
   0x4205310222024002a20041948,
   0x810c601842200804841042702,
   0x420ac00498000c028820704c0,
   0x140c920130009003041068a04,
   0x501829300044000a08180cd80,
   0x88141d010080208421100b114,
   0x30811b40040000c142080483c,
   0xa202298800410100c120034a8,
   0x2049a0a021200401804800ae2,
   0x80a88a8080840024042818426,
   0xc0414c1084000110b0081019a,
   0x3954400a081006004814344,
   0x2c084c0c04000029007026086,
   0x2046544050004201818022258,
   0x61048a2400810010829021c12,
   0x348184304c000008c4032920,
   0x44221e020040204210a03d008,
   0x885c004803012052200c0056,
   0x14036018001844035000c4288,
   0x122448488000201a0700a050c,
   0x18428821800100611900a80b0,
   0x36a0a000128806018089640,
   0x4c428920001008924808a80a,
   0x921282a00040184124085122,
   0x192485400002124488096410,
   0x611888500040052604091884,
   0x251030000340c08040d107a00,
   0x60a060004210050802a90444a,
   0xb010c00018300030411900694,
   0x90603000604a0080150908328,
   0x40d0900011821040288918850,
   0x2a20900028808240036121064,
   0x868050001608220064215200c,
   0xcc00a00021150800303149082,
   0x590050004c0070001a1164110,
   0x560c00000001e3014c1b0202,
   0xa506000002849082941821c0,
   0x1380a000002784004e01c0c20,
   0x7b3ade00000740240,
   0xbc80350d38000680482,
   0x6459c803270000630014,
   0x3a321c780c0000609820,
   0x55a46486188000606108,
   0x50c1a8280db52a400,
   0x26a41098265d00906,
   0xd4c0560586d140a0,
   0x1363d0738581018,
   0x20ae401060196246002a,
   0x11515214001e81442890,
   0x30c0a14a006423445404,
   0x42928404812915421380,
   0x580b018004b212c080cc,
   0x630411010a5109c0c212,
   0x160c8a201048b0c00570,
   0x2d012420412c48c10e08,
   0x48603800b04a0e413042,
   0x13800e38063c04d8100,
   0xc9002882a5454482224,
   0x660000d44b0ac4a4840]

def adjH (i j : ℕ) : Bool := (rows.getD i 0).testBit j

/-- The number of ones among the bits `0, …, n-1`. -/
def pop : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => pop n x + if x.testBit n then 1 else 0

theorem adjH_symm : ∀ i < 100, ∀ j < 100, adjH i j = adjH j i := by decide +kernel

/-- The number of common neighbours, for the ten vertices `10 t, …, 10 t + 9` and all others. -/
def commonOK (t : ℕ) : Prop := ∀ i < 10, ∀ j < 100, pop 100 (rows.getD (10 * t + i) 0 &&& rows.getD j 0)
    = if 10 * t + i = j then 22 else if adjH (10 * t + i) j then 0 else 6

instance (t : ℕ) : Decidable (commonOK t) := by unfold commonOK; infer_instance

/-! The check is split into ten parts, which keeps the memory use low. -/

private theorem c0 : commonOK 0 := by decide +kernel
private theorem c1 : commonOK 1 := by decide +kernel
private theorem c2 : commonOK 2 := by decide +kernel
private theorem c3 : commonOK 3 := by decide +kernel
private theorem c4 : commonOK 4 := by decide +kernel
private theorem c5 : commonOK 5 := by decide +kernel
private theorem c6 : commonOK 6 := by decide +kernel
private theorem c7 : commonOK 7 := by decide +kernel
private theorem c8 : commonOK 8 := by decide +kernel
private theorem c9 : commonOK 9 := by decide +kernel

theorem adjH_common (i : ℕ) (hi : i < 100) (j : ℕ) (hj : j < 100) :
    pop 100 (rows.getD i 0 &&& rows.getD j 0) = if i = j then 22 else if adjH i j then 0 else 6 := by
  have h : commonOK (i / 10) := by
    have : i / 10 < 10 := by omega
    generalize i / 10 = t at this
    interval_cases t
    exacts [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9]
  have := h (i % 10) (by omega) j hj
  rwa [Nat.div_add_mod] at this

theorem adjH_irrefl : ∀ i < 100, adjH i i = false := by decide +kernel

end D3

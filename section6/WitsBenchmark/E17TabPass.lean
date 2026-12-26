/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17Tab
public import WitsBenchmark.E17TabReads_T

@[expose] public section

/-! E.17, replacement table: `table'` passes every Boolean test of the later proof. -/

noncomputable section
namespace Wits.Gaussian.V14.Outer.Ranking.Light
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000

theorem test0000 : rows0000.all rowTest = true := by decide +kernel
theorem test0046 : rows0046.all rowTest = true := by decide +kernel
theorem test0092 : rows0092.all rowTest = true := by decide +kernel
theorem test0138 : rows0138.all rowTest = true := by decide +kernel
theorem test0184 : rows0184.all rowTest = true := by decide +kernel
theorem test0230 : rows0230.all rowTest = true := by decide +kernel
theorem test0276 : rows0276.all rowTest = true := by decide +kernel
theorem test0322 : rows0322.all rowTest = true := by decide +kernel
theorem test0368 : rows0368.all rowTest = true := by decide +kernel
theorem test0414 : rows0414.all rowTest = true := by decide +kernel
theorem passes0000 : Passes block0000 :=
  Passes.append (Passes.of_all test0000) (Passes.append (Passes.of_all test0046) (Passes.append (Passes.of_all test0092) (Passes.append (Passes.of_all test0138) (Passes.append (Passes.of_all test0184) (Passes.append (Passes.of_all test0230) (Passes.append (Passes.of_all test0276) (Passes.append (Passes.of_all test0322) (Passes.append (Passes.of_all test0368) (Passes.of_all test0414)))))))))

theorem test0460 : rows0460.all rowTest = true := by decide +kernel
theorem test0506 : rows0506.all rowTest = true := by decide +kernel
theorem test0552 : rows0552.all rowTest = true := by decide +kernel
theorem test0598 : rows0598.all rowTest = true := by decide +kernel
theorem test0644 : rows0644.all rowTest = true := by decide +kernel
theorem test0690 : rows0690.all rowTest = true := by decide +kernel
theorem test0736 : rows0736.all rowTest = true := by decide +kernel
theorem test0782 : rows0782.all rowTest = true := by decide +kernel
theorem test0828 : rows0828.all rowTest = true := by decide +kernel
theorem test0874 : rows0874.all rowTest = true := by decide +kernel
theorem passes0460 : Passes block0460 :=
  Passes.append (Passes.of_all test0460) (Passes.append (Passes.of_all test0506) (Passes.append (Passes.of_all test0552) (Passes.append (Passes.of_all test0598) (Passes.append (Passes.of_all test0644) (Passes.append (Passes.of_all test0690) (Passes.append (Passes.of_all test0736) (Passes.append (Passes.of_all test0782) (Passes.append (Passes.of_all test0828) (Passes.of_all test0874)))))))))

theorem test0920 : rows0920.all rowTest = true := by decide +kernel
theorem test0966 : rows0966.all rowTest = true := by decide +kernel
theorem test1012 : rows1012.all rowTest = true := by decide +kernel
theorem test1058 : rows1058.all rowTest = true := by decide +kernel
theorem test1104 : rows1104.all rowTest = true := by decide +kernel
theorem test1150 : rows1150.all rowTest = true := by decide +kernel
theorem test1196 : rows1196.all rowTest = true := by decide +kernel
theorem test1242 : rows1242.all rowTest = true := by decide +kernel
theorem test1288 : rows1288.all rowTest = true := by decide +kernel
theorem test1334 : rows1334.all rowTest = true := by decide +kernel
theorem passes0920 : Passes block0920 :=
  Passes.append (Passes.of_all test0920) (Passes.append (Passes.of_all test0966) (Passes.append (Passes.of_all test1012) (Passes.append (Passes.of_all test1058) (Passes.append (Passes.of_all test1104) (Passes.append (Passes.of_all test1150) (Passes.append (Passes.of_all test1196) (Passes.append (Passes.of_all test1242) (Passes.append (Passes.of_all test1288) (Passes.of_all test1334)))))))))

theorem test1380 : rows1380.all rowTest = true := by decide +kernel
theorem test1426 : rows1426.all rowTest = true := by decide +kernel
theorem test1472 : rows1472.all rowTest = true := by decide +kernel
theorem test1518 : rows1518.all rowTest = true := by decide +kernel
theorem test1564 : rows1564.all rowTest = true := by decide +kernel
theorem test1610 : rows1610.all rowTest = true := by decide +kernel
theorem test1656 : rows1656.all rowTest = true := by decide +kernel
theorem test1702 : rows1702.all rowTest = true := by decide +kernel
theorem test1748 : rows1748.all rowTest = true := by decide +kernel
theorem test1794 : rows1794.all rowTest = true := by decide +kernel
theorem passes1380 : Passes block1380 :=
  Passes.append (Passes.of_all test1380) (Passes.append (Passes.of_all test1426) (Passes.append (Passes.of_all test1472) (Passes.append (Passes.of_all test1518) (Passes.append (Passes.of_all test1564) (Passes.append (Passes.of_all test1610) (Passes.append (Passes.of_all test1656) (Passes.append (Passes.of_all test1702) (Passes.append (Passes.of_all test1748) (Passes.of_all test1794)))))))))

theorem test1840 : rows1840.all rowTest = true := by decide +kernel
theorem test1886 : rows1886.all rowTest = true := by decide +kernel
theorem test1932 : rows1932.all rowTest = true := by decide +kernel
theorem test1978 : rows1978.all rowTest = true := by decide +kernel
theorem test2024 : rows2024.all rowTest = true := by decide +kernel
theorem test2070 : rows2070.all rowTest = true := by decide +kernel
theorem test2116 : rows2116.all rowTest = true := by decide +kernel
theorem test2162 : rows2162.all rowTest = true := by decide +kernel
theorem test2208 : rows2208.all rowTest = true := by decide +kernel
theorem test2254 : rows2254.all rowTest = true := by decide +kernel
theorem passes1840 : Passes block1840 :=
  Passes.append (Passes.of_all test1840) (Passes.append (Passes.of_all test1886) (Passes.append (Passes.of_all test1932) (Passes.append (Passes.of_all test1978) (Passes.append (Passes.of_all test2024) (Passes.append (Passes.of_all test2070) (Passes.append (Passes.of_all test2116) (Passes.append (Passes.of_all test2162) (Passes.append (Passes.of_all test2208) (Passes.of_all test2254)))))))))

theorem test2300 : rows2300.all rowTest = true := by decide +kernel
theorem test2346 : rows2346.all rowTest = true := by decide +kernel
theorem test2392 : rows2392.all rowTest = true := by decide +kernel
theorem test2438 : rows2438.all rowTest = true := by decide +kernel
theorem test2484 : rows2484.all rowTest = true := by decide +kernel
theorem test2530 : rows2530.all rowTest = true := by decide +kernel
theorem test2576 : rows2576.all rowTest = true := by decide +kernel
theorem test2622 : rows2622.all rowTest = true := by decide +kernel
theorem test2668 : rows2668.all rowTest = true := by decide +kernel
theorem test2714 : rows2714.all rowTest = true := by decide +kernel
theorem passes2300 : Passes block2300 :=
  Passes.append (Passes.of_all test2300) (Passes.append (Passes.of_all test2346) (Passes.append (Passes.of_all test2392) (Passes.append (Passes.of_all test2438) (Passes.append (Passes.of_all test2484) (Passes.append (Passes.of_all test2530) (Passes.append (Passes.of_all test2576) (Passes.append (Passes.of_all test2622) (Passes.append (Passes.of_all test2668) (Passes.of_all test2714)))))))))

/-- The replacement table passes all tests of the later proof. -/
theorem passes' : Passes table' :=
  passes0000.append (passes0460.append (passes0920.append (passes1380.append (passes1840.append passes2300))))

theorem reads' {x : State} (h : Retained' x) : Reads x := passes'.reads h

end Wits.Gaussian.V14.Outer.Ranking.Light
end

namespace Wits.Gaussian.V14.InnerPaper.Near
open Outer.Ranking.Light

/-- The replacement for `actualRetained`. -/
def actualRetained' := actually Retained'

theorem reads_of_actualRetained' (h : actualRetained') : actualReads := reads_of_passes passes' h

end Wits.Gaussian.V14.InnerPaper.Near

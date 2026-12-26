/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPackedSource_T
public import WitsBenchmark.V14GeoInv_M
public import WitsBenchmark.V14GeoJensen
public import WitsBenchmark.V14GeoArrow_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
variable {p : Parameters} {i j k n X Y I : ℕ}

def pressWidth (i j : ℕ) := qLower40 (4*i-100)-qUpper40 (4*i+j)

def pressPacked (i : ℕ) : ℕ :=
  (0x2086a13000c4a4dc871f41dab7b324d2311d70c4f468aa491931d3de7ac42125c0b19090debc2c9c968fdcdd8ecf62893aa67e0c3eb10a82b39a63c306702b8b170bd2b566ecb4522334767a3cd2ea725817c2023c8c10bb0e71decd6d31e7d92b6548f2dcce5796629e668a7354d07b9e202cd24dc34ca9d1f7c81a38d65643a7fd2938eaa17ca0695c3583c833690b4458b74f99b09295d8e6ec4052e4a1af9635c1091df14dd035ebb4444647dff27f1591925d25141f2d47485680528c145fe929ad5ed0254e3b74c87c6eb036fb9353aae5967f2ddcd250d68a8ee532b8f94c21910051ae9895540e04b2537a6055dfeded7059064259c49fb06a586719703d266d29cd45d5e5f630d19da347182d257708125be6630e88295c2eeeb195b371b7573e52167cf318a243c5cb9a8d48b609fc95486c9e483efe064f81bc28d924b2e9ec271787e3d0920d155cfa2b8dd4f0ab31765a5148087f5909e333be457175e227b400e68e2456169f6ccc1eb37978098025d5ef4a5cda260a5df24762a567a85079ffaa7dfe2461dd6e6e75fcdf4d89e1418495b3faca3126b58ff56e08c8eae71e5af48f836443c093803ad351936ad0cbb2522dae57053ab43e4e77d9811ec966362d94269706ae67d518e19c9f490f1c7513367b6b9e3d586980da10e666d7f56aeea8ce4d94b4a23417a55ac89a798a4cce9dca3e37afd99f4a97ffea1a07a0646ae0a2ac7b4672a2ad79aa3ff204af9ebd9356b9a7e1232b143877e3ac1c3e6cc54f22a81c165eb4d97444cd42149ada3ec3bb6290e37 >>> (62*(i-40))) % 4611686018427387904

def pressTerm (i n : ℕ) :=
  upperInv (4*(n+1)) * width40 (4*i-4*(n+1)) (4*i-4*n)

def minMass (i j : ℕ) := pressWidth i j*1000000000/qUpper40 (4*i+j)
def phaseShift (i j : ℕ) := 10*pressPacked i/pressWidth i j + 1

def pressOne (i j : ℕ) : Bool := decide (
    0 < pressWidth i j ∧
    (i < 113 → phaseShift i j ≤ phaseShift (i+1) j) ∧
    (j < 167 → phaseShift i (j+1) ≤ phaseShift i j))

def pressLine (i : ℕ) : Bool :=
  inspectAll (fun j => pressOne i (60+j)) 108

end Wits.Gaussian.V14.Geo

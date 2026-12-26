/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterDiscreteRow

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow
namespace Rows.Thirteen

abbrev Cell := Fin 13
abbrev Cut := Fin 14

def bottom : Cut → ℤ := ![-49400, -40990, -32470, -24470, -17170, -10250, -3580, 3170, 9670, 16580, 23870, 31470, 39760, 49400]
def top : Cut → ℤ := ![-49400, -39760, -31470, -23870, -16580, -9670, -3010, 3420, 10250, 17170, 24470, 32470, 40990, 49400]

def lower : Cell → ℕ := ![1531670840, 523790761036377, 6189861562931523546, 3715688968883737030484, 247224187942663825183608, 2637463122749198420621273, 5807513304673581200900944, 2762693123824303440354195, 247224187942663825183608, 3715688968883737030484, 6189861562931523546, 523790761036377, 1531670840]
def upper : Cell → ℕ := ![11500676799, 1938799135075974, 11317052058610491531, 5716179160132677687633, 329110163502755536795950, 3175958850953601696157986, 6467310786486500359040442, 3043776099721499412736054, 329110163502755536795950, 5716179160132677687633, 11317052058610491531, 1938799135075974, 11500676799]

def adjacent : Fin 12 → ℕ := ![740, 740, 638, 592, 559, 542, 542, 559, 592, 638, 740, 740]
def nominal : Cell → Cell → ℕ := ![
  ![0, 740, 1480, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800],
  ![740, 0, 740, 1378, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800],
  ![1480, 740, 0, 638, 1230, 1789, 1800, 1800, 1800, 1800, 1800, 1800, 1800],
  ![1800, 1378, 638, 0, 592, 1151, 1693, 1800, 1800, 1800, 1800, 1800, 1800],
  ![1800, 1800, 1230, 592, 0, 559, 1101, 1643, 1800, 1800, 1800, 1800, 1800],
  ![1800, 1800, 1789, 1151, 559, 0, 542, 1084, 1643, 1800, 1800, 1800, 1800],
  ![1800, 1800, 1800, 1693, 1101, 542, 0, 542, 1101, 1693, 1800, 1800, 1800],
  ![1800, 1800, 1800, 1800, 1643, 1084, 542, 0, 559, 1151, 1789, 1800, 1800],
  ![1800, 1800, 1800, 1800, 1800, 1643, 1101, 559, 0, 592, 1230, 1800, 1800],
  ![1800, 1800, 1800, 1800, 1800, 1800, 1693, 1151, 592, 0, 638, 1378, 1800],
  ![1800, 1800, 1800, 1800, 1800, 1800, 1800, 1789, 1230, 638, 0, 740, 1480],
  ![1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1378, 740, 0, 740],
  ![1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1800, 1480, 740, 0]]

def last (i j : Cell) : Bool := (i == 0 && j == 1) || (i == 12 && j == 11)

def design (b : Cell → Bool) : Input Cell where
  d i j := if last i j && b i then 780 else nominal i j
  w i := if i == 0 || i == 12 then 52 else 42
  u i j := if last i j && !(b i) then 280100 else upper j
  v i j := if last i j && !(b i) then 1 else lower i

theorem width (b : Cell → Bool) (i : Cell) :
    (design b).W i = 0.42 ∨ (design b).W i = 0.52 := by
  unfold Input.W design pick
  dsimp
  split <;> norm_num

theorem distance : ∀ i j, j ≠ i → 539 ≤ nominal i j := by decide +kernel

theorem floor (b : Cell → Bool) {i j : Cell} (h : j ≠ i) :
    5.39 ≤ (design b).D i j := by
  unfold Input.D design pick
  dsimp
  have he : (539:ℝ) ≤ nominal i j := by exact_mod_cast distance i j h
  split <;> push_cast <;> linarith

end Rows.Thirteen

end Wits.Gaussian.V14.Outer

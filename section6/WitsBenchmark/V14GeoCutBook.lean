/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.BWGeoBand42
public import WitsBenchmark.V14GeoPackedSource_T

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def cutBands : ℕ → ℕ
  | 0 => band0
  | 1 => band1
  | 2 => band2
  | 3 => band3
  | 4 => band4
  | 5 => band5
  | 6 => band6
  | 7 => band7
  | 8 => band8
  | 9 => band9
  | 10 => band10
  | 11 => band11
  | 12 => band12
  | 13 => band13
  | 14 => band14
  | 15 => band15
  | 16 => band16
  | 17 => band17
  | 18 => band18
  | 19 => band19
  | 20 => band20
  | 21 => band21
  | 22 => band22
  | 23 => band23
  | 24 => band24
  | 25 => band25
  | 26 => band26
  | 27 => band27
  | 28 => band28
  | 29 => band29
  | 30 => band30
  | 31 => band31
  | 32 => band32
  | 33 => band33
  | 34 => band34
  | 35 => band35
  | 36 => band36
  | 37 => band37
  | 38 => band38
  | 39 => band39
  | 40 => band40
  | 41 => band41
  | 42 => band42
  | _ => 0

theorem completeBands (k : ℕ) (hk : k ≤ 42) :
    cutBands k = stripe (bandPrice (upperInv (4*k))) 1250 := by
  have h : k=0 ∨ k=1 ∨ k=2 ∨ k=3 ∨ k=4 ∨ k=5 ∨ k=6 ∨ k=7 ∨ k=8 ∨ k=9 ∨ k=10 ∨ k=11 ∨ k=12 ∨ k=13 ∨ k=14 ∨ k=15 ∨ k=16 ∨ k=17 ∨ k=18 ∨ k=19 ∨ k=20 ∨ k=21 ∨ k=22 ∨ k=23 ∨ k=24 ∨ k=25 ∨ k=26 ∨ k=27 ∨ k=28 ∨ k=29 ∨ k=30 ∨ k=31 ∨ k=32 ∨ k=33 ∨ k=34 ∨ k=35 ∨ k=36 ∨ k=37 ∨ k=38 ∨ k=39 ∨ k=40 ∨ k=41 ∨ k=42 := by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact band0_ok.symm
  · exact band1_ok.symm
  · exact band2_ok.symm
  · exact band3_ok.symm
  · exact band4_ok.symm
  · exact band5_ok.symm
  · exact band6_ok.symm
  · exact band7_ok.symm
  · exact band8_ok.symm
  · exact band9_ok.symm
  · exact band10_ok.symm
  · exact band11_ok.symm
  · exact band12_ok.symm
  · exact band13_ok.symm
  · exact band14_ok.symm
  · exact band15_ok.symm
  · exact band16_ok.symm
  · exact band17_ok.symm
  · exact band18_ok.symm
  · exact band19_ok.symm
  · exact band20_ok.symm
  · exact band21_ok.symm
  · exact band22_ok.symm
  · exact band23_ok.symm
  · exact band24_ok.symm
  · exact band25_ok.symm
  · exact band26_ok.symm
  · exact band27_ok.symm
  · exact band28_ok.symm
  · exact band29_ok.symm
  · exact band30_ok.symm
  · exact band31_ok.symm
  · exact band32_ok.symm
  · exact band33_ok.symm
  · exact band34_ok.symm
  · exact band35_ok.symm
  · exact band36_ok.symm
  · exact band37_ok.symm
  · exact band38_ok.symm
  · exact band39_ok.symm
  · exact band40_ok.symm
  · exact band41_ok.symm
  · exact band42_ok.symm

def cutBook (n : ℕ) := cutBands (n/4)

theorem cut_ready : Ready cutBook 167 := by
  refine ⟨band0_ok.symm,?_⟩
  intro k hk
  have he : q40 167 (k+1) = 4*(k+1) := by unfold q40;omega
  rw [he,cutBook,show 4*(k+1)/4=k+1 by omega]
  exact completeBands _ (by omega)

end Wits.Gaussian.V14.Geo

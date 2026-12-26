/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14OuterRowCheck
public import WitsBenchmark.V14OuterAreaBounds

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

namespace Rows.Twelve

abbrev Cut := Fin 13
abbrev Cell := Fin 12
abbrev Edge := Fin 11

def radius : Cut → ℤ := ![0,0,430,310,230,160,0,160,230,310,430,0,0]
def short : Cell → ℤ := ![7811,7363,6547,6359,6271,6423,6442,6370,6536,6787,7652,3529]
def long : Cell → ℤ := ![12145,8529,8283,7631,7162,6771,6831,7303,7842,8550,8837,8026]

def atEdge (k : Edge) : Cut := k.succ.castSucc

structure Frame where
  top : Edge → ℤ
  bottom : Edge → ℤ
  gaps : Edge → ℕ
  dist : Cell → Cell → ℕ
  origin : Cell → ℕ
  up : Edge → ℕ
  down : Edge → ℕ
  prefixUp : Cell → ℕ
  prefixDown : Cell → ℕ
  marksUp : Edge → ℤ × ℤ × ℤ
  marksDown : Edge → ℤ × ℤ × ℤ

def frameInput (f : Frame) : Input Cell where
  d := f.dist
  w := fun _ => 42
  u := fun i j => if j < i then f.prefixUp i else f.prefixDown j
  v := fun i j => if j < i then f.prefixUp j else f.prefixDown i

def compare (x y z : ℤ) (m : ℤ × ℤ × ℤ) (N : ℕ) : Prop :=
  areaCheck x m.1 (m.1+3) ∧ areaCheck y m.2.1 (m.2.1+3) ∧
  areaCheck z m.2.2 (m.2.2+3) ∧
  m.2.1+3-m.1 ≤ (N:ℤ)*(m.2.2-(m.2.1+3))

instance (x y z : ℤ) (m : ℤ × ℤ × ℤ) (N : ℕ) : Decidable (compare x y z m N) := by
  unfold compare;infer_instance

def Checks (f : Frame) : Prop :=
  (∀ k, f.origin k.castSucc + f.gaps k = f.origin k.succ) ∧
  (∀ k, f.prefixUp k.castSucc * f.up k = f.prefixUp k.succ) ∧
  (∀ k, f.prefixDown k.castSucc * f.down k = f.prefixDown k.succ) ∧
  (∀ i, 0 < f.prefixUp i ∧ 0 < f.prefixDown i) ∧
  (∀ i j, i < j → f.origin i + f.dist i j ≤ f.origin j ∧ f.dist i j = f.dist j i ∧
    539 ≤ f.dist i j) ∧
  (∀ i, f.gaps i ≤ 678 ∨ i = 0 ∨ i = 10) ∧
  f.gaps 0 ≤ 735 ∧ f.gaps 10 ≤ 735

instance (f : Frame) : Decidable (Checks f) := by unfold Checks;infer_instance

def upperTest (f : Frame) (k : Edge) :=
  compare (f.top k-long k.castSucc) (f.top k) (f.top k+short k.succ) (f.marksUp k) (f.up k)

def lowerTest (f : Frame) (k : Edge) :=
  compare (-f.bottom k-long k.succ) (-f.bottom k) (-f.bottom k+short k.castSucc)
    (f.marksDown k) (f.down k)

instance (f : Frame) (k : Edge) : Decidable (upperTest f k) := by unfold upperTest;infer_instance
instance (f : Frame) (k : Edge) : Decidable (lowerTest f k) := by unfold lowerTest;infer_instance

structure Assessed (f : Frame) : Prop where
  geometry : Checks f
  upper : ∀ k, upperTest f k
  lower : ∀ k, lowerTest f k
  rows : ∀ i, (frameInput f).passed i

structure Cuts (f : Frame) (c : Cut → ℝ) : Prop where
  start : c 0 = -44
  finish : c 12 = 44
  bounds : ∀ k, coord (f.bottom k) ≤ c (atEdge k) ∧ c (atEdge k) ≤ coord (f.top k)
  lengths : ∀ i : Cell, coord (short i) ≤ c i.succ-c i.castSucc ∧
      c i.succ-c i.castSucc ≤ coord (long i)

end Rows.Twelve

end Wits.Gaussian.V14.Outer

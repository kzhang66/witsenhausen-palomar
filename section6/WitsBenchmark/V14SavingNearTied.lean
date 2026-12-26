/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingNearInduction
public import WitsBenchmark.V14SavingOuterFinish

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

/-- The displacement from the cut is signed. Neither side of zero is excluded. -/
theorem signed_bounds (h : Candidate T (R f) a q u) (hr : R f a < 0.22)
    (hq : 1.2 < q) (hu : q < goal a (R f a)) :
    (u-(a+q))^2 ≤ q^2+5.5 ∧ u-a < 12 ∧ R f u < 1.60 := by
  have hi := hu.trans_le (goal_bounds _ _).2
  have hh : (u-(a+q))^2 ≤ q^2+5.5 := by linarith only [hr,h.high,R_nn f u]
  have hm : q^2 ≤ 5.75^2 := pow_le_pow_left₀ (by linarith only [hq]) hi.le 2
  have hd : u-(a+q) < 6.25 := by
    by_contra! hh'
    have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 6.25) hh' 2
    linarith only [hh,hb,hm]
  exact ⟨hh,by linarith only [hi,hd],by linarith only [hr,h.high,hm,sq_nonneg (u-(a+q))]⟩

theorem risk_marks (ha : a<25) (hu : q < goal a ρ) :
    q < 5.45 ∧ (4.55 ≤ q → ρ < 0.20) ∧ (4.95 ≤ q → ρ < 0.16) := by
  rw [goal,if_neg (not_le.mpr ha)] at hu
  split_ifs at hu <;> refine ⟨?_,fun _ => ?_,fun _ => ?_⟩ <;> linarith

def node (i : ℕ) := (i:ℝ)/40
def floorV (k : ℕ) := (k:ℝ)/100
def floorD (i j : ℕ) := node i-node j
def slopeEdge (j : ℕ) := rate (node j+0.025)
def gapFloor (i j : ℕ) := node i-slopeEdge j*(node j+0.025)

structure TieBox (i j k : ℕ) (q D V : ℝ) : Prop where
  signal : 101 ≤ i ∧ i ≤ 489
  offset : 48 ≤ j ∧ j ≤ 229
  loss : k < 160
  qCell : q ∈ Ico (node j) (node j+0.025)
  dCell : D ∈ Ico (floorD i j) (floorD i j+0.025)
  vCell : V ∈ Ico (floorV k) (floorV k+0.01)

theorem cover_signed (hq : q ∈ Ioo (1.2:ℝ) 5.75) (hd : D+q ∈ Ioo (2.55:ℝ) 12)
    (hv : V ∈ Ico (0:ℝ) 1.60) : ∃ i j k, TieBox i j k q D V := by
  let j := ⌊40*q⌋₊
  have hj : (j:ℝ) ≤ 40*q := Nat.floor_le (by linarith only [hq.1])
  have hj' : 40*q < (j:ℝ)+1 := Nat.lt_floor_add_one _
  let i := ⌊40*D+j⌋₊
  have hi : (i:ℝ) ≤ 40*D+j := Nat.floor_le (by linarith only [hd.1,hj'])
  have hi' : 40*D+j < (i:ℝ)+1 := Nat.lt_floor_add_one _
  let k := ⌊100*V⌋₊
  have hk : (k:ℝ) ≤ 100*V := Nat.floor_le (by linarith only [hv.1])
  have hk' : 100*V < (k:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨i,j,k,⟨?_,?_⟩,⟨?_,?_⟩,?_,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact Nat.lt_iff_add_one_le.mp (show 100 < i by
      exact_mod_cast (show (100:ℝ) < i by linarith only [hi',hj',hd.1]))
  · exact_mod_cast (show (i:ℝ) ≤ 489 by linarith only [hi,hj,hd.2])
  · exact Nat.lt_iff_add_one_le.mp (show 47 < j by
      exact_mod_cast (show (47:ℝ) < j by linarith only [hj',hq.1]))
  · have : j < 230 := by exact_mod_cast (show (j:ℝ)<230 by linarith only [hj,hq.2])
    omega
  · exact_mod_cast (show (k:ℝ) < 160 by linarith only [hk,hv.2])
  all_goals simp only [node,floorV,floorD]; linarith only [hi,hi',hj,hj',hk,hk']

end Near
end Wits.Gaussian.V14.Saving

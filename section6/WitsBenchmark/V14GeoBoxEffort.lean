/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPriced
public import WitsBenchmark.V14GeoBoxUpper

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
open Packet
variable {I J X Y : ℕ}

def loMark (i j J : ℕ) := 50*(4*i+j)+signalN i J-50*(J+1)
def hiMark (I j J : ℕ) := 50*r40 I J+signalN I j-50*j
def boxStage (i j I J : ℕ) :=
  priceEffort (4*i+j) (feeR (loMark i j J))+
    priceEffort (r40 I J) (feeL (r40 I J) (hiMark I j J))

theorem past_effort (hp : p.σ=5) (h : a ≤ b) (hc : 0 ≤ x) (hd : x ≤ y) :
    rightEffort p b y ≤ rightEffort p a x ∧ leftEffort p a x ≤ leftEffort p b y := by
  have ht := hc.trans hd
  have h1 : (∫ z, rightPiece y (z-b) ∂ProbabilityTheory.cond p.source (Ioi b)) = rightEffort p b y := trial_right hp b ht
  have h2 : (∫ z, rightPiece x (z-a) ∂ProbabilityTheory.cond p.source (Ioi a)) = rightEffort p a x := trial_right hp a hc
  rw [← h1,← h2,← trial_left hp a hc,← trial_left hp b ht]
  constructor
  · apply le_trans (cond_le (r:=b) (right_integrable p b y)
      (right_integrable p b x) (fun z => pow_le_pow_left₀ (le_max_right _ _)
        (max_le_max (by linarith only [hd]) le_rfl) _))
    exact cond_increase hp h (rightUp _) (right_integrable p _ _) (right_integrable p _ _)
  apply le_trans (cond_le (r:=a) (left_integrable p a x)
    (left_integrable p a y) (fun z => pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (by linarith only [hd]) le_rfl) _))
  exact left_order hp h _

theorem box_corners (hx : X ∈ Icc i I) (hy : Y ∈ Icc j J) :
    rLeft X Y ∈ Icc (rLeft i j) (rRight I J) ∧ rRight X Y ∈ Icc (rLeft i j) (rRight I J) := by
  have ha : (i:ℝ) ≤ X := by exact_mod_cast hx.1
  have hb : (j:ℝ) ≤ Y := by exact_mod_cast hy.1
  have hc : (X:ℝ) ≤ I := by exact_mod_cast hx.2
  have hd : (Y:ℝ) ≤ J := by exact_mod_cast hy.2
  unfold rLeft rRight
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem box_effort (hp : p.σ=5) (hQ : TailOK)
    (h : Sector i j I J) (hx : X ∈ Icc i I) (hy : Y ∈ Icc j J) :
    tableBase*(0.04*(rightEffort p (rLeft X Y) (sendTo X Y-((Y:ℝ)+1)/40)+
      leftEffort p (rRight X Y) (sendTo X Y-(Y:ℝ)/40))) ≤ (boxStage i j I J:ℝ) := by
  obtain ⟨hi,hI,hj,hJ,hx',hy'⟩ := h
  have hr : ((4*i+j:ℕ):ℝ)/40 + (sendTo i J-((J:ℝ)+1)/40) = (loMark i j J:ℝ)/2000 := by
    rw [← signal_exact,loMark,Nat.cast_sub (by unfold signalN;omega)]
    push_cast
    ring
  have hl : (r40 I J:ℝ)/40 + (sendTo I j-(j:ℝ)/40) = (hiMark I j J:ℝ)/2000 := by
    rw [← signal_exact,hiMark,Nat.cast_sub (by unfold signalN;omega)]
    push_cast
    ring
  have hcap := cap40 hI (by omega : J ≤ 167)
  have h1 := round_charge hp hQ (by omega : 4*i+j ≤ 624) (charge_r hp hr)
  have h2 := round_charge hp hQ hcap (charge_l hp hQ hcap hl (by unfold hiMark signalN;omega))
  rw [show ((4*i+j:ℕ):ℝ)/40 = rLeft i j by unfold rLeft;push_cast;ring] at h1
  rw [r40_eq] at h2
  have ha : (i:ℝ) ≤ X := by exact_mod_cast hx.1
  have hb : (j:ℝ) ≤ Y := by exact_mod_cast hy.1
  have hc : (X:ℝ) ≤ I := by exact_mod_cast hx.2
  have hd : (Y:ℝ) ≤ J := by exact_mod_cast hy.2
  have he : (J:ℝ) ≤ 166 := by exact_mod_cast hJ
  obtain ⟨h3,h4⟩ := box_corners hx hy
  have h5 : 0 ≤ sendTo i J-((J:ℝ)+1)/40 := by unfold sendTo offset;linarith [Nat.cast_nonneg (α:=ℝ) i]
  have h6 : sendTo i J-((J:ℝ)+1)/40 ≤ sendTo X Y-((Y:ℝ)+1)/40 := by unfold sendTo offset;linarith
  have h7 : 0 ≤ sendTo X Y-(Y:ℝ)/40 := by linarith only [h5,h6]
  have h8 : sendTo X Y-(Y:ℝ)/40 ≤ sendTo I j-(j:ℝ)/40 := by unfold sendTo offset;linarith
  rw [boxStage,Nat.cast_add]
  refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (add_le_add (past_effort hp h3.1 h5 h6).1 (past_effort hp h4.2 h7 h8).2)
      (by norm_num : (0:ℝ) ≤ 0.04)) tableBase_pos.le) ?_
  rw [mul_add,mul_add]
  exact add_le_add h1 h2

end Wits.Gaussian.V14.Geo

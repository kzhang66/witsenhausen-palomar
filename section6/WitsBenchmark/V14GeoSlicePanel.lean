/- Toolchain port of an existing v14 module; statements unchanged. -/
module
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

structure Panel (i j I J X Y : ℕ) : Prop where
  lowI : 40 ≤ i
  upI : I ≤ 113
  lowJ : 60 ≤ j
  upJ : J ≤ 167
  x : X ∈ Icc i I
  y : Y ∈ Icc j J

theorem panel_signals (h : Panel i j I J X Y) :
    12380 ≤ signalN i j ∧ signalN I J ≤ 14800 ∧
    signalN X Y ∈ Icc (signalN i j) (signalN I J) := by
  obtain ⟨h1,h2,h3,h4,⟨_,_⟩,⟨_,_⟩⟩ := h
  unfold signalN
  exact ⟨by omega,by omega,by omega,by omega⟩

theorem envelope_late (p : Parameters) (a : ℝ)
    (hq : q ∈ Icc (0:ℝ) 4.2) (hy : 1.5 ≤ y) (hz : y ≤ z) :
    envelope p a q z ≤ envelope p a q y := by
  rw [envelope_sum,envelope_sum]
  apply add_le_add
  · exact add_le_add (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (bell_order (by linarith) (by linarith)) (by norm_num))
      (tpos p _).le)
      (mul_le_mul_of_nonneg_left (bell_order (by linarith) hz) (weight_nn _ _ _ (by norm_num)))
  apply Finset.sum_le_sum
  intro k _
  have h := (knot_le hq (k+1)).1
  have hs := (gamma_spec (show knot q (k+1) ∈ Icc (0:ℝ) 4.2 from
    ⟨h.1,h.2.trans hq.2⟩)).1.2
  exact mul_le_mul_of_nonneg_left (bell_order (by linarith only [hs,hy]) (sub_le_sub_right hz _))
    (weight_nn _ _ _ (knot_le hq k).2)

def panelF (p : Parameters) (X Y n : ℕ) :=
  envelope p (((X:ℝ)+1)/10) (((Y:ℝ)+1)/40) (obs n)

def panelValue (p : Parameters) (X Y n : ℕ) :=
  obsCap p (((X:ℝ)+1)/10) (((Y:ℝ)+1)/40) (sendTo X Y) (obs n)

theorem panel_max (h : Panel i j I J X Y) (hf : 0 ≤ panelF p X Y n) :
    let c := (((signalN I J+1242:ℕ):ℝ)/2000)^2
    panelValue p X Y n ≤ c * capB X Y n ∧ panelValue p X Y n ≤ c * panelF p X Y n := by
  have hb : 0 < capB X Y n := phi_pos 0 _
  have h1 := sum_harm hb hf
  have hx := (panel_signals h).2.2
  have ht : (signalN X Y:ℝ) ≤ signalN I J := by exact_mod_cast hx.2
  have hh : harm (capB X Y n) (panelF p X Y n) = harm (panelF p X Y n) (capB X Y n) := by
    unfold harm
    rw [mul_comm,add_comm]
  rw [hh] at h1
  have hv : 0 ≤ sendTo X Y := by rw [← signal_exact];positivity
  have hu : sendTo X Y + 0.621 ≤ ((signalN I J + 1242:ℕ):ℝ)/2000 := by
    rw [← signal_exact]
    push_cast
    linarith only [ht]
  have hm : harm (panelF p X Y n) (capB X Y n) ≤ capB X Y n := by
    rw [harm,div_le_iff₀ (add_pos_of_nonneg_of_pos hf hb)]
    linarith only [sq_nonneg (capB X Y n)]
  have hw : panelValue p X Y n ≤ (((signalN I J+1242:ℕ):ℝ)/2000)^2 *
      harm (panelF p X Y n) (capB X Y n) := by
    unfold panelValue obsCap
    dsimp only
    split
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hv (by linarith only [hu]) 2) h1.1
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by linarith only [hv]) hu 2) h1.1
  exact ⟨hw.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _)),
    hw.trans (mul_le_mul_of_nonneg_left h1.2 (sq_nonneg _))⟩

end Wits.Gaussian.V14.Geo

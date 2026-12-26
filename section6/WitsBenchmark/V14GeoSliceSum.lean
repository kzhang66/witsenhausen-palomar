/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPanelLow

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

theorem panel_effort (hp : p.σ=5) (hQ : TailOK)
    (h : Panel i j I J X Y) :
    tableBase*(0.04*(rightEffort p (rLeft X Y) (sendTo X Y-((Y:ℝ)+1)/40)+
      leftEffort p (rRight X Y) (sendTo X Y-(Y:ℝ)/40))) ≤ (boxStage i j I J:ℝ) := by
  obtain ⟨hi,hI,hj,hJ,hx,hy⟩ := h
  have hx' := hx.1.trans hx.2
  have hy' := hy.1.trans hy.2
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
  have he : (J:ℝ) ≤ 167 := by exact_mod_cast hJ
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


theorem slice_sum (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (h : Panel i j I J X Y) :
    (∑ n ∈ Finset.range 1250, (prec:ℝ)*panelValue p X Y n) ≤
      ((5*serial (fun n => lowSlice (signalN i j) (signalN I J) (5*n+4)) 12 +
      innerSlice (signalN i j) (signalN I J) (lastQ I J) (fullWord I J) +
      10*serial (fun n => highSlice (signalN I J) (lastQ I J) (wordAt (fullWord I J) (410+10*n))) 30 +
      540*highSlice (signalN I J) (lastQ I J) (wordAt (fullWord I J) 710):ℕ):ℝ) := by
  let f := fun n => (prec:ℝ)*panelValue p X Y n
  let L := signalN i j
  let U := signalN I J
  let Q := lastQ I J
  let W := fullWord I J
  have low := tile_sum (f:=f) (fun n => lowSlice L U (5*n+4)) 0 5 12
    (fun k hk m hm => slice_early hp hQ hs h (by omega) (by omega))
  simp only [zero_add] at low
  have high := tile_sum (f:=f) (fun n => highSlice U Q (wordAt W (410+10*n))) 410 10 30
    (fun k hk m hm => slice_late hp hQ h (by omega) (by omega))
  have last : ∑ n ∈ Finset.range 540, f (710+n) ≤ ((540*highSlice U Q (wordAt W 710):ℕ):ℝ) := by
    rw [Nat.cast_mul]
    calc
      _ ≤ ∑ _ ∈ Finset.range 540, (highSlice U Q (wordAt W 710):ℝ) :=
        Finset.sum_le_sum fun n _ => slice_late hp hQ h (by decide) (by omega)
      _ = _ := by simp
  have hh : ∑ n ∈ Finset.range 350, f (60+n) ≤ (innerSlice L U Q W:ℝ) := by
    rw [innerSlice,serial_sum,Nat.cast_sum]
    apply Finset.sum_le_sum
    intro n hn
    have := Finset.mem_range.mp hn
    rw [Nat.add_comm 60 n]
    exact slice_inner hp hQ hs h (by omega)
  rw [show 1250 = 710+540 by decide,Finset.sum_range_add,show 710=410+300 by decide,
    Finset.sum_range_add,show 410=60+350 by decide,Finset.sum_range_add,Nat.cast_add,
    Nat.cast_add,Nat.cast_add]
  exact add_le_add (add_le_add (add_le_add low hh) high) last

theorem bill_slice (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (h : Panel i j I J X Y) :
    tableBase * testDebit p X Y ≤ (wholeSlice i j I J:ℝ) := by
  have hs' := slice_sum hp hQ hs h
  obtain ⟨hl,hu,hv⟩ := panel_signals h
  have hr := box_tail hl hu hv
  rw [signal_exact,le_div_iff₀ (mul_pos (by norm_num) precision_pos)] at hr
  rw [testDebit,mul_add,wholeSlice,Nat.cast_add]
  apply add_le_add (panel_effort hp hQ h)
  rw [obsTable,add_assoc,mul_add,billSlice,chargeSlice,Nat.cast_add,tableBase,Nat.cast_mul,Nat.cast_ofNat]
  refine add_le_add ?_ (le_trans (le_of_eq (mul_comm _ _)) hr)
  rw [Finset.mul_sum]
  apply le_trans _ hs'
  exact Finset.sum_le_sum fun _ _ => le_of_eq (by unfold panelValue;ring)

end Wits.Gaussian.V14.Geo

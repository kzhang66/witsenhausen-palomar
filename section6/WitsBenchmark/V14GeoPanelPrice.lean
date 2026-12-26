/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoSlicePanel
public import WitsBenchmark.V14GeoSliceCode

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

def fullWord (I J : ℕ) := packedFee oldBand extraBook I (stretch J)
def lastQ (I J : ℕ) := qLower40 (r40 I (stretch J))

theorem panel_q (hQ : TailOK) (h : Panel i j I J X Y) : 0 < lastQ I J :=
  (tail_bitmap hQ (cap40 h.upI (stretch_box _ h.upJ).2)).1

theorem panel_nn (hp : p.σ=5) (hQ : TailOK)
    (h : Panel i j I J X Y) (n : ℕ) : 0 ≤ panelF p X Y n :=
  (scaled_envelope hp hQ (h.lowI.trans h.x.1) (h.x.2.trans h.upI) (h.y.2.trans h.upJ) n).1

theorem panel_env (hp : p.σ=5) (hQ : TailOK)
    (h : Panel i j I J X Y) (hm : m < 1250) (hn : m ≤ n) :
    ((lastQ I J:ℝ)*prec)*panelF p X Y n ≤ wordAt (fullWord I J) m := by
  obtain ⟨hi,hI,hj,hJ,⟨hx,hX⟩,⟨hy,hY⟩⟩ := h
  obtain ⟨hw,hv⟩ := stretch_box _ hJ
  have ha : (X:ℝ) ≤ I := by exact_mod_cast hX
  have hb : (Y:ℝ) ≤ stretch J := by exact_mod_cast hY.trans hw
  have hc : (stretch J:ℝ) ≤ 167 := by exact_mod_cast hv
  have hh : 0 ≤ ((Y:ℝ)+1)/40 := by positivity
  have hg : ((stretch J:ℝ)+1)/40 ≤ 4.2 := by linarith only [hc]
  have hd := envelope_increases hp (by linarith only [ha] : ((X:ℝ)+1)/10 ≤ ((I:ℝ)+1)/10)
    (by linarith only [hb] : ((Y:ℝ)+1)/40 ≤ ((stretch J:ℝ)+1)/40) hh hg (obs_lo n)
  have he : obs m ≤ obs n := by
    unfold obs
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by norm_num))
  have hf := hd.trans (envelope_late p _ ⟨by positivity,hg⟩ (obs_lo m) he)
  rw [fullWord,← old_correct,fee_unpacked (extra_ready J) hQ hI hv hm]
  exact (mul_le_mul_of_nonneg_left hf (mul_nonneg (Nat.cast_nonneg _) precision_pos.le)).trans
    (scaled_envelope hp hQ (hi.trans (hx.trans hX)) hI hv m).2

theorem slice_inner (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (h : Panel i j I J X Y) (hn : n < 1250) :
    (prec:ℝ)*panelValue p X Y n ≤
      boxBill (signalN i j) (signalN I J) (sight n) (lastQ I J) (wordAt (fullWord I J) n) := by
  obtain ⟨hl,hu,hv⟩ := panel_signals h
  have he := box_scalar hs hl hu hv
    (show sight n ∈ Icc (150:ℕ) 1399 by unfold sight;constructor <;> omega)
    (panel_q hQ h) (panel_nn hp hQ h n) (panel_env hp hQ h hn le_rfl)
  dsimp only at he
  rw [near_exact,signal_exact,y_exact] at he
  exact he

theorem slice_late (hp : p.σ=5) (hQ : TailOK)
    (h : Panel i j I J X Y) (hm : m < 1250) (hn : m ≤ n) :
    (prec:ℝ)*panelValue p X Y n ≤
      highSlice (signalN I J) (lastQ I J) (wordAt (fullWord I J) m) := by
  have hh := (panel_max h (panel_nn hp hQ h n)).2
  have h1 := panel_q hQ h
  have h2 := panel_env hp hQ h hm hn
  have h3 := mul_le_mul_of_nonneg_left h2
    (sq_nonneg ((signalN I J:ℝ)+1242))
  apply le_trans (mul_le_mul_of_nonneg_left hh precision_pos.le)
  apply le_trans _ (up_ratio _ _ (by positivity))
  rw [le_div_iff₀ (by positivity)]
  push_cast
  linarith only [h3]

end Wits.Gaussian.V14.Geo

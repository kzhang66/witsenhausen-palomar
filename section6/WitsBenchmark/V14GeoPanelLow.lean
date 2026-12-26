/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoPanelPrice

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

theorem cap_first (h : Panel i j I J X Y) (hn : n ≤ m) (hm : m < 60) :
    capB X Y n ≤ capB X Y m := by
  have hr := panel_signals h
  have hx : 12380 ≤ (signalN X Y:ℝ) := by exact_mod_cast hr.1.trans hr.2.2.1
  have hv : 6.19 ≤ sendTo X Y := by rw [← signal_exact];linarith only [hx]
  have hl : obs m ≤ 2.1 := by
    have h : (m:ℝ) ≤ 60 := by exact_mod_cast hm.le
    unfold obs
    linarith only [h]
  have hu : obs n ≤ obs m := by
    unfold obs
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) (by norm_num))
  have he (u : ℕ) (hu : obs u ≤ 2.1) : capB X Y u = bell (sendTo X Y-(obs u+0.01)) := by
    rw [capB,max_eq_right (by linarith only [hu,hv] :
      obs u-sendTo X Y ≤ sendTo X Y-(obs u+0.01)),max_eq_right (by linarith only [hu,hv])]
  rw [he n (hu.trans hl),he m hl]
  exact bell_order (by linarith only [hl,hv]) (by linarith only [hu])

theorem slice_early (hp : p.σ=5) (hQ : TailOK) (hs : SheetVerified)
    (h : Panel i j I J X Y) (hn : n ≤ m) (hm : m < 60) :
    (prec:ℝ)*panelValue p X Y n ≤ lowSlice (signalN i j) (signalN I J) m := by
  have hh := (panel_max h (panel_nn hp hQ h n)).1
  obtain ⟨hl,hu,hv⟩ := panel_signals h
  have h1 := (bounds_noise hs hl hu hv (show sight m ∈ Icc (150:ℕ) 1399 by
    unfold sight
    constructor <;> omega)).2
  rw [near_exact,signal_exact,y_exact] at h1
  have h2 := (mul_le_mul_of_nonneg_left (cap_first h hn hm) precision_pos.le).trans h1
  have h3 := mul_le_mul_of_nonneg_left h2 (sq_nonneg ((signalN I J:ℝ)+1242))
  apply le_trans (mul_le_mul_of_nonneg_left hh precision_pos.le)
  apply le_trans _ (up_ratio _ _ (by decide))
  rw [le_div_iff₀ (by positivity)]
  push_cast
  linarith only [h3]

theorem tile_sum {f : ℕ → ℝ} (g : ℕ → ℕ) (A B N : ℕ)
    (h : ∀ k < N, ∀ m < B, f (A+B*k+m) ≤ g k) :
    ∑ n ∈ Finset.range (B*N), f (A+n) ≤ ((B*serial g N:ℕ):ℝ) := by
  induction N with
  | zero => simp [serial]
  | succ N ih =>
    rw [Nat.mul_succ,Finset.sum_range_add,serial,Nat.left_distrib,Nat.cast_add]
    apply add_le_add (ih (fun k hk => h k (by omega)))
    rw [Nat.cast_mul]
    calc
      _ ≤ ∑ _ ∈ Finset.range B, (g N:ℝ) := by
        apply Finset.sum_le_sum
        intro m hm
        rw [← Nat.add_assoc]
        exact h _ (by omega) m (Finset.mem_range.mp hm)
      _ = _ := by simp

end Wits.Gaussian.V14.Geo

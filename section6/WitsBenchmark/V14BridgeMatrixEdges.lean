/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixInterpolation

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {w : Window} {v M l m : ℝ}

theorem effort (h : MeasurableSet w.zone) (hw : ∀ y ∈ w.zone, 0 ≤ w.density y) (hl : 0 ≤ l)
    (x v : ℝ) : classical.k^2 * (v-x)^2 ≤ testPrice true w l x v := by
  apply le_add_of_nonneg_right
  · apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem h] with y hy
    have hd := hw y hy
    have hp := phi_pos v y
    exact mul_nonneg (div_nonneg (mul_nonneg hp.le hd)
      (add_nonneg hd (mul_nonneg hl hp.le))) (sq_nonneg _)

def LowGrid (i : Bool) (l x m : ℝ) :=
  m ≤ classical.k^2*(44.49-x)^2 ∧
  ∀ k ≤ 5010, m + 0.000031 ≤ testPrice true (lowWindow i) l x (node 44.49 k)

def HighGrid (i : Bool) (l x m : ℝ) :=
  m + 0.000062 ≤ classical.k^2*(59-x)^2 ∧
  ∀ k < 9500, m + 0.000062 ≤ testPrice true (highWindow i) l x (node 49.5 k)

theorem low_grid {i : Bool} {x : ℝ} (hl : 0 ≤ l) (hx : 49.4 ≤ x)
    (h : LowGrid i l x m) (hv : v < 49.5) :
    m ≤ testPrice true (lowWindow i) l x v := by
  have hu : node 44.49 5010 = 49.5 := by norm_num [node]
  rcases le_or_gt 44.49 v with hs | hs
  · refine endpoints (F:=testPrice true (lowWindow i) l x) (d:=0.00002995322)
      (by decide : 0 < 5010) (a:=44.49) ⟨hs,hv.le.trans_eq hu.symm⟩ ?_ ?_
    · intro t ht b c hb hc h'
      exact low_interpolation i x hl ht hb hc (h'.trans_eq hu)
    intro k hk
    exact le_trans (by linarith : m + 0.00002995322 ≤ m + 0.000031) (h.2 k hk)
  have he := effort (w:=lowWindow i) measurableSet_Icc (fun _ _ => low_pos i _) hl x v
  refine h.1.trans (le_trans ?_ he)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [sub_sq_comm (44.49:ℝ) x,sub_sq_comm v x]
  exact pow_le_pow_left₀ (by linarith) (sub_le_sub_left hs.le x) _

theorem high_grid {i : Bool} {x : ℝ} (hl : 0 ≤ l) (hx : x ≤ 55.4)
    (h : HighGrid i l x m) (hv : 49.5 ≤ v) :
    m ≤ testPrice true (highWindow i) l x v := by
  have hu : node 49.5 9500 = 59 := by norm_num [node]
  have he := effort (w:=highWindow i) measurableSet_Icc
    (fun _ _ => mul_nonneg (rates_ok i).1.le (phi_pos _ _).le) hl x
  rcases le_or_gt v 59 with hs | hs
  · refine endpoints (F:=testPrice true (highWindow i) l x) (d:=0.000033338012)
      (by decide : 0 < 9500) (a:=49.5) ⟨hv,hs.trans_eq hu.symm⟩ ?_ ?_
    · intro t ht b c hb hc h'
      exact high_interpolation i x hl ht hb hc (h'.trans_eq hu)
    intro k hk
    apply le_trans (by linarith : m+0.000033338012 ≤ m+0.000062)
    rcases hk.eq_or_lt with rfl' | hk'
    · rw [rfl',hu];exact h.1.trans (he 59)
    exact h.2 k hk'
  refine le_trans (by linarith : m ≤ m+0.000062) (h.1.trans (le_trans ?_ (he v)))
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by linarith) (sub_le_sub hs.le (le_refl x)) _) (sq_nonneg _)
end Signal
end Wits.Gaussian.V14.RayProof

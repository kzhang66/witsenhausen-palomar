/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZSpeedBasis_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Outer Local13
namespace Speed

def W : ℕ → Outer.Polynomial → ℕ
  | _,[] => 0
  | k,c::cs => k*k*spot.weight k*summed phaseB Int.natAbs 0 c + W (k+1) cs

def U (k : ℕ) := summed spot (charge phaseB 0) k
variable {k : ℕ} {B : Outer.Polynomial} {t s z w : ℝ}

theorem joint (ht : |t| ≤ phaseB.value) (hs : |s| ≤ phaseB.value)
    (hz : |z| ≤ spot.value) (hw : |w| ≤ spot.value)
    (hc : ∀ c ∈ B, c.length ≤ phaseB.depth+1) (hn : B.length+k ≤ spot.depth+1) :
    |evaluate z (fun c => curve c t) k B - evaluate w (fun c => curve c s) k B| ≤
      (U k B:ℝ)/D*|t-s| + (W k B:ℝ)/D*|z-w| := by
  induction B generalizing k with
  | nil => simp [evaluate,U,summed,W]
  | cons c B ih =>
    simp only [List.length_cons] at hn
    have h₀ := hc c List.mem_cons_self
    have h₁ := ih (k:=k+1) (fun b hb => hc b (List.mem_cons_of_mem _ hb)) (by omega)
    have h₂ := mul_le_mul (Axis.bound (a:=spot) (by decide) spot_hi hz (k:=k) (by omega))
      (gap_curve ht hs h₀) (abs_nonneg _) (by positivity)
    have h₃ := mul_le_mul (gap_cheb hz hw (k:=k) (by omega)) (value_curve hs h₀)
      (abs_nonneg _) (by positivity)
    rw [evaluate,evaluate,add_sub_add_comm,show cheb k z*curve c t-cheb k w*curve c s =
      cheb k z*(curve c t-curve c s)+(cheb k z-cheb k w)*curve c s by ring]
    refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) h₁).trans ?_)
    rw [abs_mul,abs_mul]
    refine (add_le_add (add_le_add h₂ h₃) le_rfl).trans_eq ?_
    simp only [U,summed,W,D]
    push_cast
    ring

def isEnd (i : Fin 13) : Bool := i = 0 || i = 12
def speed (i : Fin 13) : ℕ := if isEnd i then 304 else 408

theorem all_cells : ∀ i, (cells i).length ≤ spot.depth+1 ∧
    (cells i).all (fun c => c.length ≤ phaseB.depth+1) = true ∧
    250000*U 0 (cells i)+speed i*W 0 (cells i) < 1420*D := by decide +kernel

theorem trial_difference (i : Fin 13) (ht : |t| ≤ phaseB.value) (hs : |s| ≤ phaseB.value)
    (hz : |z| ≤ spot.value) (hw : |w| ≤ spot.value)
    {e : ℝ} (he : 0 ≤ e) (h₁ : |t-s| ≤ 250*e)
    (h₂ : |z-w| ≤ (speed i:ℝ)/1000*e) :
    |Outer.trial (cells i) t z-Outer.trial (cells i) s w| ≤ 1.42*e := by
  obtain ⟨hn,hc,hh⟩ := all_cells i
  simp only [List.all_eq_true,decide_eq_true_eq] at hc
  have hd : (0:ℝ) < D := by norm_num [D,phaseB,spot,Axis.scale,Outer.scale]
  have hl : (U 0 (cells i):ℝ)/D*250 + (W 0 (cells i):ℝ)/D*((speed i:ℝ)/1000) ≤ 1.42 := by
    have hu := (Nat.cast_lt (α:=ℝ)).mpr hh
    push_cast at hu
    refine le_trans (b:=(250000*(U 0 (cells i):ℝ)+(speed i:ℝ)*W 0 (cells i))/(D*1000:ℝ))
      (le_of_eq (by ring)) ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [hu]
  apply (joint ht hs hz hw hc (k:=0) hn).trans
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ (by positivity))
    (mul_le_mul_of_nonneg_left h₂ (by positivity))).trans ?_
  rw [←mul_assoc,←mul_assoc,←add_mul]
  exact mul_le_mul_of_nonneg_right hl he
end Speed
end Wits.Gaussian.V14.InlineTransfer

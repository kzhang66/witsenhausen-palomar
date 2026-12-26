/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatchMass
public import WitsBenchmark.V14BridgeMatrixMirror_M
public import WitsBenchmark.V14BridgeBoundData

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 7600000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
namespace Match
open InlineTransfer InlineTransfer.Envelope RayProof Packet Real
variable {i : Bool}

theorem mesh_ok (i : Bool) :
    Envelope.Valid (pass i) (eps i) (rates i).l (rates i).u (rates i).H (rates i).G := by
  cases i
  · exact Envelope.mesh.1
  exact Envelope.mesh.2.1

theorem rate_low (i : Bool) : (rates i).A ≤ p i*(1-(0.01704+eps i)^2/2) := by
  cases i <;> norm_num [rates,p,eps]

theorem rate_high (i : Bool) :
    q i*(1+(0.01704+eps i)^2*InlineTransfer.allowance) ≤ (rates i).B * (rates i).M := by
  have h : exp (0.123*6.62) ≤ (2259:ℝ)/1000 :=
    InlineTransfer.exp_bound 814260 2259 1000 (by decide) (by norm_num) (by decide +kernel)
  cases i <;> norm_num [rates,q,eps,InlineTransfer.allowance] at h ⊢ <;> linarith only [h]

theorem near_eq (y : ℝ) : nearDensity y = Envelope.P y := by
  unfold nearDensity Envelope.P
  split
  · rw [φ,Gaussian.normalize]; ring
  rfl

theorem terminal_D (i : Bool) (y : ℝ) :
    lowerDensity (rates i) y ≤
      Envelope.D (p i) (eps i) (rates i).l (rates i).u y y + Envelope.P y := by
  rw [lowerDensity,near_eq,Envelope.D,min_comm,φ,φ,Gaussian.normalize,
    Gaussian.normalize,←mul_min_of_nonneg _ _ Gaussian.norm_pos.le,mul_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_right (rate_low i)
    (mul_nonneg Gaussian.norm_pos.le (le_min (Wpos _ _).le (Wpos _ _).le))) le_rfl

theorem terminal_B (i : Bool) (y : ℝ) :
    Envelope.B (q i) (eps i) (rates i).l y ≤ farUpper (rates i) y := by
  rw [farUpper,φ,Gaussian.normalize,Envelope.B]
  apply le_trans _ (mul_le_mul_of_nonneg_right (rate_high i)
    (mul_nonneg Gaussian.norm_pos.le (Wpos _ _).le))
  exact le_of_eq (by ring)

theorem upper_bound (i : Bool) (y : ℝ) :
    Envelope.upper (q i) (eps i) (rates i).l (rates i).H (rates i).G y ≤
    upperMean (rates i) y := by
  rw [upperMean,Envelope.upper,near_eq]
  split
  next h =>
    have hp : 0 < Envelope.P y := Envelope.P_pos (by linarith only [h])
    have hd : 0 < B (q i) (eps i) (rates i).l y := by
      have hq : 0 < q i := by cases i <;> norm_num [q]
      have hg := Gaussian.norm_pos
      have hw := Wpos y (rates i).l
      unfold Envelope.B InlineTransfer.allowance
      positivity
    exact sub_le_sub_left (div_le_div_of_nonneg_left
      (mul_nonneg (sub_nonneg.mpr (rates_ok i).2.2.2.2.2.1) hp.le)
      (add_pos hp hd) (add_le_add le_rfl (terminal_B i y))) _
  exact le_rfl

end Match
end Wits.Gaussian.V14.Inward.Reach.Joint

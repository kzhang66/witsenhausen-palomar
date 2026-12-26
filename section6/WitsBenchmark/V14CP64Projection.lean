/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP62Weighted

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Projection
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 18000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {l h Q C z B D m : ℕ}

theorem joint_square {x s t v w : ℝ} (hw : 0 ≤ w) (hx : 0 ≤ x)
    (hd : x ≤ s+t) (hv : s^2*w ≤ v) :
    16*w*x^2 ≤ (16+57*w)*(v+(16/57)*t^2) := by
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hd 2)
    (show 0 ≤ 16*w by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hv (show 0 ≤ 16+57*w by positivity)
  linarith only [h₁,h₂,sq_nonneg (57*w*s-16*t)]

def Bill (l Q C m : ℕ) : Prop :=
  (16*unit+57*m)*(25000*C+Q^2) ≤
    400*m*l^2+(16*unit+57*m)*(l-Q)^2

instance (l Q C m : ℕ) : Decidable (Bill l Q C m) := by unfold Bill;infer_instance

theorem bill_value (hq : Q ≤ l) (hb : Bill l Q C m) :
    (16+57*val m)*((C:ℝ)/1000+0.04*((Q:ℝ)/1000)^2) ≤
    16*val m*((l:ℝ)/1000)^2+(16+57*val m)*(0.04*(((l:ℝ)-Q)/1000)^2) := by
  unfold Bill at hb
  have hv := Nat.cast_le (α:=ℝ) |>.mpr hb
  push_cast [Nat.cast_sub hq] at hv
  unfold val
  have h := unit_pos
  field_simp
  linarith

def Box (z B Q C l h D : ℕ) : Prop :=
  4025 ≤ l ∧ h ≤ D ∧ Q ≤ l ∧ Bill l Q C (tally z (h+B) l)
instance (z B Q C l h D : ℕ) : Decidable (Box z B Q C l h D) := by unfold Box;infer_instance

theorem pay {g δ v q r : ℝ} (hx : Box z B Q C l h D)
    (hr : g^2*val (tally z (h+B) l) ≤ v)
    (hg : (l:ℝ)/1000 ≤ g+δ/2) (hd : (l:ℝ)/1000 ≤ r+q)
    (hq : 0 ≤ q) (hQ : q ≤ (Q:ℝ)/1000) :
    (C:ℝ)/1000+0.04*q^2 ≤ v+0.04*r^2+(4/57)*δ^2 := by
  obtain ⟨_,_,hl,hb⟩ := hx
  have he : (Q:ℝ) ≤ l := by exact_mod_cast hl
  have hm := val_nonneg (tally z (h+B) l)
  have hu : 0 < 16+57*val (tally z (h+B) l) := by positivity
  have h₁ := pow_le_pow_left₀ hq hQ 2
  have h₂ := pow_le_pow_left₀ (by linarith only [he] : 0 ≤ ((l:ℝ)-Q)/1000)
    (by linarith only [hd,hQ] : ((l:ℝ)-Q)/1000 ≤ r) 2
  apply le_of_mul_le_mul_left _ hu
  linarith only [bill_value hl hb,joint_square hm (by positivity) hg hr,
    mul_le_mul_of_nonneg_left h₁ hu.le,mul_le_mul_of_nonneg_left h₂ hu.le]

def Chain (z B Q C D : ℕ) : ℕ → List ℕ → Prop
  | l, [] => D ≤ l
  | l, h::hs => Box z B Q C l h D ∧ Chain z B Q C D h hs

instance (z B Q C D l : ℕ) (hs : List ℕ) :
    Decidable (Chain z B Q C D l hs) := by
  induction hs generalizing l with
  | nil => rw [Chain];infer_instance
  | cons h hs ih =>
    haveI := ih h
    rw [Chain]
    infer_instance

theorem cover {x : ℝ} {hs : List ℕ} (hw : Chain z B Q C D l hs)
    (hx : (l:ℝ)/1000 ≤ x) (hu : x < (D:ℝ)/1000) :
    ∃ i j, Box z B Q C i j D ∧ x ∈ Icc ((i:ℝ)/1000) ((j:ℝ)/1000) := by
  induction hs generalizing l with
  | nil =>
    rw [Chain] at hw
    have h : (D:ℝ) ≤ l := by exact_mod_cast hw
    linarith only [h,hx,hu]
  | cons h hs ih =>
    rw [Chain] at hw
    rcases le_total x ((h:ℝ)/1000) with h₁|h₁
    · exact ⟨l,h,hw.1,hx,h₁⟩
    exact ih hw.2 h₁

set_option maxHeartbeats 150000000

theorem strip_108 : Chain 11676 84 2725 220 5211 4025
    [4399,4650,4815,4926,5003,5057,5097,5126,5148,5165,5178,5188,5196,5202,5206,5210,5211] :=
  by decide +kernel

theorem bounds_108 :
    Numeric.Certified (25*(origin 7-width 5)) (25*(origin 7+108)) 11676 ∧
    Numeric.Certified (25*(origin 7-width 5)) (25*(origin 7+0)) 1590 ∧
    Numeric.Certified (25*(origin 7-0)) (25*(origin 7+108)) 3872 := by decide +kernel
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Projection

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP61Sweep

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {l h z Q K C B t D : ℕ}

def Window (z B Q K C l h t : ℕ) : Prop :=
  K+3132 ≤ l ∧ Q ≤ l ∧ t ≤ K ∧
  (t=K ∨ 1425000*C+57*Q^2 ≤ 100*t^2+57*(l-Q)^2+1425000*270) ∧
  let v := tally z (h+B) (l-K+468);
  4*t*unit ≤ 57*(l-t)*v ∧
  (1425000*C+57*Q^2)*unit ≤ 1425*(l-t)^2*v+(100*t^2+57*(l-Q)^2)*unit

instance (z B Q K C l h t : ℕ) : Decidable (Window z B Q K C l h t) := by unfold Window;infer_instance

private theorem compare_nat {V : ℕ} (hl : K ≤ l) (hq : Q ≤ l)
    (hm : 4*K*unit ≤ 57*(l-K)*V)
    (hv : (1425000*C+57*Q^2)*unit ≤ 1425*(l-K)^2*V+(100*K^2+57*(l-Q)^2)*unit) :
    (4/57)*((K:ℝ)/1000) ≤ (((l:ℝ)-K)/1000)*val V ∧
    (C:ℝ)/1000+0.04*((Q:ℝ)/1000)^2 ≤
      (((l:ℝ)-K)/1000)^2*val V + (4/57)*((K:ℝ)/1000)^2 + 0.04*(((l:ℝ)-Q)/1000)^2 := by
  have hm' := Nat.cast_le (α:=ℝ) |>.mpr hm
  have hv' := Nat.cast_le (α:=ℝ) |>.mpr hv
  push_cast [Nat.cast_sub hl,Nat.cast_sub hq] at hm' hv'
  unfold val
  constructor
  · rw [←mul_div_assoc _ _ (unit:ℝ),le_div_iff₀ unit_pos]
    linarith only [hm']
  rw [←sub_le_iff_le_add,←sub_le_iff_le_add,←mul_div_assoc,le_div_iff₀ unit_pos]
  linarith only [hv']


theorem paid {g δ r q v : ℝ} (hx : Window z B Q K C l h t)
    (hc : g^2*val (tally z (h+B) (l-K+468)) ≤ v)
    (hw : δ ≤ (K:ℝ)/1000)
    (hg : (l:ℝ)/1000 ≤ g+δ) (hD : (l:ℝ)/1000 ≤ r+q)
    (hq : 0 ≤ q) (hQ : q ≤ (Q:ℝ)/1000) (hV : 0.27 ≤ v) :
    (C:ℝ)/1000+0.04*q^2 ≤ v+0.04*r^2+(4/57)*δ^2 := by
  obtain ⟨hk,hl,ht,hU,hm,hv⟩ := hx
  have ha : t ≤ l := by omega
  have ha' : (t:ℝ) ≤ l := by exact_mod_cast ha
  have hl' : (Q:ℝ) ≤ l := by exact_mod_cast hl
  have h₁ := pow_le_pow_left₀ hq hQ 2
  have h₂ := pow_le_pow_left₀ (by linarith only [hl'] : 0 ≤ ((l:ℝ)-Q)/1000)
    (by linarith only [hD,hQ] : ((l:ℝ)-Q)/1000 ≤ r) 2
  rcases le_or_gt δ ((t:ℝ)/1000) with hm' | hm'
  · have hv' := compare_nat ha hl hm hv
    have he := angle (g:=g) (val_nonneg _) (by linarith only [ha']) hv'.1 hm'
      (by linarith only [hg])
    linarith only [hv'.2,he,hc,h₁,h₂]
  rcases hU with he|he
  · subst t
    exact False.elim (not_lt_of_ge hw hm')
  have he' := Nat.cast_le (α:=ℝ) |>.mpr he
  push_cast [Nat.cast_sub hl] at he'
  have h₃ := pow_le_pow_left₀ (by positivity) hm'.le 2
  linarith only [he',h₁,h₂,h₃,hV]

def Block (z B Q K C D : ℕ) : ℕ → List (ℕ × ℕ) → Prop
  | l, [] => D ≤ l
  | l, h::hs => Window z B Q K C l h.1 h.2 ∧ Block z B Q K C D h.1 hs

instance (z B Q K C D l : ℕ) (hs : List (ℕ × ℕ)) :
    Decidable (Block z B Q K C D l hs) := by
  induction hs generalizing l with
  | nil => rw [Block];infer_instance
  | cons h hs ih =>
    haveI := ih h.1
    rw [Block]
    infer_instance

theorem cover {x : ℝ} {hs : List (ℕ × ℕ)} (hw : Block z B Q K C D l hs)
    (hx : (l:ℝ)/1000 ≤ x) (hu : x < (D:ℝ)/1000) :
    ∃ i j t, Window z B Q K C i j t ∧ x ∈ Icc ((i:ℝ)/1000) ((j:ℝ)/1000) := by
  induction hs generalizing l with
  | nil =>
    rw [Block] at hw
    have h : (D:ℝ) ≤ l := by exact_mod_cast hw
    linarith only [h,hx,hu]
  | cons h hs ih =>
    rw [Block] at hw
    rcases le_total x ((h.1:ℝ)/1000) with h₁|h₁
    · exact ⟨l,h.1,h.2,hw.1,hx,h₁⟩
    exact ih hw.2 h₁

def Grid (A J b z w B Q K C D : ℕ) (hs : List (ℕ × ℕ)) : Prop :=
  width b < origin A ∧ 0 < z ∧ w ≤ z ∧ (z-w)*25*b ≤ z*B ∧
  Numeric.Certified (25*(origin A-width b)) (25*(origin A+J)) z ∧
  Numeric.Certified (25*(origin A-0)) (25*(origin A+J)) w ∧
  Q ≤ D ∧ Q^2+25000*C ≤ (D-Q)^2+25000*270 ∧ Block z B Q K C D 4025 hs
instance (A J b z w B Q K C D : ℕ) (hs : List (ℕ × ℕ)) :
    Decidable (Grid A J b z w B Q K C D hs) := by unfold Grid;infer_instance
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Weighted

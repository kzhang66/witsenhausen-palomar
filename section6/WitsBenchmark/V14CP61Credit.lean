/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP60Rect

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine
open Parameters Local Local.Low Real Trace Packet Central Saving.Near
open Calc
open Wits.Gaussian.V14.Outer.Gap
open GateCount
set_option maxHeartbeats 25000000
set_option maxRecDepth 48000
set_option Elab.async false
variable {p : Parameters} {s j w z A B i l : ℕ} {m : ℝ}

open Rows60Fine (adjusted relative)
variable {t b h k : ℕ} {β L ξ c y v : ℝ} {next : Bool}

variable {d : ℕ}

theorem single61 (hi : 3600 ≤ l) (hz : 0 < z) (ht : 0 < t) :
    val (piece z d l t) ≤
      rateRect (Numeric.trial z) ((d:ℝ)/1000) (((l:ℝ)-468)/1000) t / 100 := by
  have hg : (((l-468)/25:ℕ):ℝ)/40 ≤ ((l:ℝ)-468)/1000 := by
    have h : 25*((l-468)/25)+468 ≤ l := by omega
    have h' := Nat.cast_le (α:=ℝ) |>.mpr h
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_ofNat] at h'
    linarith only [h']
  have hs := share_lower (matched (d:=d) (t:=t) hz)
  have h := relative (by omega : 0 < (l-468)/25) ht hg hs
  rw [le_div_iff₀' (by norm_num : (0:ℝ) < 100)]
  have he := lower_div (3989 * ar ((t+1)^2) * ratio z d l t * ratio z d l t) (1000000*unit^2)
  push_cast at he
  apply le_trans (scalar_bound unit_pos he)
  have hy : |-edge (t+1)| ≤ Outer.Gap.tick (t+1) := by
    rw [edge,neg_neg,abs_of_nonneg (by positivity)]
    exact le_rfl
  exact mul_le_mul (bell_floor hy) (pow_le_pow_left₀ (val_nonneg _) h 2)
    (sq_nonneg _) (gaussianPDFReal_nonneg ..)

private theorem sum_le61 (n : ℕ) (f : ℕ → ℕ) (g : ℕ → ℝ)
    (h : ∀ u < n, val (f u) ≤ g u) :
    val (GateCount.block f n) ≤ ∑ k ∈ Finset.range n, g k := by
  induction n with
  | zero => simp [GateCount.block,val]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    refine le_trans ?_ (add_le_add (ih (fun u hu => h u (by omega))) (h n (Nat.lt_succ_self _)))
    change val (GateCount.block f n + f n) ≤ _
    rw [val,val,val,Nat.cast_add,add_div]

theorem price61 (hi : 3600 ≤ l) (hz : 0 < z) :
    val (tally z d l) ≤
      rectangles 80 (count l) (rateRect (Numeric.trial z) ((d:ℝ)/1000) (((l:ℝ)-468)/1000)) := by
  apply sum_le61 (count l) (fun u => piece z d l (80+u))
    (fun t => rateRect (Numeric.trial z) ((d:ℝ)/1000) (((l:ℝ)-468)/1000) (80+t)/100)
  intro t _
  exact single61 hi hz (by omega)


namespace Credit
variable {Q K C : ℕ}

def Test (b z Q K C l h : ℕ) : Prop :=
  K+3132 ≤ l ∧ Q ≤ l ∧
  let v := tally z (h+25*b) (l-K+468);
  4*K*unit ≤ 57*(l-K)*v ∧
  (1425000*C+57*Q^2)*unit ≤ 1425*(l-K)^2*v+(100*K^2+57*(l-Q)^2)*unit

instance (b z Q K C l h : ℕ) : Decidable (Test b z Q K C l h) := by unfold Test;infer_instance

private theorem convert_test {V : ℕ} (hl : K ≤ l) (hq : Q ≤ l)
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

theorem angle {G A g v w : ℝ} (hv : 0 ≤ v) (hG : 0 ≤ G)
    (hm : (4/57)*A ≤ G*v) (hw : w ≤ A) (hg : G + (A-w) ≤ g) :
    G^2*v+(4/57)*A^2 ≤ g^2*v+(4/57)*w^2 := by
  have hh := sub_nonneg.mpr hw
  have he := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (add_nonneg hG hh) hg 2) hv
  linarith only [he,mul_le_mul_of_nonneg_right hm hh,sq_nonneg (A-w),
    mul_nonneg (sq_nonneg (A-w)) hv]

theorem cash_out {g δ D q v : ℝ} (hx : Test b z Q K C l h)
    (hc : g^2*val (tally z (h+25*b) (l-K+468)) ≤ v)
    (hw : δ ≤ (K:ℝ)/1000)
    (hg : (l:ℝ)/1000 ≤ g+δ) (hD : (l:ℝ)/1000 ≤ D+q)
    (hq : 0 ≤ q) (hQ : q ≤ (Q:ℝ)/1000) :
    (C:ℝ)/1000+0.04*q^2 ≤ v+0.04*D^2+(4/57)*δ^2 := by
  obtain ⟨hk,hl,hm,hv⟩ := hx
  have ha : K ≤ l := by omega
  have hv' := convert_test ha hl hm hv
  have ha' : (K:ℝ) ≤ l := by exact_mod_cast ha
  have hl' : (Q:ℝ) ≤ l := by exact_mod_cast hl
  have he := angle (g:=g) (val_nonneg _) (by linarith only [ha']) hv'.1 hw
    (by linarith only [hg])
  have h₁ := pow_le_pow_left₀ hq hQ 2
  have h₂ := pow_le_pow_left₀ (by linarith only [hl'] : 0 ≤ ((l:ℝ)-Q)/1000)
    (by linarith only [hD,hQ] : ((l:ℝ)-Q)/1000 ≤ D) 2
  linarith only [hv'.2,he,hc,h₁,h₂]
end Credit
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine

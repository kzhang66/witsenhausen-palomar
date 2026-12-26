/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoAngles

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {D V L U A j k α : ℝ}

def reverseMin (U A l u : ℝ) :=
  A - 0.04*max (l*(2*U+l)) (u*(2*U+u))

def binMin (B l u n : ℝ) := (l^2 * overlap u n - B)/n

theorem reverse_min (hd : D ≤ U) (ha : A ≤ V) (he : e ∈ Icc l u) (h0 : 0 ≤ e) :
    reverseMin U A l u ≤ V-0.04*e*(2*D+e) := by
  unfold reverseMin
  linarith only [ha,mul_le_mul_of_nonneg_left hd h0,endpoints (D:=U) he]

theorem binary_min (hB : V ≤ B) (he : e ∈ Icc l u) (hl : 0 ≤ l) (hn : 0 < t) :
    binMin B l u t ≤ (e^2*overlap e t-V)/t := by
  have hi : 0 ≤ overlap u t := integral_nonneg fun z =>
    (sum_harm (phi_pos 0 z) (mul_nonneg hn.le (phi_pos u z).le)).1
  unfold binMin
  exact div_le_div_of_nonneg_right (sub_le_sub
    (mul_le_mul (pow_le_pow_left₀ hl he.1 2) (overlap_decreases hn (hl.trans he.1) he.2)
      hi (sq_nonneg _)) hB) hn.le

def riskMin (L U A B l u n : ℝ) :=
  max (max 0 (reverseMin U A l u))
    (max (binMin B l u n) (if u ≤ 1.94 then trigMin L U A B l u else 0))

def AdmissibleRisk (D V e m : ℝ) :=
  0 ≤ m ∧ V-0.04*e*(2*D+e) ≤ m ∧
  (∀ t : ℝ, 0 < t → (e^2*overlap e t-V)/t ≤ m) ∧
  (e ≤ 1.94 → 0.35+(V-0.35)*cos (freq*e)-0.08*D*sin (freq*e)/freq ≤ m)

theorem risk_min (hD : D ∈ Icc L U) (hV : V ∈ Icc A B)
    (he : e ∈ Icc l u) (hl : 0 ≤ l) (hn : 0 < t) (hm : AdmissibleRisk D V e m) :
    riskMin L U A B l u t ≤ m := by
  have h0 := hl.trans he.1
  refine max_le (max_le hm.1 ((reverse_min hD.2 hV.1 he h0).trans hm.2.1))
    (max_le ((binary_min hV.2 he hl hn).trans (hm.2.2.1 _ hn)) ?_)
  split
  · rename_i h
    exact (trig_min hl h he hD hV).trans (hm.2.2.2 (he.2.trans h))
  exact hm.1

def rowFloor (α k j i t : ℝ) :=
  riskMin (α/40) ((α+1)/40) (k/100) ((k+1)/100) (j/100) ((j+1)/100) t +
    (max 0 (max (5*α+2*j-20*i) (20*i-(5*α+2*j+7))))^2/10^6

def Flight (α k : ℝ) (F : ℕ → ℝ) :=
  ∀ i : ℕ, i ≤ 80 →
    0 ≤ F i ∧ F i ≤ 0.04*max (α/40+5-(i:ℝ)/10) 0 ^2 ∧
    ∀ j : ℤ, j ∈ Icc (0:ℤ) 499 → ∃ t : ℝ, 0 < t ∧ F i ≤ rowFloor α k j i t

theorem flight_bound {F : ℕ → ℝ} (hf : Flight α k F)
    (hd : 40*D ∈ Icc α (α+1)) (hv : 100*V ∈ Ico k (k+1)) (he : 0 ≤ e)
    (hm : AdmissibleRisk D V e m) {i : ℕ} (hi : i ≤ 80) :
    F i ∈ Icc (0:ℝ) (m+0.04*(D+e-(i:ℝ)/10)^2) := by
  obtain ⟨h0,h1,h2⟩ := hf i hi
  refine ⟨h0,?_⟩
  rcases le_or_gt 5 e with h|h
  · exact h1.trans ((effort_past (by linarith [hd.1] : α/40 ≤ D) h).trans
      (le_add_of_nonneg_left hm.1))
  obtain ⟨hj,hj'⟩ := lower_index (l:=0) (r:=500) (x:=100*e)
    (by norm_num;linarith) (by norm_num;linarith)
  let J := ⌊100*e⌋
  have hJ : J ∈ Icc (0:ℤ) 499 := by
    norm_num at hj
    exact ⟨by exact_mod_cast hj.1,by exact_mod_cast hj.2⟩
  obtain ⟨t,ht,ht'⟩ := h2 J hJ
  have hq : 100*e ∈ Icc (J:ℝ) (J+1:ℝ) := ⟨hj'.1,hj'.2.le⟩
  have hL : 0 ≤ (J:ℝ)/100 := by
    exact div_nonneg (by exact_mod_cast hJ.1) (by norm_num)
  refine ht'.trans (add_le_add (risk_min ?_ ?_ ?_ hL ht hm) (effort_cell hd hq))
  · constructor <;> linarith [hd.1,hd.2]
  · constructor <;> linarith [hv.1,hv.2]
  constructor <;> linarith [hq.1,hq.2]

end Wits.Gaussian.V14.Geo

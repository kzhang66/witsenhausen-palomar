/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14CP65Base

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Flat
open Parameters Local Local.Low Trace Packet Central Saving.Near
open Wits.Gaussian.V14.Outer.Gap
set_option maxHeartbeats 24000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ}
variable {A J Q C z w V : ℕ} {a q r u x v M P N : ℝ}

theorem eliminate (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k=0.2)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hc : Candidate T (R (p.fit T)) a q u) (ha : centerLo A ≤ a) (he : a < 20)
    (hC : R (p.fit T) a < (C:ℝ)/1000) (hr : R (p.fit T) u < 0.70)
    (hd : 4.025 ≤ u-a) (hu : u-a ≤ 4.11) (hg : 3.5 ≤ u-leftSignal T (a+q))
    (hcell : Cell A J Q C z w V) (hq : node J ≤ q) (hQ : q ≤ node Q) : False := by
  obtain ⟨hw,hz,hZ,hW,hB,hm₀,hn₀,hw₀,hpr,hfee⟩ := hcell
  have hk' : p.k^2=0.04 := by rw [hk];norm_num
  have hopt : Opt (p.k^2) (R (p.fit T)) (a+q) u := by rw [hk'];exact hc.chosen
  have hl := min_incoming hi
  have hb : WeightBand a 1.9 0.125 := Or.inl ⟨he,Or.inl ⟨rfl,rfl⟩⟩
  have hm : (width 5:ℝ)/40 ≤ 1.9 := by norm_num [width]
  have h₁ := Numeric.mass (p:=p) (s:=A) (j:=J) hp hw hm hm₀
  have h₂ : 1 ≤ tail p (centerLo A-1.9)/tail p (centerLo A)-1 := by
    have h := Numeric.mass (p:=p) (s:=A) (j:=0) hp hw hm hn₀
    norm_num [Numeric.trial,floorProb,node] at h ⊢
    exact h
  have h₃ := Numeric.mass (p:=p) (s:=A) (j:=J) (w:=0) (m:=0)
    hp (by unfold origin;omega) (by norm_num) hw₀
  obtain ⟨h₄,h₅⟩ := Weighted.mix_beta hW hB (by norm_num : (0.125:ℝ)=((5:ℕ):ℝ)/40)
  have hM := (Numeric.positive hz).le
  have hN := reserve (a:=centerLo A) (q:=node J) h₁ h₂
  have hcap : Numeric.trial z ≤ 16 := by
    unfold Numeric.trial
    have hz' : (z:ℝ) ≤ 16000 := by exact_mod_cast hZ
    linarith only [hz']
  have hP : (3.7:ℝ)^2 * val (tally z 4196 4025) ≤ R (p.fit T) u := by
    refine Fine.Corrected.posterior_sum ht hopt (by linarith only [hg]) (by decide)
      (by norm_num) hz ?_
    intro x hx v hv hv' hv''
    have hx₁ : 1 ≤ u-a+x := by push_cast at hx;linarith only [hd,hx.1]
    have hx₂ := hx.2.le
    have hf := split_odds (B:=0.086) ht hp hk' hi ho hl hb ha hq (by unfold node;positivity)
      h₁ h₃ (by norm_num) (by unfold Numeric.trial;positivity) h₄
      (by norm_num at h₅ ⊢;exact h₅) hu hx₁
    rw [show ((4196:ℕ):ℝ)/1000=4.11+0.086 by norm_num] at hv''
    apply raise_gap hv (hv'.trans hcap) (hv''.trans hf)
    have hc' := moment_credit (g:=3.5) (K:=0.525) ht hp hk' hi ho hl hb ha hq
      (by unfold node;positivity) hN (by positivity) hu hx₁ hopt hg (by linarith only [hd]) (by norm_num)
    exact (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hv'' (by norm_num : (0:ℝ) ≤ 0.4)).trans
        (shift_odds hM hx₂)) (by norm_num : (0:ℝ) ≤ 0.525)).trans hc'
  have hV : (V:ℝ)/1000000 ≤ R (p.fit T) u := by
    refine le_trans ?_ hP
    have h := (Nat.cast_le (α:=ℝ)).mpr hpr
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat] at h
    rw [val,←mul_div_assoc,le_div_iff₀ unit_pos]
    linarith only [h]
  rcases hfee with h|⟨h,h'⟩
  · have hx : (700000:ℝ) ≤ V := by exact_mod_cast h
    linarith only [hx,hV,hr]
  have hx : (Q:ℝ) ≤ 160 := by exact_mod_cast h
  have hx' := (Nat.cast_le (α:=ℝ)).mpr h'
  push_cast at hx'
  unfold node at hQ
  have hs := mul_nonneg (sub_nonneg.mpr hd)
    (show 0 ≤ u-a+4.025-2*q by linarith only [hd,hQ,hx])
  linarith only [hs,hx',hQ,hV,hC,trace_square ho hc.chosen,sq_nonneg (leftSignal T (a+q)-a)]
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills.Fine.Credit.Flat

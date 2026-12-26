/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.PracBothKnots

@[expose] public section

/-! ### PracCutDecrease -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

theorem den_balance (g t : ℝ) : 1/4 ≤ shape g t 1 1 := by
  let A := g^2*t^2/2
  let B := g^2*(1-t)^2/2
  have h : 0 ≤ (t^2-(1-t)^2)*(exp A-exp B) := by
    rcases le_total ((1-t)^2) (t^2) with ha|ha
    · exact mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr (Real.exp_le_exp.mpr
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg g)) (by norm_num))))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr ha) (sub_nonpos.mpr (Real.exp_le_exp.mpr
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha (sq_nonneg g)) (by norm_num))))
  have h1 := mul_nonneg (sq_nonneg (2*t-1)) (add_pos (Real.exp_pos A) (Real.exp_pos B)).le
  rw [shape,curvature,(tilt_pair one_pos one_pos g t).2.2,tilt,div_one,div_one,div_mul_eq_mul_div,div_mul_eq_mul_div,
    ← add_div,le_div_iff₀ (den_pos one_pos one_pos g t)]
  simp only [den,div_one]
  change _ * (exp A + exp B) ≤ exp A * t^2 + exp B * (1-t)^2
  linarith only [h,h1]

theorem less_far (hg : 3.55 ≤ g) (hs : g ≤ s) (t : ℝ) :
    Charge.core s t 1 1 ≤ Charge.core g t 1 1 := by
  have h : 0 < g := by linarith
  have h1 := h.trans_le hs
  have h2 : slope g t 1 1 ≤ 0 := by
    rw [Charge.slope,sub_nonpos,div_le_iff₀ h]
    have hh := mul_le_mul_of_nonneg_left (den_balance g t) (sq_nonneg g)
    nlinarith only [hg,hh]
  apply (Real.log_le_log_iff (core_pos one_pos one_pos h1 t)
    (core_pos one_pos one_pos h t)).mp
  exact (support_log one_pos one_pos h h1 t).trans
    (add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg h2 (sub_nonneg.mpr hs)))

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracCutGrid -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Cutoff
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Sites Charge Numbers Table
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 6000
def knot (i : ℕ) : ℝ := ((i:ℝ)-64)/128
def distAt (i : ℕ) := (i-64)+(64-i)
def tap (s i : ℕ) := node s 128 (distAt i)
def level (s i : ℕ) := up (tap s i+tap s (i+1)) 2
def slice (s i : ℕ) := cell (level s i) (level s (255-i)) 1 1 unit

def prefixSum (s : ℕ) : ℕ → ℕ
 | 0 => 0
 | i+1 => prefixSum s i + slice s i

def cents (s : ℕ) := (100*phiInt*s^3*prefixSum s 256)/(128*10^14*25^3*unit)

theorem dist_sq (i : ℕ) : (distAt i:ℝ)^2 = ((i:ℝ)-64)^2 := by
  by_cases h : 64 ≤ i
  · rw [distAt,Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,Nat.cast_ofNat]
  have hl : i ≤ 64 := by omega
  rw [distAt,Nat.sub_eq_zero_of_le hl,zero_add,Nat.cast_sub hl,Nat.cast_ofNat,sub_sq_comm]

theorem taps {s i : ℕ} (hs : s ≤ 117) (hi : i ≤ 256) :
    exp (gap s^2*knot i^2/2) ≤ amount (tap s i) := by
  have hd : distAt i ≤ 192 := by unfold distAt;omega
  have hu := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hs hs) hd) hd
  have h1 : s*s*distAt i*distAt i ≤ 32*(1250*128*128) := hu.trans (by decide)
  have h2 := exp_upper _ _ (by decide : 0 < 1250*128*128) h1
  refine le_trans (le_of_eq ?_) h2
  congr 1
  rw [gap,knot];push_cast
  rw [mul_assoc ((s:ℝ)*s),← sq (distAt i:ℝ),dist_sq]
  ring

end Wits.Gaussian.Local.Cutoff
end
end

/-! ### PracEverything -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Sites
variable {s : ℕ}

theorem free_if_empty (hc : Payable s m n c) (hz : ¬ (0 < m ∧ 0 < n)) : c ≤ 0 := by
  rcases hc with h0|⟨_,_,_,_,hv|hv⟩
  · exact h0
  · exact (hz ⟨hv.2.1.trans_le hv.2.2.1,hv.2.2.2.1.trans_le hv.2.2.2.2⟩).elim
  exact (hz ⟨hv.2.2.2.1.trans_le hv.2.2.2.2,hv.2.1.trans_le hv.2.2.1⟩).elim

theorem all_knots (hs : 88 ≤ s) (hS : s+1 ≤ 200) (hg : knot0 g = gap s)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (F : ℝ → ℝ)
    (h1 : Payable s m n (F (gap s))) (h2 : Payable (s+1) m n (F (gap (s+1))))
    (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ)
    (hgap : 4.6 ≤ g) :
    (∫ t, F (move (z+g) t-move z t) ∂uniform) ≤ m*rightPart h z+n*leftPart h (z+g) := by
  by_cases hz : 0 < m ∧ 0 < n
  · obtain ⟨A,B,hA,hB,hC⟩ := combined hs hS hg hz.1 hz.2 F h1 h2
    exact gap_average hc hD hh hgap hm hn hA F hB hC z
  rw [(gap_test z g F).2,hg,← step_up]
  have hw := (between_knots g).1
  apply le_trans (add_nonpos (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hw.2)
    (free_if_empty h1 hz)) (mul_nonpos_of_nonneg_of_nonpos hw.1 (free_if_empty h2 hz)))
  have ha : ∀ a t, 0 ≤ account h a t := fun _ _ =>
    mul_nonneg (ladder_pos _).1.le (sq_nonneg _)
  exact add_nonneg (mul_nonneg hm (integral_nonneg (ha _))) (mul_nonneg hn (integral_nonneg (ha _)))

end Wits.Gaussian.Local.Table
end
end

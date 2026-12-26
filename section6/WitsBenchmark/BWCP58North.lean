/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWFee1
public import WitsBenchmark.V14CP55GapReal
public import WitsBenchmark.V14CP53Boxes
public import WitsBenchmark.V14CP51Begin

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills
open Parameters Local Local.Low TableBound Trace Packet Central Saving.Near
set_option maxHeartbeats 110000000
set_option maxRecDepth 65000
set_option Elab.async false
variable {p : Parameters} {s i k b z : ℕ} {m L β ξ c y w : ℝ}

/-- Monotonicity of the Gaussian mass ratio allows all 33 remaining rows
to use a single anchor at s=7 in the dense pressure calculation. -/
def NorthRate (b z : ℕ) : Prop :=
  width b < origin 7 ∧ 0 < z ∧
  Numeric.Certified (25*(origin 7-width b)) (25*(origin 7+101)) z ∧
  ∀ u : Fin 32, let i := 161+u.val
                19204 ≤ 400*CP50Dense.radius z i b 101 + (i-101)*(i-101)
instance (b z : ℕ) : Decidable (NorthRate b z) := by unfold NorthRate;infer_instance

theorem north5 : NorthRate 5 10347 := by score_decide [NorthRate,CP50Dense.radius]
theorem north7 : NorthRate 7 15332 := by score_decide [NorthRate,CP50Dense.radius]
theorem north10 : NorthRate 10 23450 := by score_decide [NorthRate,CP50Dense.radius]

theorem north_rate (hp : p.σ=5) (hs : 7 ≤ s) (hk : 27 ≤ k) (hg : 700 ≤ spanGap i 101)
    (h : NorthRate b z)
    (hn : Necessary p false s i 101 k ((width b:ℝ)/40) (span s b)
      ((b:ℝ)/40) (shift b) (pad b) y w) : False := by
  obtain ⟨hw,hz,hc,h₀⟩ := h
  have hM := Numeric.mass (p:=p) (s:=7) (w:=width b) (j:=101) (z:=z) hp hw le_rfl hc
  have hv : (0:ℝ) < (width b:ℝ)/40 := by
    have hw' : 0 < width b := by unfold width;split_ifs <;> decide
    positivity
  have hm := hM.trans (north hp hs (le_refl 101) hv)
  unfold spanGap at hg
  have hu := dual_bound (le_refl s) (le_refl 101) (by omega) hn
  rw [show topRisk s = 8800 by unfold topRisk;split_ifs <;> omega] at hu
  have hl : 161 ≤ i := by omega
  have hU : i ≤ 192 := by
    by_contra! he
    have h₂ := Nat.mul_le_mul (show 92 ≤ i-101 by omega) (show 92 ≤ i-101 by omega)
    omega
  specialize h₀ ⟨i-161,by omega⟩
  simp only [Fin.val_mk,Nat.add_sub_of_le hl] at h₀
  exact CP50Dense.reject (b:=b) rfl hm hz (by decide) (by omega) hn

theorem north_strip (hp : p.σ=5) (hr : RowCode s m L β ξ c) (hs : 7 ≤ s) (hS : s < 40)
    (hk : 27 ≤ k) (hn : Necessary p false s i 101 k m L β ξ c y w) : False := by
  have hg := span700 hp hr hS hk hn
  cases hr with
  | short _ =>
    apply north_rate (y:=y) (w:=w) hp hs hk hg north5
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | medium _ =>
    apply north_rate (y:=y) (w:=w) hp hs hk hg north7
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | long _ =>
    apply north_rate (y:=y) (w:=w) hp hs hk hg north10
    norm_num [width,span,shift,pad] at hn ⊢
    exact hn
  | middle _ _ => omega
  | late _ => omega
end Wits.Gaussian.V14.Geo.OuterTrial.FineGate.Force.Curved.CutBills

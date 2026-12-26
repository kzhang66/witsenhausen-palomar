/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeQuadCode

@[expose] public section

/-! ### V14BridgeQuadExpo -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
open Real
variable {p : Line} {t x : ℝ}

theorem spread (hp : Enc p t x) (ht : |t| ≤ 1) :
    |(S:ℝ)*x-p.a| ≤ (width p:ℝ) := by
  have hb : |(p.b:ℝ)*t| ≤ |(p.b:ℝ)| :=
    (abs_mul ..).trans_le (mul_le_of_le_one_right (abs_nonneg _) ht)
  rw [width,Int.cast_add,Int.cast_abs,add_comm |(p.b:ℝ)|]
  exact (abs_sub_le _ ((p.a:ℝ)+p.b*t) _).trans (add_le_add hp
    (by rwa [add_sub_cancel_left]))

theorem exp_rem (hp : Enc p t x) (ht : |t| ≤ 1) (h : width p ≤ S) :
    (S:ℝ)*|exp (x-(p.a:ℝ)/S)-1-(x-(p.a:ℝ)/S)| ≤
      (((width p * width p/S:ℤ)):ℝ)+1 := by
  let z := x-(p.a:ℝ)/S
  have hu : (S:ℝ)*|z| ≤ (width p:ℝ) := by
    rw [←abs_of_pos spos,←abs_mul]
    unfold z
    rw [mul_sub,mul_div_cancel₀ _ spos.ne']
    exact spread hp ht
  have hv : |z| ≤ 1 := by
    apply le_of_mul_le_mul_left _ spos
    rw [mul_one]
    exact hu.trans (Int.cast_le.mpr h)
  apply (mul_le_mul_of_nonneg_left (Real.abs_exp_sub_one_sub_id_le hv) spos.le).trans
  have hw := pow_le_pow_left₀ (mul_nonneg spos.le (abs_nonneg _)) hu 2
  rw [mul_pow,sq_abs] at hw
  apply le_of_mul_le_mul_right _ spos
  have hr := (div_round (width p*width p)).2
  rw [Int.cast_mul] at hr
  change (S:ℝ)*z^2*S ≤ _
  rw [show (S:ℝ)*z^2*S=(S:ℝ)^2*z^2 by ring]
  apply hw.trans
  rw [sq,add_mul,one_mul,add_comm]
  exact sub_le_iff_le_add.mp hr

theorem Enc.expo (hp : Enc p t x) (ht : |t| ≤ 1) (ha : safe p = true) :
    Enc (expo p) t (exp x) := by
  obtain ⟨h₁,h₂⟩ := of_decide_eq_true ha
  let z := x - (p.a:ℝ)/S
  have hh : Enc (tangent p) t (exp z) := by
    rw [Enc,tangent]
    simp only [Int.cast_add,Int.cast_one]
    have he : (S:ℝ)*exp z-((S:ℝ)+p.b*t) =
        (S*x-(p.a+p.b*t)) + S*(exp z-1-z) := by
      dsimp [z]
      field_simp [spos.ne']
      ring
    rw [he,add_assoc (p.r:ℝ)]
    apply (abs_add_le ..).trans
    rw [abs_mul,abs_of_pos spos]
    exact add_le_add hp (exp_rem hp ht h₁)
  have hw := (center_ok h₂ t).times hh ht
  rwa [←Real.exp_add,show (p.a:ℝ)/S+z=x by unfold z;ring] at hw
end Wits.Gaussian.V14.CheckedQuad
end
end

/-! ### V14BridgeQuadFirst -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
set_option maxHeartbeats 150000000
theorem bound_first : total false .n ≤ 0 := by decide +kernel
end Wits.Gaussian.V14.CheckedQuad
end
end

/-! ### V14BridgeQuadTests1 -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.CheckedQuad
open Parameters Reference InlineTransfer
set_option maxRecDepth 28000
set_option maxHeartbeats 8200000
set_option maxHeartbeats 180000000
theorem ok1 : valid true = true := by decide +kernel
theorem check1_lo : total true .lo ≤ 0 := by decide +kernel
theorem check1_hi : total true .hi ≤ 0 := by decide +kernel
theorem check1_sq : total true .sq ≤ 0 := by decide +kernel
theorem check1_n : total true .n ≤ 0 := by decide +kernel
theorem check1_g : total true .g ≤ 0 := by decide +kernel
theorem check1_n' : total true .n' ≤ 0 := by decide +kernel
theorem check1_g' : total true .g' ≤ 0 := by decide +kernel
end Wits.Gaussian.V14.CheckedQuad
end
end

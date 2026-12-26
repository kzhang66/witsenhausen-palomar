/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFarCells

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Far
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {h : ℝ → ℝ} {B : ℝ}
theorem field_curve (hs : limits h a) (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ z, |h z| ≤ 2*|z|+B) (hd : d ∈ Icc (0:ℝ) 0.90) :
    0.0316 < deriv (deriv (R h)) (a+d)/2 := by
  obtain ⟨i,_,hi,hx⟩ := grid_covered (i:=0) (n:=35) (d:=d)
    (by norm_num [knot];constructor <;> linarith only [hd.1,hd.2])
  obtain ⟨hv,hq,hw⟩ := turn_growth hc hb hg (by norm_num : |(1:ℝ)|=1) (a+d)
  have h0 := (avg_const 4).plus (avg_bend hv hq hw)
  have hf := forced hc hs.1 hb hg
  rw [(turn_right_formula hc hf (a+d) 0).2.2,add_zero] at h0
  simp only [turn,one_mul] at h0
  have h1 := integrate_rows h0.1 (bend_row hs hi hx) (fun z hz => tail_four hz _)
  rw [h0.2] at h1
  have h2 : (4031600000:ℝ)*(scale:ℝ) < tabSum (bendCell i) 320 := by
    exact_mod_cast (pass_bend hi).1
  rw [div_le_iff₀ (by norm_num [scale])] at h1
  norm_num only [scale,Int.cast_ofNat] at h1 h2
  linarith only [h1,h2]

theorem right_endpoint (hi : i < 102) (hd : d ∈ Icc (0.90:ℝ) 2.55)
    (hu : d ≤ knot (i+1)) :
    0.22+0.04*d*(11.5-d) ≤ (riskTarget i:ℝ)/10^17 := by
  have h1 : (i:ℝ) ≤ 101 := by exact_mod_cast (show i ≤ 101 by omega)
  have h2 : knot (i+1) ≤ 2.55 := by unfold knot;push_cast;linarith only [h1]
  have h3 := mul_nonneg (sub_nonneg.mpr hu) (by linarith only [hd.2,h2] : 0 ≤ 11.5-d-knot (i+1))
  unfold knot at h3
  unfold riskTarget
  rw [Int.ofNat_eq_natCast]
  push_cast at h3 ⊢
  linarith only [h3]

theorem field_height (hs : limits h a) (hc : Continuous h) (hb : 0 ≤ B)
    (hg : ∀ z, |h z| ≤ 2*|z|+B) (hd : d ∈ Icc (0.90:ℝ) 2.55) :
    0.22+0.04*d*(11.5-d) < R h (a+d) := by
  obtain ⟨i,hl,hi,hx⟩ := grid_covered (i:=36) (n:=65) (d:=d)
    (by norm_num [knot];constructor <;> linarith only [hd.1,hd.2])
  have he := integrate_rows (R_integrable hc hb hg (a+d))
    (fun n _ => risk_row hs hx n) (fun _ _ => sq_nonneg _)
  have h1 : (riskTarget i:ℝ) < tabSum (riskCell i) 320 := by exact_mod_cast pass_risk hl hi
  exact lt_of_le_of_lt (right_endpoint hi hd hx.2)
    (lt_of_lt_of_le (div_lt_div_of_pos_right h1 (by norm_num)) he)

end Wits.Gaussian.Local.Low.Far

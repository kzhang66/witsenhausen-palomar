/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCone_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

def ratio (t z : ℝ) := exp (t*z-t^2/2)
def charge (f : ℝ → ℝ) (g l t z : ℝ) := bill (f z) g l (ratio t z) t

theorem phi_shift (u z : ℝ) : φ u (u+z) = φ 0 z := by
  simp [φ,gaussianPDFReal]

theorem phi_step (u z t : ℝ) : φ (u+t) (u+z) = φ 0 z * ratio t z := by
  simp only [φ,normalize,W,ratio,mul_assoc,← Real.exp_add]
  congr 2
  ring

theorem ratio_mono (ht : 0 ≤ t) : Monotone (ratio t) := by
  intro x y h
  exact Real.exp_le_exp.mpr (sub_le_sub_right (mul_le_mul_of_nonneg_left h ht) _)

theorem upper_charge (hf : ∀ z, 0 < f z) (hm : Antitone f)
    (ht : 0 < t) (hl : 0 < l) (hg : 0 < g) :
    ∃ C : ℝ, ∀ z, |charge f g l t z| ≤ C := by
  let c := (Real.log (l/2)+t^2/2)/t
  have hc : ratio t c = l/2 := by
    unfold ratio c
    rw [mul_div_cancel₀ _ ht.ne',add_sub_cancel_right,Real.exp_log (by positivity)]
  let B := f c*(2*t+t^2/g)+1/l*(f c)^2
  refine ⟨max (l*t^2) B,fun z => ?_⟩
  have hb : 0 < ratio t z := Real.exp_pos _
  unfold charge
  rw [abs_of_nonneg (bill_sign (hf z).le hb hl ht.le hg)]
  rcases le_total z c with h|h
  · have hb' := (ratio_mono ht.le h).trans_eq hc
    have hd : ratio t z < l := by linarith only [hl,hb']
    rw [bill,if_pos hd]
    refine (min_le_right _ _).trans (le_max_of_le_left ?_)
    rw [quadraticBill,div_le_iff₀ (sub_pos.mpr hd)]
    nlinarith only [mul_nonneg (by positivity : 0 ≤ l*t^2)
      (show 0 ≤ l-2*ratio t z by linarith only [hb'])]
  apply le_max_of_le_right
  refine le_trans (show bill (f z) g l (ratio t z) t ≤ linearBill (f z) g l (ratio t z) t by
    unfold bill; split_ifs; exact min_le_left _ _;exact le_rfl) ?_
  exact add_le_add (mul_le_mul_of_nonneg_right (hm h) (by positivity))
    (mul_le_mul (max_le (sub_le_self _ (by positivity)) (by positivity))
      (pow_le_pow_left₀ (hf z).le (hm h) 2) (sq_nonneg _) (by positivity))

theorem charge_int (hf : ∀ z, 0 < f z) (hm : Antitone f)
    (ht : 0 < t) (hl : 0 < l) (hg : 0 < g) :
    Integrable (fun z => φ 0 z * charge f g l t z) := by
  obtain ⟨C,hC⟩ := upper_charge hf hm ht hl hg
  have hm₁ : Measurable (ratio t) := by unfold ratio; fun_prop
  have hm₂ := hm.measurable
  have hm₃ : Measurable (charge f g l t) := by
    unfold charge bill
    apply Measurable.ite (measurableSet_lt hm₁ measurable_const)
    · unfold linearBill quadraticBill; fun_prop
    · unfold linearBill; fun_prop
  apply ((integrable_gaussianPDFReal 0 1).mul_const C).mono'
  · exact ((show Continuous (φ 0) by unfold φ gaussianPDFReal;fun_prop).measurable.mul
      hm₃).aestronglyMeasurable
  filter_upwards with z
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (phi_pos _ _)]
  exact mul_le_mul_of_nonneg_left (hC z) (phi_pos _ _).le

end Wits.Gaussian.V14.Saving

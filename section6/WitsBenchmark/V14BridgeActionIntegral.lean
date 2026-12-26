/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCleanAlignment
public import WitsBenchmark.V14BridgeSwitchEnergy

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
variable {T : ℝ → ℝ} {x : ℝ} {d : Fin 12 → ℝ} {i : Fin 12}

/-- The loss has small global integral. The optimal conditional cost is
    charged only on the union of the small intervals. -/
def charge (T : ℝ → ℝ) (d : Fin 12 → ℝ) (x : ℝ) :=
    2*(moved (align d)).indicator (val T) x + loss T x

theorem charge_nn (ht : T ∈ classical.canonical) (d : Fin 12 → ℝ) (x : ℝ) :
    0 ≤ charge T d x :=
  add_nonneg (mul_nonneg (by norm_num) (indicator_nonneg (fun y _ => pos T y) _)) (loss_nn ht x)

theorem charge_on (hx : x ∈ moved (align d)) :
    charge T d x = line T x (T x) + line T x (I94 x) := by
  rw [charge,indicator_of_mem hx,loss]
  change 2*line T x (T x) + _ = _
  ring

theorem charge_total (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    Integrable (charge T d) classical.source ∧
    (∫ x, charge T d x ∂classical.source) ≤ 2*1.65e-10 + 1.79e-14 := by
  have hm := (covers hd).moved_meas
  have hi := ((finite ht).indicator hm).const_mul (2:ℝ)
  obtain ⟨hl,_,hb⟩ := loss_total ht hd hoff
  refine ⟨hi.add hl,?_⟩
  unfold charge
  rw [integral_add hi hl,integral_const_mul,integral_indicator hm]
  linarith only [switch_energy ht hd,hb]

theorem integrate_action (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d)
    {f : ℝ → ℝ} (hf : Integrable f classical.source) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hin : ∀ x, x ∈ mid → x ∈ moved (align d) → f x ≤ b*charge T d x)
    (hout : ∀ x, x ∈ mid → x ∉ moved (align d) → f x ≤ a*(firstError T x)^2) :
    (∫ x in mid, f x ∂classical.source) ≤ a*(1.47e-9)^2+b*(2*1.65e-10 + 1.79e-14) := by
  have ho : Bound classical.source (offStrip T (align d)) 1.47e-9 := hoff
  obtain ⟨hi,hb'⟩ := charge_total ht hd hoff
  let g := fun x => a*(offStrip T (align d) x)^2+b*charge T d x
  have hg : Integrable g classical.source := (ho.int.const_mul a).add (hi.const_mul b)
  rw [← integral_indicator mid_meas]
  apply le_trans (b := ∫ x, g x ∂classical.source)
  · apply integral_mono (hf.indicator mid_meas) hg
    intro x
    have h₁ := mul_nonneg ha (sq_nonneg (offStrip T (align d) x))
    have h₂ := mul_nonneg hb (charge_nn ht d x)
    by_cases h : x ∈ mid
    · rw [indicator_of_mem h]
      by_cases hm : x ∈ moved (align d)
      · exact (hin x h hm).trans (le_add_of_nonneg_left h₁)
      apply le_trans _ (le_add_of_nonneg_right h₂)
      rw [offStrip,indicator_of_mem (show x ∈ mid \ moved (align d) from ⟨h,hm⟩)]
      exact hout x h hm
    rw [indicator_of_notMem h]
    exact add_nonneg h₁ h₂
  unfold g
  rw [integral_add (ho.int.const_mul a) (hi.const_mul b),integral_const_mul,integral_const_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left ho.sq ha) (mul_le_mul_of_nonneg_left hb' hb)

theorem motion_clean (ht : T ∈ classical.canonical) (hx : x ∈ mid) :
    pair T x ≤ (2400:ℝ)^2 * (firstError T x)^2 := by
  have h := reference45 (show |x| ≤ 49.4 from le_of_not_gt hx)
  by_cases hv : |T x| ≤ 46
  · have hm := (move_bound ht hv (show |I94 x| ≤ 46 by linarith only [h])).sq
    rw [abs_sub_comm,mul_pow,sq_abs] at hm
    exact hm
  have h₁ : line T x (T x) ≤ 105 := mid_energy ht (le_of_not_gt hx)
  unfold firstError
  linarith only [unit_separation h hv,second_by_rows ht x,h₁,estimate ht hx h]

end Wits.Gaussian.V14.Inward

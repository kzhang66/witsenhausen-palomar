/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingCone_M
public import WitsBenchmark.V14SavingLeft
public import WitsBenchmark.V14AdjacentTrace_M
public import WitsBenchmark.PracWayTransport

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

open Central
def conditional (p : Parameters) (r s : ℝ) := dens p (r+s)/Geo.tail p r
def crossing (p : Parameters) (a b : ℝ) :=
  (25*(Real.log (Geo.tail p a)-Real.log (Geo.tail p b)))/(b-a)-(a+b)/2

theorem profile (hp : p.σ=5) (a s : ℝ) :
    conditional p a s = unitFactor/5 * exp (-(1/50)*(a+s)^2 - Real.log (Geo.tail p a)) := by
  rw [Real.exp_sub,Real.exp_log (Geo.tpos p _),conditional,Geo.dens_exp hp,mul_div_assoc]

theorem cuts (hp : p.σ=5) (hab : a < b) (s : ℝ) :
    (s ≤ crossing p a b → conditional p a s ≤ conditional p b s) ∧
    (crossing p a b ≤ s → conditional p b s ≤ conditional p a s) := by
  rw [profile hp,profile hp]
  have hu := div_pos norm_pos (show (0:ℝ)<5 by norm_num)
  unfold crossing
  constructor
  · intro h
    rw [le_sub_iff_add_le,le_div_iff₀ (sub_pos.mpr hab)] at h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) hu.le
  · intro h
    rw [sub_le_iff_le_add,div_le_iff₀ (sub_pos.mpr hab)] at h
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [h])) hu.le

theorem centered_order (hp : p.σ=5) (hab : a < b) (hf : MonotoneOn f (Ici 0)) (hs : 0 ≤ s) :
    conditional p b s*(f s-f (max 0 (crossing p a b))) ≤
    conditional p a s*(f s-f (max 0 (crossing p a b))) := by
  rcases le_total s (crossing p a b) with h|h
  · exact mul_le_mul_of_nonpos_right ((cuts hp hab s).1 h)
      (sub_nonpos.mpr (hf hs (mem_Ici.mpr (le_max_left 0 (crossing p a b))) (h.trans (le_max_right _ _))))
  exact mul_le_mul_of_nonneg_right ((cuts hp hab s).2 h)
      (sub_nonneg.mpr (hf (mem_Ici.mpr (le_max_left 0 (crossing p a b))) hs (max_le hs h)))

def E (p : Parameters) (r : ℝ) (f : ℝ → ℝ) :=
  ∫ x, f (x-r) ∂ProbabilityTheory.cond p.source (Ioi r)

theorem transported (hi : Integrable (fun x => f (x-r)) p.source) :
    Integrable (fun s => conditional p r s*f s) ∧
      E p r f = ∫ s in Ioi (0:ℝ), conditional p r s*f s := by
  have h₁ := (source_integral hi).1.comp_add_left r
  simp only [add_sub_cancel_left] at h₁
  simp only [conditional,div_mul_eq_mul_div]
  refine ⟨h₁.div_const _,?_⟩
  rw [E,Geo.conditional_formula,integral_div]
  congr 1
  rw [← integral_indicator measurableSet_Ioi,source,integral_gaussianReal_eq_integral_smul p.Vpos,
    ← integral_add_left_eq_self _ r,← integral_indicator measurableSet_Ioi]
  apply integral_congr_ae
  filter_upwards with s
  have he : r+s ∈ Ioi r ↔ s ∈ Ioi (0:ℝ) := by simp
  by_cases h : s ∈ Ioi (0:ℝ) <;> simp [indicator,he,h,dens]

theorem centered (hi : Integrable (fun x => f (x-r)) p.source) (c : ℝ) :
    Integrable (fun s => conditional p r s*(f s-c)) ∧
      E p r f - c = ∫ s in Ioi (0:ℝ), conditional p r s*(f s-c) := by
  have h₀ : p.source (Ioi r) ≠ 0 := by
    simpa only [compl_Iic] using (split_mass p r).2
  letI := cond_isProbabilityMeasure h₀
  have h₁ := transported (p:=p) (r:=r) (f:=fun s => f s-c) (hi.sub (integrable_const _))
  refine ⟨h₁.1,?_⟩
  rw [← h₁.2,E,E,integral_sub (cond_integrable h₀ hi) (integrable_const _),integral_const,
    probReal_univ,one_smul]

theorem ordered_average (hp : p.σ=5) (hab : a ≤ b) (hf : MonotoneOn f (Ici 0))
    (ha : Integrable (fun x => f (x-a)) p.source)
    (hb : Integrable (fun x => f (x-b)) p.source) :
    E p b f ≤ E p a f := by
  rcases hab.eq_or_lt with rfl|h
  · exact le_rfl
  let c := f (max 0 (crossing p a b))
  rw [← sub_le_sub_iff_right c]
  rw [(centered (f:=f) (r:=b) hb c).2,(centered (f:=f) (r:=a) ha c).2]
  apply setIntegral_mono_on (centered (f:=f) (r:=b) hb c).1.integrableOn
    (centered (f:=f) (r:=a) ha c).1.integrableOn measurableSet_Ioi
  exact fun s hs => centered_order hp h hf (mem_Ioi.mp hs).le

end Wits.Gaussian.V14.Saving

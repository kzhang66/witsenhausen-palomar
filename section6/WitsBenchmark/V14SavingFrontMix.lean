/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingFrontRisk
public import WitsBenchmark.V14SavingFrontMean_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
theorem crude_mix {P H : ℝ} (hp : 0 < P) (hq : 0 < q)
    (ha : P ≤ A) (hb : q ≤ B) (hl : -0.176 ≤ H) (hu : H ≤ v) :
    harm P q*(v-H)^2 ≤ (v+0.176)^2 * harm A B := by
  have h1 : harm P q ≤ harm A B := by
    apply le_trans (lower_harm hp hq.le ha)
    rw [show harm A q = harm q A by unfold harm;ring,show harm A B = harm B A by unfold harm;ring]
    exact lower_harm hq (hp.le.trans ha) hb
  rw [mul_comm (harm P q)]
  exact mul_le_mul (pow_le_pow_left₀ (sub_nonneg.mpr hu) (by linarith) 2)
    h1 (sum_harm hp hq.le).1 (sq_nonneg _)

theorem branch_mix (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ≤ 4.2) (h0 : a ∈ Icc (4:ℝ) 11.4) (h1 : 1.5 ≤ q)
    (hw : Saving.Front.Window T a q) (hy : y ≤ z) (hc : 1.5 ≤ y)
    (hv : 6.19 ≤ v) (hB : φ (a+v) (a+z) ≤ B) :
    let P := Packet.P p.source (Iic (a+q)) T (a+z)
    let H := Packet.H p.source (Iic (a+q)) T (a+z)
    let U := envelope p A Q y
    let θ := v*B/(U+B)
    let F := harm P (φ (a+v) (a+z))*(a+v-H)^2
    F ≤ (v+0.176)^2*harm U B ∧ (max (2/y) 0.5 ≤ θ → F ≤ v^2*harm U B) := by
  have h2 : Q ∈ Icc (0:ℝ) 4.2 := ⟨by linarith,hQ⟩
  have hu := prefix_bound ht.1.sig hp ha hq h2 hw hy hc
  have hP := (density_data ht (a+q)).2 (a+z)
  have hφ := phi_pos (a+v) (a+z)
  have hl := posterior_lower ht hp h0 ⟨h1,hq.trans hQ⟩ hw (hc.trans hy)
  have hT (x) (h : x<a+q) : T x ≤ a+0.72 := by
    rcases le_total x a with hx|hx
    · linarith [hw.prior x hx]
    linarith only [(hw.active x ⟨hx,h⟩).2,h,hq,hQ]
  have hh := kept_upper (source_halves p (a+q)).1 ht.1.sig hT (a+z)
  dsimp only
  constructor
  · rw [show a+v-Packet.H p.source (Iic (a+q)) T (a+z) =
      v-(Packet.H p.source (Iic (a+q)) T (a+z)-a) by ring]
    exact crude_mix hP hφ hu hB hl (by linarith)
  intro h
  have h3 := (le_max_right _ _).trans h
  have h4 := (div_le_iff₀ (by linarith : 0 < y)).mp ((le_max_left _ _).trans h)
  exact sharp_mix hP hφ (hP.trans_le hu) hB rfl (retained_cost ht hp ha hq h2 hw hy hc h3 h4)

theorem observation_box (hz : z ∈ Icc y (y+0.005)) :
    φ (a+v) (a+z) ≤ bell (max 0 (max (y-v) (v-(y+0.005)))) := by
  apply displaced_pdf (le_max_left _ _)
  exact max_le (abs_nonneg _) (max_le (by linarith [hz.1,le_abs_self (z-v)])
    (by linarith [hz.2,neg_le_abs (z-v)]))

end Wits.Gaussian.V14.Geo.Opening

/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndFlowCells

@[expose] public section

/-! ### V13EndFlowMoment -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11

def inside (c : Cell) (f : ℝ → ℝ) (y q b t x : ℝ) :=
  (val c t x-b)*density c f y q t x
def changeInside (c : Cell) (f : ℝ → ℝ) (y q b t x : ℝ) :=
  (c.q + (val c t x-b)*(c.q-q)*zed c y q t x)*density c f y q t x
def slab (c : Cell) (F : ℝ → ℝ → ℝ) (t : ℝ) :=
  ∫ x in left c t..right c t, F t x
def traceTerm (c : Cell) (F : ℝ → ℝ → ℝ) (t : ℝ) :=
  c.vr * F t (right c t) - c.vl * F t (left c t)

theorem slab_deriv (c : Cell) {F G : ℝ → ℝ → ℝ}
    (hc : Continuous (Function.uncurry F)) (hd : Continuous (Function.uncurry G))
    (dh : ∀ t x, HasDerivAt (fun r => F r x) (G t x) t) (a : ℝ) :
    HasDerivAt (slab c F) (slab c G a + traceTerm c F a) a := by
  rw [traceTerm,←add_sub_assoc]
  exact cut_rule hc hd dh a _ _ _ _

theorem density_cell (c : Cell) {f : ℝ → ℝ} (hf : Continuous f) (y q a : ℝ) :
    HasDerivAt (slab c (density c f y q))
      (slab c (fun t x => (c.q-q)*zed c y q t x*density c f y q t x) a +
        traceTerm c (density c f y q) a) a := by
  apply slab_deriv c (density_cont c hf y q) _ (density_deriv c f y q)
  have := c.hu
  unfold Function.uncurry density gauss zed val
  fun_prop

theorem inside_deriv (c : Cell) (f : ℝ → ℝ) (y q b t x : ℝ) :
    HasDerivAt (fun a => inside c f y q b a x) (changeInside c f y q b t x) t := by
  refine HasDerivAt.congr_deriv (((signal_deriv c t x).sub_const b).mul (density_deriv c f y q t x)) ?_
  unfold changeInside
  ring

theorem inside_cell (c : Cell) {f : ℝ → ℝ} (hf : Continuous f) (y q b a : ℝ) :
    HasDerivAt (slab c (inside c f y q b))
      (slab c (changeInside c f y q b) a + traceTerm c (inside c f y q b) a) a := by
  have := c.hu
  apply slab_deriv c _ _ (inside_deriv c f y q b)
  · unfold Function.uncurry inside density gauss zed val
    fun_prop
  · unfold Function.uncurry changeInside density gauss zed val
    fun_prop

end Wits.Gaussian.V13.Flow
end
end

/-! ### V14OuterLikelihood -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13 V13.Flow

theorem bell_positive (t : ℝ) : 0 < gauss t := mul_pos norm_pos (Real.exp_pos _)

theorem bell_mono {s t : ℝ} (hle : |s| ≤ |t|) : gauss t ≤ gauss s :=
  mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith [sq_le_sq.mpr hle])) norm_pos.le

variable {W : ℝ}

theorem radial_decrease {z b D₀ : ℝ} (hW : 0 ≤ W) (hz : z ≤ 2.3) (hD : 5.39 ≤ D₀) (hd : D₀ ≤ b) :
    gauss (b-z) ≤ gauss (D₀-z) ∧
    (b+W)*gauss (b-z) ≤ (D₀+W)*gauss (D₀-z) := by
  have he : 0 ≤ D₀-z := by linarith
  have hb : 0 ≤ b-z := by linarith
  refine ⟨bell_mono (by rw [abs_of_nonneg he,abs_of_nonneg hb];linarith),?_⟩
  let t := ((b-z)^2-(D₀-z)^2)/2
  have h₁ : b-D₀ ≤ t := by
    unfold t
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (show 0 ≤ b+D₀-2*z-2 by linarith)]
  have h₂ : gauss (D₀-z) = Real.exp t*gauss (b-z) := by
    unfold gauss;rw [mul_left_comm,←Real.exp_add]
    congr 2;unfold t;ring
  rw [h₂,←mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (bell_positive _).le
  have ht : b-D₀ ≤ Real.exp t-1 := by linarith [Real.add_one_le_exp t]
  nlinarith [mul_nonneg (show 0 ≤ D₀+W-1 by linarith)
    (show 0 ≤ Real.exp t-1 by linarith)]

theorem likelihood_lower {c z y u : ℝ} (hy : |y-c| ≤ z) (hu : |u-c| ≤ W) :
    gauss (z+W) ≤ gauss (y-u) := by
  apply bell_mono
  refine le_trans ?_ (le_abs_self _)
  rw [show y-u = (y-c)-(u-c) by ring]
  exact (abs_sub _ _).trans (add_le_add hy hu)

theorem likelihood_upper {c z y u D₀ : ℝ} (hy : |y-c| ≤ z) (hW : 0 ≤ W) (hz : z ≤ 2.3)
    (hD : 5.39 ≤ D₀) (hd : D₀ ≤ |u-c|) :
    gauss (y-u) ≤ gauss (D₀-z) ∧
    |u-c| *gauss (y-u) ≤ (D₀+W)*gauss (D₀-z) := by
  have hu : gauss (y-u) ≤ gauss (|u-c|-z) := by
    refine bell_mono ?_
    rw [abs_of_nonneg (show 0 ≤ |u-c|-z by linarith)]
    have he := abs_sub (y-c) (y-u)
    rw [show y-c-(y-u) = u-c by ring] at he
    linarith
  have hr := radial_decrease hW hz hD hd
  refine ⟨hu.trans hr.1,le_trans ?_ hr.2⟩
  exact mul_le_mul (by linarith) hu (bell_positive _).le (by linarith)


end Wits.Gaussian.V14.Outer
end
end

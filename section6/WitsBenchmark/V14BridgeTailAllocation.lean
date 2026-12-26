/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.Packets

@[expose] public section

/- The observation allocation inequality in Appendix E, before discretization.
   No price, grid or asymmetry assumptions. Lower bounds may discard
   observations, and lambda can strictly exceed group mass / share. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Allocation
open Packet
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000
variable {p H h T : ℝ → ℝ} {C L K α : ℝ} {O A : Set ℝ}
variable {μ : Measure ℝ} [IsProbabilityMeasure μ]

def lost (p H h : ℝ → ℝ) (y : ℝ) := p y*(h y-H y)^2
def charge (p H : ℝ → ℝ) (L v y : ℝ) :=
  φ v y*p y/(p y+L*φ v y)*(v-H y)^2
def price (O : Set ℝ) (p H : ℝ → ℝ) (L K x v : ℝ) :=
  K*(v-x)^2 + ∫ y in O, charge p H L v y

structure Model (p H h : ℝ → ℝ) : Prop where
  pos : ∀ y, 0 < p y
  integrable : Integrable (lost p H h)
  hm : Measurable h
  hi : ∀ v, Integrable (fun z => (v-h (v+z))^2) noise

theorem charge_lower (hp : ∀ y, 0 < p y) (hL : 0 < L) (v y : ℝ) :
    0 ≤ charge p H L v y := by
  exact mul_nonneg (div_nonneg (mul_nonneg (phi_pos v y).le (hp _).le)
    (add_nonneg (hp _).le (mul_nonneg hL.le (phi_pos v y).le))) (sq_nonneg _)

theorem quadratic (hp : ∀ y, 0 < p y) (hL : 0 < L) (v y : ℝ) :
    charge p H L v y ≤ (v-h y)^2*φ v y + L⁻¹*lost p H h y := by
  have ha := Packet.square (p y) (L*φ v y) (H y) v (h y) (hp y)
    (mul_pos hL (phi_pos v y)).le
  have hz := mul_nonneg (add_pos (hp y) (mul_pos hL (phi_pos v y))).le
    (sq_nonneg (h y-mean (p y) (L*φ v y) (H y) v))
  have hb : harm (p y) (L*φ v y)*(v-H y)^2 ≤ p y*(h y-H y)^2+L*φ v y*(v-h y)^2 :=
    le_trans (le_add_of_nonneg_right hz) ha.symm.le
  have he : harm (p y) (L*φ v y)*(v-H y)^2 = L*charge p H L v y := by
    unfold harm charge
    ring
  rw [he] at hb
  apply le_of_mul_le_mul_left _ hL
  rw [mul_add,←mul_assoc L L⁻¹,mul_inv_cancel₀ hL.ne',one_mul,lost]
  linarith only [hb]

theorem integrate {f g r : ℝ → ℝ} {d : ℝ} (hf : Integrable f) (hg : Integrable g)
    (hn : ∀ y, 0 ≤ f y) (hr : ∀ y, 0 ≤ r y) (hb : ∀ y, r y ≤ f y + d*g y) (O : Set ℝ) :
    (∫ y in O, r y) ≤ (∫ y, f y) + d*(∫ y in O, g y) := by
  have hu : (∫ y in O, r y) ≤ (∫ y in O, f y + d*g y) :=
    integral_mono_of_nonneg (.of_forall hr) ((hf.add (hg.const_mul d)).integrableOn)
      (.of_forall hb)
  have hc : IntegrableOn (fun y => d*g y) O := (hg.const_mul d).integrableOn
  rw [integral_add hf.integrableOn hc,integral_const_mul] at hu
  exact hu.trans (add_le_add (setIntegral_le_integral hf (.of_forall hn)) le_rfl)

theorem price_le (m : Model p H h) (hL : 0 < L) (v x K : ℝ) (O : Set ℝ) :
    price O p H L K x v ≤ row K (R h) x v + L⁻¹*(∫ y in O, lost p H h y) := by
  have hi := translated_int v m.hm (m.hi v)
  have hg := integrate (r:=charge p H L v) (d:=L⁻¹) hi m.integrable
    (fun y => mul_nonneg (sq_nonneg _) (gaussianPDFReal_nonneg ..))
    (charge_lower (H:=H) m.pos hL v) (quadratic (H:=H) (h:=h) m.pos hL v) O
  rw [←translated v m.hm] at hg
  unfold price row
  rw [add_assoc]
  exact add_le_add le_rfl hg

def sideCost (μ : Measure ℝ) (K : ℝ) (T h : ℝ → ℝ) (A : Set ℝ) :=
  ∫ x in A, row K (R h) x (T x) ∂μ
def debit (p H h : ℝ → ℝ) (O : Set ℝ) := ∫ y in O, lost p H h y

theorem debit_nn (m : Model p H h) (O : Set ℝ) : 0 ≤ debit p H h O :=
  integral_nonneg (fun y => mul_nonneg (m.pos y).le (sq_nonneg _))

theorem group (m : Model p H h) (ha : Admissible μ T h)
    (hL : 0 < L) (hm : μ.real A ≤ α*L)
    {f : ℝ → ℝ} (hi : IntegrableOn f A μ)
    (hl : ∀ᵐ x ∂μ.restrict A, f x ≤ price O p H L K x (T x)) :
    (∫ x in A, f x ∂μ) ≤ sideCost μ K T h A + α*debit p H h O := by
  let b := debit p H h O
  let g := fun x => row K (R h) x (T x)
  have hg : IntegrableOn g A μ := (row_int ha K).integrableOn
  have hu : (∫ x in A, f x ∂μ) ≤ ∫ x in A, g x + L⁻¹*b ∂μ := by
    apply integral_mono_ae hi (hg.add (integrable_const _))
    filter_upwards [hl] with x hx
    exact hx.trans (price_le m hL _ _ _ _)
  rw [integral_add hg (integrable_const _),setIntegral_const,smul_eq_mul,←mul_assoc] at hu
  have hx : μ.real A*L⁻¹ ≤ α := by rw [←div_eq_mul_inv, div_le_iff₀ hL]; exact hm
  exact hu.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hx (debit_nn m O)))

end Wits.Gaussian.V14.Allocation

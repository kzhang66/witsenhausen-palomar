/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterSlabs

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central


variable {A Q L c : ℝ}

theorem shifted_block (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hr : a-r ≤ L) (hx : r ≤ a+x) (hx' : x ≤ Q) :
    p.source.real (Ioc r (a+x)) / tail p (a+q) ≤ weight p A Q (-L) x := by
  rw [weight_eq p A Q (by linarith : -L ≤ x)]
  apply le_trans _ (block_mono hp ha hq hx')
  exact div_le_div_of_nonneg_right
    (measureReal_mono (Ioc_subset_Ioc_left (by linarith))) (tpos p _).le

theorem scaled_mass (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hr : a-r ≤ L) (hx : r ≤ a+q) :
    tail p r / tail p (a+q) ≤ tail p (A-L) / tail p (A+Q) := by
  have h := shifted_block hp ha hq hr (show r ≤ a+Q by linarith) le_rfl
  rw [weight,span p (by linarith : r ≤ a+Q),show A+ -L=A-L by ring,sub_div,sub_div,
    div_self (tpos p (A+Q)).ne'] at h
  have h₁ : tail p (a+Q) ≤ tail p (a+q) := measureReal_mono (Ioi_subset_Ioi (by linarith))
  linarith only [h, (div_le_one (tpos p (a+q))).mpr h₁]

theorem sum_bound (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q) (hQ : 0 ≤ Q)
    (hr : a-r ≤ L) (hx : r ≤ a) (hc : 0 ≤ c) (hi : Integrable f p.source)
    (h₀ : (∫ x in Iic r, f x ∂p.source) ≤ c * (0.001 * tail p r * bell y))
    (h₁ : ∀ x ∈ Ioc r a, f x ≤ c * bell y)
    (h₂ : (∫ x in Ioi a, f x ∂p.source)/tail p (a+q) ≤
      c * ∑ i ∈ Finset.range 23, slab p A Q y i) (hq' : 0 ≤ q) :
    (∫ x, f x ∂p.source)/tail p (a+q) ≤ c * envelope p A Q L y := by
  have hm := shifted_block hp ha hq hr (show r ≤ a+0 by linarith) hQ
  rw [add_zero] at hm
  have hb : 0 ≤ bell y := (phi_pos 0 y).le
  have h₃ : (∫ x in Ioc r a, f x ∂p.source)/tail p (a+q) ≤
      weight p A Q (-L) 0 * (c*bell y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hm (mul_nonneg hc hb))
    rw [div_mul_eq_mul_div,mass_const]
    exact div_le_div_of_nonneg_right
      (setIntegral_mono_on hi.integrableOn (integrable_const _) measurableSet_Ioc h₁)
        (tpos p _).le
  have h₄ := mul_le_mul_of_nonneg_right (scaled_mass hp ha hq hr (by linarith))
    (mul_nonneg hc (mul_nonneg (show (0:ℝ) ≤ 0.001 by norm_num) hb))
  have h₅ := div_le_div_of_nonneg_right h₀ (tpos p (a+q)).le
  have hu : Iic a = Iic r ∪ Ioc r a := by
    ext x
    simp only [mem_union,mem_Iic,mem_Ioc]
    constructor
    · exact fun hz => or_iff_not_imp_left.mpr fun hx' => ⟨lt_of_not_ge hx',hz⟩
    exact fun h => h.elim (fun hx' => hx'.trans hx) And.right
  have hd : Disjoint (Iic r) (Ioc r a) := disjoint_left.mpr fun _ h h' => not_lt.mpr h h'.1
  rw [← integral_add_compl (s:=Iic a) measurableSet_Iic hi,compl_Iic,hu,setIntegral_union
    hd measurableSet_Ioc hi.integrableOn hi.integrableOn,
    add_div,add_div,envelope_sum]
  simp only [div_eq_mul_inv] at h₂ h₃ h₄ h₅ ⊢
  linarith only [h₂,h₃,h₄,h₅]


end Wits.Gaussian.V14.Geo.OuterTrial

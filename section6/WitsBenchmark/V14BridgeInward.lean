/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Wits.GainMass
public import Wits.I94

@[expose] public section

/- A pointwise optimum near a switch cannot have high conditional cost
   unless there is enough cost throughout a three-unit inward interval.
   The constants are balanced for k=1/5. No branch or risk hypotheses. -/
open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference Central
set_option maxHeartbeats 1800000
set_option maxRecDepth 4600
variable {T : ℝ → ℝ} {x y z c a b : ℝ}

def val (T : ℝ → ℝ) (x : ℝ) := row (classical.k^2) (R (classical.fit T)) x (T x)
def F (T : ℝ → ℝ) (x : ℝ) := dens classical x * val T x
def window (c : ℝ) := Icc (c-3.01) (c+3.01)
def spent (T : ℝ → ℝ) (c : ℝ) := ∫ z in window c, F T z

theorem minimum (ht : T ∈ classical.canonical) (x : ℝ) :
    Opt (classical.k^2) (R (classical.fit T)) x (T x) := by
  obtain ⟨s,hs,rfl⟩ := classical.canonical_stream ht
  rw [(classical.in_canonical hs).2]
  exact (classical.signal_last s x).1

theorem pos (T : ℝ → ℝ) (x : ℝ) : 0 ≤ val T x :=
  add_nonneg (mul_nonneg classical.Kpos.le (sq_nonneg _)) (R_nn _ _)
theorem nn (T : ℝ → ℝ) (x : ℝ) : 0 ≤ F T x :=
  mul_nonneg (gaussianPDFReal_nonneg ..) (pos T x)
theorem spent_nn (T : ℝ → ℝ) (c : ℝ) : 0 ≤ spent T c := integral_nonneg (nn T)
theorem finite (ht : T ∈ classical.canonical) : Integrable (val T) classical.source :=
  row_int ht.1 _
theorem density_integral (ht : T ∈ classical.canonical) :
    Integrable (F T) ∧ (∫ x, F T x) = classical.optimum := by
  obtain ⟨hi,h⟩ := Gain.to_density (finite ht)
  refine ⟨hi,h.trans ?_⟩
  exact (J_row ht.1 _).symm.trans ht.2.1

theorem near_trial (ht : T ∈ classical.canonical) (x z : ℝ) :
    val T x ≤ 1.52 * val T z + 0.117*(z-x)^2 := by
  have hh := minimum ht x (T z)
  unfold val row at *
  rw [show classical.k^2 = 0.04 by norm_num [classical]] at hh ⊢
  linarith only [hh, R_nn (classical.fit T) (T z),
    sq_nonneg (13*(T z-z)-25*(z-x)),sq_nonneg (z-x)]

set_option backward.isDefEq.respectTransparency false in
theorem dens_in (hxz : |z| ≤ |x|) : dens classical x ≤ dens classical z := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) hxz 2
  rw [sq_abs,sq_abs] at hh
  unfold dens
  simp only [gaussianPDFReal_def,sub_zero]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right (neg_le_neg hh) (by positivity)

theorem integrate_square (hab : a ≤ b) (h : b=x ∧ a=x-3 ∨ a=x ∧ b=x+3) :
    (∫ z in Icc a b, (z-x)^2) = 9 := by
  have hd (z : ℝ) : HasDerivAt (fun t : ℝ => (t-x)^3/3) ((z-x)^2) z := by
    convert ((((hasDerivAt_id' z).sub_const x).pow 3).div_const 3) using 1
    ring
  have hc : Continuous (fun t : ℝ => (t-x)^2) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ => hd z)
      (hc.intervalIntegrable _ _)]
  rcases h with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;> rw [h₁,h₂] <;> ring

theorem one (ht : T ∈ classical.canonical)
    (h : b=x ∧ a=x-3 ∨ a=x ∧ b=x+3)
    (hw : Icc a b ⊆ window c) (hz : ∀ z ∈ Icc a b, |z| ≤ |x|) :
    F T x ≤ 1.52/3 * spent T c + 0.351*dens classical x := by
  have hab : a ≤ b := by rcases h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> linarith
  have hlen : b-a=3 := by rcases h with ⟨ha,hb⟩|⟨ha,hb⟩ <;> linarith
  have hi := (density_integral ht).1
  have hi₀ : IntegrableOn (fun _ => F T x) (Icc a b) :=
    continuous_const.continuousOn.integrableOn_Icc
  have hi₁ := (hi.const_mul (1.52:ℝ)).integrableOn (s:=Icc a b)
  have hi₂ : IntegrableOn (fun z : ℝ => 0.117 * dens classical x * (z-x)^2) (Icc a b) volume := (show Continuous (fun z : ℝ => 0.117 * dens classical x * (z-x)^2)
    by fun_prop).continuousOn.integrableOn_Icc (a:=a) (b:=b)
  have hu : (∫ _ in Icc a b, F T x) ≤
      ∫ z in Icc a b, 1.52*F T z + 0.117 * dens classical x * (z-x)^2 := by
    apply setIntegral_mono_on hi₀ (hi₁.add hi₂) measurableSet_Icc
    intro z hm
    have hx : 0 ≤ dens classical x := gaussianPDFReal_nonneg ..
    have hh := mul_le_mul_of_nonneg_left (near_trial ht x z) hx
    have hh' := mul_le_mul_of_nonneg_right (dens_in (hz z hm)) (pos T z)
    dsimp only [Pi.add_apply,F]
    linarith only [hh,hh']
  have hm : (∫ z in Icc a b, F T z) ≤ spent T c :=
    setIntegral_mono_set hi.integrableOn (.of_forall (nn T)) (.of_forall fun _ h₀ => hw h₀)
  rw [setIntegral_const,smul_eq_mul,Measure.real,Real.volume_Icc,hlen,
    ENNReal.toReal_ofReal (by norm_num),integral_add hi₁ hi₂,integral_const_mul,
    integral_const_mul,integrate_square hab h] at hu
  linarith only [hu,hm]

theorem from_window (ht : T ∈ classical.canonical) (hc : |x-c| ≤ 0.001) (hx : 3 ≤ |x|) :
    F T x ≤ 1.52/3 * spent T c + 0.351*dens classical x := by
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  rcases le_total 0 x with hs|hs
  · rw [abs_of_nonneg hs] at hx
    apply one ht (a:=x-3) (b:=x) (Or.inl ⟨rfl,rfl⟩)
    · intro z hz; exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
    intro z hz;rw [abs_of_nonneg hs];exact abs_le.mpr ⟨by linarith [hz.1],hz.2⟩
  rw [abs_of_nonpos hs] at hx
  apply one ht (a:=x) (b:=x+3) (Or.inr ⟨rfl,rfl⟩)
  · intro z hz; exact ⟨by linarith [hz.1],by linarith [hz.2]⟩
  intro z hz;rw [abs_of_nonpos hs];exact abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩

end Wits.Gaussian.V14.Inward

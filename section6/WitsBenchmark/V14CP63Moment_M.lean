/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14CP62Double

@[expose] public section

/-! ### V14CP63Moment -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 13000000
set_option maxRecDepth 60000
set_option Elab.async false
variable {p : Parameters} {T : ℝ → ℝ} {u z r a g K L q β D A Q M : ℝ}

theorem moment_formula (ht : Measurable T) (p : Parameters) (r u z g : ℝ) :
    Trace.U p.source (Iic r) T u z - prob p.source (Iic r) T u z*g =
      (∫ x in Iic r, term u z g (T x) ∂p.source)/tail p r := by
  rw [←left_equation (source_halves p r).1 ht,mass,ProbabilityTheory.cond,
    integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,compl_Iic]
  have h₁ : p.source.real (Iic r) ≠ 0 :=
    (ENNReal.toReal_pos (source_halves p r).1 (measure_ne_top _ _)).ne'
  have h₂ := (tpos p r).ne'
  unfold tail Measure.real at *
  field_simp

theorem moment_raw (ht : T ∈ p.canonical) (hprior : ∀ x ≤ a, T x ≤ a)
    (hupper : ∀ x < r, T x ≤ u-g) (ha : a ≤ r)
    (he : K ≤ u-g-a) (L : ℝ) :
    (K / φ 0 z) * (∫ x in Ioc (a-L) a, piece T r (u+z) x ∂p.source) ≤
      ∫ x in Iic r, term u z g (T x) ∂p.source := by
  have hh := (term_formula (μ:=p.source) ht.1.sig u z g).1
  have hn : ∀ᵐ x ∂p.source, x ≠ r := by rw [ae_iff];simp
  have hs : Ioc (a-L) a ⊆ Iic r := fun _ hx => hx.2.trans ha
  rw [←integral_const_mul]
  refine le_trans ?_ (setIntegral_mono_set hh.integrableOn ?_ (Eventually.of_forall hs))
  · apply setIntegral_mono_on ((piece_int ht.1.sig p r (u+z)).const_mul _).integrableOn
      hh.integrableOn measurableSet_Ioc
    intro x hx
    change K / φ 0 z * piece T r (u+z) x ≤ term u z g (T x)
    rw [piece,indicator_of_mem (hs hx),φ,φ,normalize,normalize,term]
    have h₀ := norm_pos.ne'
    have h₁ := Wpos z 0
    have h₂ : K ≤ u-g-T x := by linarith only [he,hprior x hx.2]
    have h₃ := mul_le_mul_of_nonneg_right h₂ (Wpos (u+z) (T x)).le
    calc
      _ = K * W (u+z) (T x) / W z 0 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right h₃ h₁.le
  · filter_upwards [ae_restrict_mem measurableSet_Iic,ae_restrict_of_ae hn] with x hx hne
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr (hupper x (lt_of_le_of_ne hx hne)))
      (Wpos _ _).le) (Wpos _ _).le

theorem incoming_mass (hp : p.σ=5) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hl : 0 ≤ L) (hm : M ≤ tail p (A-L)/tail p (A+Q)-tail p A/tail p (A+Q)) :
    M ≤ p.source.real (Ioc (a-L) a)/tail p (a+q) := by
  have hh := block_mono (L:=-L) (U:=0) hp ha hq (hQ.trans hq)
  simp only [←sub_eq_add_neg,add_zero] at hh
  apply le_trans _ hh
  rwa [span p (sub_le_self A hl),sub_div]

/-- A separate price credit for all signals in the incoming source interval. -/
theorem moment_credit (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hl : L ≤ a-r) (hw : WeightBand a L β) (ha : A ≤ a) (hq : Q ≤ q) (hQ : 0 ≤ Q)
    (hm : M ≤ tail p (A-L)/tail p (A+Q)-tail p A/tail p (A+Q)) (hM : 0 ≤ M)
    (hD : u-a ≤ D) (hz : 1 ≤ u-a+z)
    (hopt : Opt (p.k^2) (R (p.fit T)) (a+q) u)
    (hg : g ≤ u-leftSignal T (a+q)) (he : K ≤ u-g-a) (hK : 0 ≤ K) :
    K * baseOdds M (D+β) z ≤ Trace.U p.source (Iic (a+q)) T u z -
      prob p.source (Iic (a+q)) T u z * g := by
  have hh := integrated_tangent ht hp hk hi ho hl hw hz
  rw [show a+(u-a+z) = u+z by ring] at hh
  have hm' := incoming_mass hp ha hq hQ (band_data hw).1.le hm
  have hh' := moment_raw (z:=z) ht (frame_from ht hi ho).prior
    (switch_order (Saving.pair ht) hopt hg).1 (le_add_of_nonneg_right (hQ.trans hq)) he L
  rw [moment_formula ht.1.sig]
  refine le_trans ?_ (div_le_div_of_nonneg_right hh' (tpos p _).le)
  have h₁ : M*bell (z+(D+β)) ≤
      (∫ x in Ioc (a-L) a, piece T (a+q) (u+z) x ∂p.source)/tail p (a+q) := by
    refine (mul_le_mul_of_nonneg_left
      (bell_order (by linarith only [hz,(band_data hw).2.1])
        (show u-a+z+β ≤ z+(D+β) by linarith only [hD])) hM).trans ?_
    apply (mul_le_mul_of_nonneg_right hm' (positive_bell _).le).trans
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hh (tpos p _).le
  rw [←odds_identity] at h₁
  have h₂ := mul_le_mul_of_nonneg_left ((le_div_iff₀ (phi_pos 0 z)).mpr h₁) hK
  exact h₂.trans_eq (by ring)
end Wits.Gaussian.V14.Geo.OuterTrial
end
end

/-! ### V14CP63Ratio -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real Trace Packet Central Saving.Near
set_option maxHeartbeats 9000000
set_option maxRecDepth 42000
set_option Elab.async false
variable {p : Parameters} {A Q L d D z P U v δ : ℝ}

/-- Isolate a part of the lower odds using only the short prior interval.
Both inputs are normalized tail ratios on the original Gaussian law. -/
theorem reserve_mass (h : 11.476 ≤ tail p (A-L)/tail p (A+Q)-1)
    (h' : 1.59 ≤ tail p (A-L)/tail p (A+0)-1) :
    7.5 ≤ tail p (A-L)/tail p (A+Q)-tail p A/tail p (A+Q) := by
  rw [add_zero] at h'
  have h₁ := (le_div_iff₀ (tpos p (A+Q))).mp (le_sub_iff_add_le.mp h)
  have h₂ := (le_div_iff₀ (tpos p A)).mp (le_sub_iff_add_le.mp h')
  rw [←sub_div,le_div_iff₀ (tpos p (A+Q))]
  linarith only [h₁,h₂,tpos p (A+Q)]

theorem reserve_odds (hD : D ≤ 5.158) (hz : z ≤ 0) :
    baseOdds 11.476 (D+0.084) z / 2 ≤ baseOdds 7.5 (D+0.125) z := by
  let t := -(D+0.084)*(z+(D+0.084)/2)
  let b := -(D+0.125)*(z+(D+0.125)/2)
  have hh : 0.77 ≤ exp (b-t) := by
    apply le_trans _ (Real.add_one_le_exp _)
    unfold b t
    linarith only [hD,hz]
  have h₀ : 0.77*exp t ≤ exp b := by
    rw [Real.exp_sub] at hh
    exact (le_div_iff₀ (exp_pos _)).mp hh
  change 11.476*exp t / 2 ≤ 7.5*exp b
  linarith only [exp_pos t,h₀]

theorem reserve_posterior (hv : 0 ≤ v) (hc : v ≤ 11.476) (hp : v ≤ P)
    (hd : 4.025 ≤ d) (hδ : 0 ≤ δ) (hk : δ ≤ 0.486)
    (h : δ*(v/2) ≤ U-P*(d-δ)) :
    (d-δ/2)*(v/(1+v)) ≤ U/(1+P) := by
  have h₀ : 0 ≤ d-δ-δ*v/2 := by
    linarith only [hd,hk,mul_le_mul_of_nonneg_left hc hδ]
  have hp' := hv.trans hp
  rw [←mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_nonneg (sub_nonneg.mpr hp) h₀,
    mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 1+v)]

end Wits.Gaussian.V14.Geo.OuterTrial
end
end

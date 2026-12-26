/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14BridgeJointLocalForm

@[expose] public section

/-! ### V14BridgeJointCharges -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
set_option maxRecDepth 22000
set_option maxHeartbeats 8600000
variable {T h : ℝ → ℝ} {θ x : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open Central

theorem immobile (hm : Moved c (refcut θ)) :
    moves θ c 0 = 0 ∧ moves θ c 7 = 0 ∧ moves θ c 13 = 0 := by
  have hb (i : Fin 14) (h : displacement i = 0) : moves θ c i = 0 := by
    apply abs_nonpos_iff.mp
    apply le_trans (hm.2.2 i)
    rw [Outer.Rows.coord,h]
    norm_num
  exact ⟨hb 0 rfl,hb 7 rfl,hb 13 rfl⟩

theorem free_list : ∀ i : Fin 14, i = 0 ∨ i = 7 ∨ i = 13 ∨ ∃ j, free j = i := by
  decide +kernel

theorem same_extreme : ∀ j, extreme j = true ↔ free j = 1 ∨ free j = 12 := by
  decide +kernel

theorem part_squared (c : Fin 14 → ℝ) (θ : ℝ) (s : Bool) :
    part classical θ c s ^ 2 =
      ∑ j : Fin 11, if extreme j = s then
      dens classical (refcut θ (free j)) * (diffcut c θ j)^2 else 0 := by
  unfold part
  apply Real.sq_sqrt
  apply Finset.sum_nonneg
  intro j _
  split
  · exact mul_nonneg (gaussianPDFReal_nonneg ..) (sq_nonneg _)
  exact le_rfl

theorem payments (hm : Moved c (refcut θ)) :
    ∑ j, Reach.charge θ (moves θ c) j =
      0.017*part classical θ c false ^ 2 + 0.060*part classical θ c true ^ 2 := by
  have hi : ∀ i j, free i = free j → i = j := by decide +kernel
  obtain ⟨h₀,h₇,h₁⟩ := immobile hm
  have he : ∑ j, Reach.charge θ (moves θ c) j =
      ∑ k : Fin 11, Reach.charge θ (moves θ c) (free k) := by
    rw [←Finset.sum_image (f:=Reach.charge θ (moves θ c)) (s:=Finset.univ)
      (fun i _ j _ h => hi i j h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ ha
    rcases free_list i with rfl|rfl|rfl|⟨k,rfl⟩
    · simp [Reach.charge,h₀]
    · simp [Reach.charge,h₇]
    · simp [Reach.charge,h₁]
    exact (ha (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
  rw [he,part_squared,part_squared,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp only [Reach.charge, weight, ←same_extreme, diffcut, moves, cuts_eq]
  cases h : extreme i <;> simp [h, mul_assoc]

theorem total_eq (hm : Moved c (refcut θ)) (w : ℝ) :
    benchmark-classical.optimum+1e-7*(θ-pinned)^2 + (∑ j, Reach.charge θ (moves θ c) j) + 0.007*w^2 =
      benchmark-classical.optimum+total classical θ c w := by
  rw [payments hm,total,Switches.energy]
  change _ = benchmark-classical.optimum+(1e-7*(θ-pinned)^2+_)
  ring

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/-! ### V14BridgeJointInterior -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
set_option maxRecDepth 22000
set_option maxHeartbeats 8600000
variable {T h : ℝ → ℝ} {θ x : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

/-- Regularity is only needed separately on the seven middle intervals. -/
def Middle (T : ℝ → ℝ) (c : Fin 14 → ℝ) :=
  ∀ i : Fin 13, 3 ≤ i.val → i.val ≤ 9 → slope T (c i.castSucc) (c i.succ)

theorem transfer {a b : ℝ} (hf : Outer.Branch h a b) (he : EqOn T h (Ioo a b)) :
    slope T a b := by
  intro x hx
  have hh : T =ᶠ[𝓝 x] h := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy using he hy
  obtain ⟨hd,hd₀,hd₁⟩ := hf.derivs x hx
  exact ⟨(hd.hasDerivAt.congr_of_eventuallyEq hh).differentiableAt,
      by rw [hh.deriv_eq,abs_of_nonneg hd₀];exact hd₁⟩

theorem turn {a b : ℝ} (hf : slope (flipLaw T) (-b) (-a)) : slope T a b := by
  intro x hx
  obtain ⟨hd,he⟩ := hf (-x) ⟨neg_lt_neg hx.2,neg_lt_neg hx.1⟩
  have ha : HasDerivAt T (deriv (flipLaw T) (-x)) x := by
    have hh : HasDerivAt (fun t => -flipLaw T (-t)) (-(deriv (flipLaw T) (-x) * (-1))) x :=
      (hd.hasDerivAt.comp x (hasDerivAt_id' x).neg).neg
    simpa only [flipLaw,neg_neg,mul_neg_one] using hh
  exact ⟨ha.differentiableAt,by rw [ha.deriv];exact he⟩

theorem slopes (b : Region classical T h θ benchmark c u) (hm : Middle T c) :
    Slopes T θ (moves θ c) := by
  intro i hi'
  rw [lo,hi,reroute]
  have hl := b.side false
  have hr := b.side true
  have hcase : i = 1 ∨ i = 2 ∨ i = 10 ∨ i = 11 ∨ (3 ≤ i.val ∧ i.val ≤ 9) := by
    unfold Inner at hi'
    omega
  rcases hcase with rfl|rfl|rfl|rfl|hm'
  · exact turn (transfer hl.outward hl.full)
  · exact turn (transfer hl.inward hl.keep)
  · exact transfer hr.inward hr.keep
  · exact transfer hr.outward hr.full
  exact hm i hm'.1 hm'.2

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/-! ### V14BridgeJointRays -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
set_option maxRecDepth 22000
set_option maxHeartbeats 8600000
variable {T h : ℝ → ℝ} {θ x : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
open Outer.Debit.Region

/-- The first stopped comparison, followed by the terminal dichotomy,
    supplies the two ray hypotheses without a later-phase estimate. -/
theorem seeds (b : Region classical T h θ benchmark c u)
    (g : gramBound classical T θ c 47) (s : Bool) :
    Seed (orient s T) (position s c) (u s) := by
  have ht := (b.terminal s).1
  have hd := (b.terminal s).2.1.le
  have hf := (b.first_comparison g).2.2.2 s
  constructor
  · intro y hy
    rcases ht.dichotomy b.cost hd ⟨hy.1,hy.2.le⟩ with h₁|h₂
    · exact sub_nonneg.mp h₁.1
    linarith only [h₂.1]
  · intro y hy
    have he := ht.near y ⟨hy.1,by linarith only [hy.2]⟩
    linarith only [he,hy.2]
  · intro y hy
    rcases ht.dichotomy b.cost hd ⟨hy.1,hy.2.le⟩ with h₁|h₂
    · exact Or.inl (by linarith only [h₁.2])
    exact Or.inr (by linarith only [h₂.1])
  intro y hy
  have he := hf.2.2.2 y ⟨hy.1,hy.2.le⟩
  linarith only [he.2]

theorem endpoints (b : Region classical T h θ benchmark c u)
    (g : gramBound classical T θ c 47) :
    Seed (Remote.flipLaw T) (-(hi θ (moves θ c) 0)) (u false) ∧
    Seed T (lo θ (moves θ c) 12) (u true) := by
  rw [hi,lo,reroute]
  exact ⟨seeds b g false,seeds b g true⟩

end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

/-! ### V14BridgeWideLaw -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Link Parameters
set_option maxRecDepth 21000
set_option maxHeartbeats 8800000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}

def nominal13 (θ : ℝ) := Outer.Debit.anchorSignal θ (refcut θ)

theorem nominal_cuts (θ : ℝ) : Moved (refcut θ) (refcut θ) := by
  rw [cuts_eq]
  refine ⟨(anchored_switches θ).1,(anchored_switches θ).2.1,fun i => ?_⟩
  rw [sub_self,abs_zero,Outer.Rows.coord]
  have hn : ∀ i, 0 ≤ Outer.Rows.Thirteen.displacement i := by decide +kernel
  exact div_nonneg (by exact_mod_cast hn i) (by norm_num)

theorem nominal_valid (ht : |θ-pinned| ≤ 0.003) :
    Cuts (refcut θ) :=
  (Outer.Local13.family (small_argument ht)).cuts (refcut θ) (nominal_cuts θ)

theorem nominal_interval (ht : |θ-pinned| ≤ 0.003) (i : Fin 13) :
    displaced θ 0 i.castSucc < displaced θ 0 i.succ := by
  have he : 6.58 < refcut θ i.succ - refcut θ i.castSucc :=
    Outer.Local13.nominal_width (small_argument ht) i
  rw [cuts_eq] at he
  simp only [displaced,Pi.zero_apply,add_zero]
  linarith only [he]

theorem same_nominal (ht : |θ-pinned| ≤ 0.003) (i : Fin 13)
    (hx : x ∈ Ioo (displaced θ 0 i.castSucc) (displaced θ 0 i.succ)) :
    nominal13 θ x = onPath θ 0 (nominal13 θ) 0 i x := by
  have hi : x ∈ Ioc (refcut θ i.castSucc) (refcut θ i.succ) := by
    rw [cuts_eq]
    simp only [displaced,Pi.zero_apply,add_zero] at hx
    exact ⟨hx.1,hx.2.le⟩
  have hz : moves θ (refcut θ) = 0 := by funext j; simp [moves]
  change Outer.Debit.anchorSignal θ (refcut θ) x = _
  rw [Outer.Debit.anchorSignal,piecewise_eq (nominal_valid ht) hi,local_eq,shifts,hz]
  simp only [onPath,zero_mul,add_zero,raised]

theorem represents_nominal (ht : |θ-pinned| ≤ 0.003) :
    Link.represents θ 0 (onPath θ 0 (nominal13 θ) 0) (nominal13 θ) := by
  intro f hf
  rw [←Link.restricted,←Link.whole_rule (Link.endpoint_pair (v:=0) θ rfl rfl) hf]
  unfold whole
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp := nominal_interval ht i
  rw [intervalIntegral.integral_of_le hp.le,intervalIntegral.integral_of_le hp.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  dsimp only
  rw [same_nominal ht i hx]

theorem normalize (F : ℝ → ℝ) :
    Link.mass * J Rule.coreLaw 0.04 F (Gaussian.post (Rule.coreLaw.map F)) =
      Outer.fittedJ (classical.source.restrict Rule.coreD) 0.04 F := by
  let a := (classical.source Rule.coreD)⁻¹
  have hn : a.toReal ≠ 0 := by
    unfold a;rw [ENNReal.toReal_inv]
    exact inv_ne_zero Link.positive_mass.ne'
  have hz : Gaussian.post (Rule.coreLaw.map F) =
      Gaussian.post ((classical.source.restrict Rule.coreD).map F) := by
    change Gaussian.post ((a • classical.source.restrict Rule.coreD).map F) = _
    have h0 : a ≠ 0 := fun h => hn (by rw [h];rfl)
    by_cases hF : AEMeasurable F (classical.source.restrict Rule.coreD)
    swap
    · have h1 : ¬AEMeasurable F (a • classical.source.restrict Rule.coreD) := fun h => hF ((aemeasurable_smul_measure_iff h0).mp h)
      by_cases hr : classical.source.restrict Rule.coreD = 0
      · rw [hr,smul_zero]
      rw [Measure.map_of_not_aemeasurable_of_ne_zero hF hr,
        Measure.map_of_not_aemeasurable_of_ne_zero h1 (by simp [h0,hr])]
    funext y
    rw [Measure.map_smul _ hF, Gaussian.post, Gaussian.post, Gaussian.M, Gaussian.M,
      Gaussian.Z, Gaussian.Z, integral_smul_measure, integral_smul_measure,
      smul_eq_mul,smul_eq_mul,mul_div_mul_left _ _ hn]
  rw [hz, Rule.coreLaw,ProbabilityTheory.cond,normalized_cost,ENNReal.toReal_inv,
    ←mul_assoc,show Link.mass = (classical.source Rule.coreD).toReal from rfl,
    mul_inv_cancel₀ (show (classical.source Rule.coreD).toReal ≠ 0 from Link.positive_mass.ne'),one_mul]
  rfl

theorem nominal_admissible (θ : ℝ) :
    Admissible classical.source (nominal13 θ) (Gaussian.post (Rule.coreLaw.map (nominal13 θ))) ∧
    Admissible Rule.coreLaw (nominal13 θ) (Gaussian.post (Rule.coreLaw.map (nominal13 θ))) := by
  haveI := Rule.core_prob
  have hm : Measurable (nominal13 θ) := trial_measurable .. 
  haveI := (Measure.isProbabilityMeasure_map_iff (μ:=Rule.coreLaw) hm.aemeasurable).mpr inferInstance
  have ha : Integrable (fun x => nominal13 θ x ^ 2) classical.source :=
    (anchor_lp classical θ (refcut θ)).integrable_sq
  have hh := Packet.cond_integrable Rule.core_pos ha
  have hr : Integrable (fun u : ℝ => u^2) (Rule.coreLaw.map (nominal13 θ)) :=
    (integrable_map_measure (measurable_id.pow_const 2).aestronglyMeasurable hm.aemeasurable).mpr hh
  exact ⟨Packet.moment_policy classical.source_moment.1 hm ha (post_cont _)
    (Real.sqrt_nonneg _) (post_growth hr), Packet.moment_policy Rule.core_moment hm hh
      (post_cont _) (Real.sqrt_nonneg _) (post_growth hr)⟩

/-- The normalized variational cost and the cost used in both stopping
    comparisons describe exactly the same experiment throughout the panel. -/
theorem row_eq (ht : |θ-pinned| ≤ 0.003) : rowValue classical θ = phaseCost θ := by
  rw [←Link.phase_stationary,←join_cost θ 0 (nominal13 θ),
    Link.physical_cost (represents_nominal ht) (nominal_admissible θ).1 (nominal_admissible θ).2,
    normalize]
  rfl
end Wits.Gaussian.V14.Inward.Reach.Joint
end
end

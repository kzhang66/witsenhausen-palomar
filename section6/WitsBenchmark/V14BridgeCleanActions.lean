/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeActionIntegral
public import WitsBenchmark.V14BridgeAllRepresentatives

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central Remote
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
variable {T : ℝ → ℝ} {x : ℝ} {d : Fin 12 → ℝ} {i : Fin 12}


theorem first_rms (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    rms classical.source (firstError T) < 1.29e-4 := by
  have hi : MemLp I94 2 classical.source :=
    (memLp_two_iff_integrable_sq reference_meas.aestronglyMeasurable).mpr
      (signal_moment classical.source_moment.1 (reference_feasible classical)).1
  have hj : MemLp T 2 classical.source :=
    (memLp_two_iff_integrable_sq ht.1.sig.aestronglyMeasurable).mpr
      (signal_moment classical.source_moment.1 ht.1).1
  have hk : Integrable (fun x => (firstError T x)^2) classical.source :=
    (memLp_two_iff_integrable_sq (hi.sub hj).aestronglyMeasurable).mp (hi.sub hj)

  have hm := integrate_action ht hd hoff hk (a:=1) (b:=50) (by norm_num) (by norm_num)
    (fun x _ hx => by rw [charge_on hx];exact first_by_rows T x) (fun _ _ _ => by simp)
  have he := masked_integral outside_meas (first_tail ht)
  unfold rms
  apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1.29e-4)).mpr
  rw [← integral_add_compl outside_meas hk]
  exact (add_le_add he hm).trans_lt (by norm_num)


theorem movement (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    Bound Reference.law (ClassicalBounds.compare T (classical.fit T)) 1.315e-4 := by
  let g := ClassicalBounds.compare T (classical.fit T)
  have hm : Measurable g := by
    have hg := ht.1.recv
    have hs := ht.1.sig
    have hr := reference_meas
    unfold g ClassicalBounds.compare executed;fun_prop
  have hi : Integrable (fun w => (g w)^2) Reference.law :=
    second_moment ht (feasible_cross ht)

  let f := pair T
  have hf : Integrable f classical.source := hi.integral_prod_left
  have hc := integrate_action ht hd hoff hf (a:=2400^2) (b:=52) (by norm_num) (by norm_num)
    (fun x _ hx => by rw [charge_on hx];exact second_by_rows ht x)
    (fun _ hx _ => motion_clean ht hx)
  have he : (∫ x in outside, f x ∂classical.source) ≤ (2.41e-9)^2 := by
    rw [show (∫ x in outside, f x ∂classical.source) =
      (∫ w in pairs, (g w)^2 ∂Reference.law) from (by_source hi).symm]
    exact masked_integral (show MeasurableSet pairs from measurable_fst outside_meas) (moving_tail ht)
  refine ⟨hm,hi,?_⟩
  rw [Reference.law,integral_prod _ hi]
  change (∫ x, f x ∂classical.source) ≤ _
  rw [← integral_add_compl outside_meas hf]
  exact (add_le_add he hc).trans (by norm_num)


/-- No assumptions on the values of either signal or the two posterior risks
    on the mismatched strips. The comparison outside the strips is explicit. -/
theorem actions_from_clean (ht : T ∈ classical.canonical) (hd : narrow d) (hoff : clean T d) :
    conclusion T := by
  obtain ⟨h1,h2⟩ := obs_small ht hd hoff
  have h := (movement ht hd hoff).add h1 (by norm_num) (by norm_num)
  have he : (fun w => ClassicalBounds.compare T (classical.fit T) w + obsDiff (classical.fit T) w) =
      secondError T (classical.fit T) := by
    funext w; unfold secondError ClassicalBounds.compare obsDiff;ring
  rw [he] at h
  obtain ⟨_,hc,hc'⟩ := loss_total ht hd hoff
  rw [hc] at hc'
  exact ⟨first_rms ht hd hoff,(h.rms_le (by norm_num)).trans_lt (by norm_num),h2,hc'⟩

/-- A hypothesis of the next theorem. -/
def clean_windows :=
  ∀ U ∈ classical.canonical, ∃ T ∈ classical.canonical,
    (U =ᵐ[classical.source] T ∨ U =ᵐ[classical.source] flipLaw T) ∧
    ∃ d, narrow d ∧ clean T d

theorem every_signal {S h : ℝ → ℝ} (hc : clean_windows)
    (hs : Admissible classical.source S h) (hp : classical.cost S h = classical.optimum) :
    conclusion S := by
  apply Orient.lift_optimal _ hs hp
  intro U hu
  obtain ⟨T,ht,hU,d,hd,hoff⟩ := hc U hu
  exact ⟨T,ht,hU,actions_from_clean ht hd hoff⟩

end Wits.Gaussian.V14.Inward

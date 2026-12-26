/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeJointTrim

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint
open Remote Reference V13.FixedPath Outer Outer.Debit Outer.Rows.Thirteen
open Parameters
set_option maxRecDepth 26000
set_option maxHeartbeats 7600000
variable {T h : ℝ → ℝ} {θ x y : ℝ} {v : Fin 14 → ℝ} {c : Fin 14 → ℝ} {u : Bool → ℝ}
namespace Match
theorem interior_id (hm : Moved c (refcut θ)) :
    Arc.interior (moves θ c) = moves θ c := by
  obtain ⟨h₀,_,h₁⟩ := immobile hm
  funext j
  rw [Arc.interior]
  split
  next h' => rcases h' with rfl|rfl;exact h₀.symm;exact h₁.symm
  rfl

theorem speed (hm : Moved c (refcut θ)) :
    Arc.Vcost θ (Arc.interior (moves θ c)) = V classical θ c := by
  have hi : ∀ i j, free i = free j → i = j := by decide +kernel
  have hj : ∀ i j, Arc.rank i = Arc.rank j → i = j := by decide +kernel
  have hk : ∀ i : Fin 14, i = 0 ∨ i = 13 ∨ ∃ j, Arc.rank j = i := by decide +kernel
  obtain ⟨h₀,h₇,h₁⟩ := immobile hm
  rw [interior_id hm,Arc.Vcost,V,part_squared,part_squared,same_cut,←cuts_eq]
  congr 1
  let f := fun i => Central.dens classical (refcut θ i) * (moves θ c i)^2
  have hq : ∑ j, f (Arc.rank j) = ∑ i, f i := by
    rw [←Finset.sum_image (f:=f) (s:=Finset.univ) (fun i _ j _ h => hj i j h)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ ha
    rcases hk i with rfl|rfl|⟨j,rfl⟩
    · simp [f,h₀]
    · simp [f,h₁]
    exact (ha (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
  have hu : ∑ i, f i = ∑ j, f (free j) := by
    rw [←Finset.sum_image (f:=f) (s:=Finset.univ) (fun i _ j _ h => hi i j h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro i _ ha
    rcases free_list i with rfl|rfl|rfl|⟨j,rfl⟩
    · simp [f,h₀]
    · simp [f,h₇]
    · simp [f,h₁]
    exact (ha (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
  refine (hq.trans hu).trans ?_
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  cases hn : extreme j <;> simp [f,moves,diffcut]

theorem same_error (hm : Moved c (refcut θ)) (hθ : |θ-pinned| ≤ 0.00026)
    (hx : x ∈ Ioc (-49.4:ℝ) 49.4) :
    Arc.raised θ (Arc.interior (moves θ c)) (Arc.label θ (moves θ c) x) x =
      anchorSignal θ c x := by
  have hl : c 0 < x := by rw [hm.1];exact hx.1
  have hr : x ≤ c ⟨12+1, by decide⟩ := by
    change x ≤ c 13
    rw [hm.2.1];exact hx.2
  let k := Arc.indexUpTo c 12 (by decide) x
  have hcell : x ∈ Ioc (c k.castSucc) (c k.succ) :=
    ⟨index_strict c 12 (by decide) hl,(Arc.index_mem c 12 (by decide) hl.le hr).2⟩
  have hc : Cuts c :=
    (Outer.Local13.family (small_argument (hθ.trans (by norm_num)))).cuts c hm
  rw [same_profile,Arc.label,interior_id hm,same_displaced,reroute,anchorSignal,
      piecewise_eq hc hcell,local_eq,shifts]
  rfl

theorem error (hm : Moved c (refcut θ)) (hθ : |θ-pinned| ≤ 0.00026) (T : ℝ → ℝ) :
    Arc.Wcost T θ (Arc.interior (moves θ c)) (Arc.label θ (moves θ c)) =
      Outer.Debit.norm classical 49.4 (anchorSignal θ c) T := by
  letI : NullSingletonClass classical.source := ⟨fun z =>
    gaussianReal_absolutelyContinuous 0 classical.Vpos (measure_singleton z)⟩
  rw [Arc.Wcost,rms,Outer.Debit.norm,←integral_indicator measurableSet_Icc]
  congr 1
  apply integral_congr_ae
  have hn : ∀ᵐ x ∂classical.source, x ≠ -49.4 := by rw [ae_iff];simp
  filter_upwards [hn] with x he
  by_cases hx : x ∈ Icc (-49.4:ℝ) 49.4
  · have hx' : x ∈ Ioc (-49.4:ℝ) 49.4 := ⟨lt_of_le_of_ne hx.1 (Ne.symm he),hx.2⟩
    simp only [Arc.residualD,core_mid,Rule.coreD,indicator_of_mem hx,same_error hm hθ hx']
  simp only [Arc.residualD,core_mid,Rule.coreD,indicator_of_notMem hx]
  norm_num
end Match
end Wits.Gaussian.V14.Inward.Reach.Joint

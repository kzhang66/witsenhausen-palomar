/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeCoreLocation
public import WitsBenchmark.V14BridgeCoreWindowSplit

@[expose] public section

open Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach
open Reference V13.FixedPath
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
variable {θ z x : ℝ} {v : Fin 14 → ℝ} {i : Fin 13}

def smallTerms (i : Fin 13) := ∑ k : Fin 9, absRow (coeffRow i k.succ.succ)

theorem tips : ∀ i : Fin 13, i=0 ∨ i=12 →
    135*(arcScale:ℤ) ≤ 1000*central (coeffRow i 1) ∧
    V13.FixedPath.movement (coeffRow i 1)*1000 ≤ 11*arcScale ∧
    smallTerms i*400 ≤ arcScale := by decide +kernel

theorem tip_coeff (g : Box θ v) (hi' : i=0 ∨ i=12) :
    0.134 ≤ arcSeries (coeffRow i 1) (phaseVar θ) := by
  have hd := arc_drift _ (normalized_phase g.small) (tips i hi').2.1
  rw [series_zero] at hd
  have hc : 135*(arcScale:ℝ) ≤ 1000*(central (coeffRow i 1):ℝ) := by
    exact_mod_cast (tips i hi').1
  have hh : 0.135 ≤ (central (coeffRow i 1):ℝ)/arcScale := by
    rw [le_div_iff₀ arith_scale]
    linarith only [hc]
  linarith only [hh,(abs_le.mp hd).1]

theorem tip_remainder (g : Box θ v) (hi' : i=0 ∨ i=12) (hz : |z| ≤ 1.001) :
    |cellSeries θ i z-phaseCenter θ i-arcSeries (coeffRow i 1) (phaseVar θ)*z| ≤ 0.003 := by
  have hs : |phaseVar θ| ≤ 1 := (normalized_phase g.small).trans (by norm_num)
  have hp := arith_scale
  have hb : (smallTerms i:ℝ)*400 ≤ arcScale := by exact_mod_cast (tips i hi').2.2
  have hh : (smallTerms i:ℝ)/arcScale*1.2 ≤ 0.003 := by
    rw [div_mul_eq_mul_div,div_le_iff₀ hp]
    linarith only [hb]
  rw [V13.FixedPath.residual,Fin.sum_univ_succ]
  change |arcSeries (coeffRow i 1) (phaseVar θ)*z + _ - _| ≤ _
  rw [add_sub_cancel_left]
  refine le_trans ?_ hh
  rw [smallTerms,Nat.cast_sum,Finset.sum_div,Finset.sum_mul]
  refine le_trans (by simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun k : Fin 9 => arcSeries (coeffRow i k.succ.succ) (phaseVar θ)*cheb k.succ.succ.val z)) ?_
  refine Finset.sum_le_sum fun k _ => ?_
  rw [abs_mul]
  exact mul_le_mul (real_coeff _ hs) (extended_range hz _ (by omega))
    (abs_nonneg _) (div_nonneg (Nat.cast_nonneg _) hp.le)

theorem tip_centers (g : Box θ v) :
    phaseCenter θ 0 ∈ Icc (-44.726:ℝ) (-44.725) ∧
    phaseCenter θ 12 ∈ Icc (44.725:ℝ) 44.726 := by
  have h := center_drift g.small 0
  have k := center_drift g.small 12
  rw [centerRef,show centerN 0 = 4219865245248359439200 by decide +kernel] at h
  rw [centerRef,show centerN 12 = 75780134754751853474400 by decide +kernel] at k
  norm_num [arcScale,abs_le] at h k
  constructor <;> constructor <;> linarith

theorem tip_right (g : Box θ v) (hx : x ∈ Icc (40.38:ℝ) 40.83) :
    x ∈ Ioo (lo θ v 12) (hi θ v 12) ∧ raised θ v 12 x ∈ Icc 44.55 44.64 := by
  have he := (Link.endpoint_pair θ g.first g.last).2
  have hh : x ∈ Ioo (lo θ v 12) (hi θ v 12) := by
    exact ⟨by linarith only [hx.1,g.endpoints.2.2],lt_of_lt_of_eq (by linarith only [hx.2]) he.symm⟩
  have ha : |localZ θ 12 x| ≤ 1.001 :=
    (extension_size g.small g.smallV ⟨hh.1.le,hh.2.le⟩).trans (by norm_num)
  have hl : 6.58 < phaseLength θ 12 := (lengths g.small 12).1
  have hz : localZ θ 12 x ≤ -0.84 := by
    have h := g.endpoints.2.1
    change 40.36966 ≤ phaseCut θ 12 + v 12 at h
    rw [localZ,sub_le_iff_le_add,div_le_iff₀ (by linarith only [hl])]
    change 2*(x-phaseCut θ 12) ≤ _
    linarith only [h,(abs_le.mp (g.shift 12)).2,hx.2,hl]
  have h₁ := tip_coeff (i:=12) g (Or.inr rfl)
  have h₂ := tip_remainder g (Or.inr rfl) ha
  have h₃ := lift_size g.smallV 12
  have h₄ := profile_deviation g.small ha 12
  have h₅ := (tip_centers g).2
  refine ⟨hh,?_⟩
  rw [raised,realSignal]
  constructor
  · linarith only [(abs_le.mp h₄).1,(abs_le.mp h₃).1,h₅.1]
  · linarith only [(abs_le.mp h₂).2,(abs_le.mp h₃).2,h₅.2,hz,
      mul_le_mul_of_nonpos_right h₁ (hz.trans (by norm_num))]

theorem tip_left (g : Box θ v) (hx : x ∈ Icc (-40.83:ℝ) (-40.38)) :
    x ∈ Ioo (lo θ v 0) (hi θ v 0) ∧ -raised θ v 0 x ∈ Icc 44.55 44.64 := by
  have he := (Link.endpoint_pair θ g.first g.last).1
  have hh : x ∈ Ioo (lo θ v 0) (hi θ v 0) := by
    exact ⟨lt_of_eq_of_lt he (by linarith only [hx.1]),by linarith only [hx.2,g.endpoints.1.2]⟩
  have ha : |localZ θ 0 x| ≤ 1.001 :=
    (extension_size g.small g.smallV ⟨hh.1.le,hh.2.le⟩).trans (by norm_num)
  have hl : 6.58 < phaseLength θ 0 := (lengths g.small 0).1
  have hz : 0.84 ≤ localZ θ 0 x := by
    have h := g.endpoints.1.1
    change 40.36966 ≤ -(phaseCut θ 1 + v 1) at h
    rw [localZ,le_sub_iff_add_le,le_div_iff₀ (by linarith only [hl])]
    have hd : phaseLength θ 0 = phaseCut θ 1 - phaseCut θ 0 := rfl
    change _ ≤ 2*(x-phaseCut θ 0)
    linarith only [h,(abs_le.mp (g.shift 1)).1,hx.1,hl,hd]
  have h₁ := tip_coeff (i:=0) g (Or.inl rfl)
  have h₂ := tip_remainder g (Or.inl rfl) ha
  have h₃ := lift_size g.smallV 0
  have h₄ := profile_deviation g.small ha 0
  have h₅ := (tip_centers g).1
  refine ⟨hh,?_⟩
  rw [raised,realSignal]
  constructor
  · linarith only [(abs_le.mp h₄).2,(abs_le.mp h₃).2,h₅.2]
  · linarith only [(abs_le.mp h₂).1,(abs_le.mp h₃).1,h₅.1,hz,
      mul_le_mul_of_nonneg_right h₁ (le_trans (by norm_num) hz)]

end Wits.Gaussian.V14.Inward.Reach

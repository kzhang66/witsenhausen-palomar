/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferNominal
public import WitsBenchmark.V14InlineTransferOff_T
public import WitsBenchmark.V14InlineTransferXLift

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Outer Local13 Debit Rows Rows.Thirteen Central
namespace LiftCost

def M (k : Fin 4) : ℝ := if k = 0 ∨ k = 3 then 3.378e-16 else 8.05e-11
def region (c : Fin 14 → ℝ) (k : Fin 4) :=
  Ioc (c (row k).castSucc) (c (row k).succ)
def law (c : Fin 14 → ℝ) (k : Fin 4) := ProbabilityTheory.cond classical.source (region c k)
variable {c : Fin 14 → ℝ} {θ w b : ℝ}

theorem M_pos (k : Fin 4) : 0 < M k := by unfold M;split <;> norm_num

theorem free_floor (j : Fin 11) : 0 < dens classical (refcut θ (free j)) :=
  gaussianPDFReal_pos _ _ _ classical.Vpos

theorem starts (hθ : |θ-phase| ≤ 3.45e-8)
    (hr : Fine.size (V classical θ c) w ≤ Fine.rad b) (hb : 0 ≤ b) (d : Bool) :
    |c (cutIndex 4 d)| ∈ Icc (31.9720:ℝ) 31.9722 ∧
    |c (cutIndex 5 d)| ∈ Icc (40.3696:ℝ) 40.3738 := by
  have hw : Fine.size (V classical θ c) w ≤ Fine.rad 0 := hr.trans
    (add_le_add le_rfl (Real.sqrt_le_sqrt (by norm_num;linarith only [hb])))
  have hh {i : Fin 6} {F : ℝ} (hF : 0 < F) (hd : F ≤ dens classical (pinnedCut i d θ))
      (he : ∃ j, cutIndex i d = free j) :
      |c (cutIndex i d)-pinnedCut i d θ| ≤ Fine.rad 0 / sqrt F := by
    obtain ⟨j,hj⟩ := he
    change F ≤ dens classical (refcut θ (cutIndex i d)) at hd
    change |c (cutIndex i d)-refcut θ (cutIndex i d)| ≤ _
    rw [hj] at hd ⊢
    exact cut_error (free_floor (θ:=θ)) hF j hd (Lift13.squared classical θ c).symm.le hw
  refine start_intervals hθ d (hh (by norm_num) (nominal_floors hθ d).1.le ?_)
    (hh (by norm_num) (nominal_floors hθ d).2 ?_) <;> cases d <;> decide +kernel

theorem reflect_mass (x y : ℝ) :
    classical.source.real (Ioc x y) = classical.source.real (Ico (-y) (-x)) := by
  rw [measureReal_def,measureReal_def]
  congr 1
  have hs := Measure.map_apply (μ:=classical.source) (f:=fun x : ℝ => -x) measurable_neg
    (measurableSet_Ico (a:=-y) (b:=-x))
  have he : classical.source.map (fun x => -x) = classical.source := Remote.reflect_map _
  rw [he] at hs
  rw [hs]
  congr 1
  ext t
  simp [mem_Ico,mem_Ioc,and_comm]

theorem swap_mass (x y : ℝ) :
    classical.source.real (Ioc x y) = classical.source.real (Ico x y) := by
  letI : NullSingletonClass classical.source := ⟨fun z =>
    gaussianReal_absolutelyContinuous 0 classical.Vpos (measure_singleton z)⟩
  exact measureReal_congr (Ioo_ae_eq_Ioc.symm.trans Ioo_ae_eq_Ico)

theorem lower_mass (hc : Moved c (refcut θ)) (hθ : |θ-phase| ≤ 3.45e-8)
    (hr : Fine.size (V classical θ c) w ≤ Fine.rad b) (hb : 0 ≤ b) (k : Fin 4) :
    M k ≤ classical.source.real (region c k) := by
  have hl : |c 2| ∈ Icc (31.9720:ℝ) 31.9722 ∧ |c 1| ∈ Icc (40.3696:ℝ) 40.3738 :=
    starts hθ hr hb false
  have hu : |c 11| ∈ Icc (31.9720:ℝ) 31.9722 ∧ |c 12| ∈ Icc (40.3696:ℝ) 40.3738 :=
    starts hθ hr hb true
  have hp := (Local13.family (small_argument (hθ.trans (by norm_num)))).cuts _ hc
  have h₁ : c 1 ≤ 0 := (hp 1).2.trans (by
    rw [show top 1 = -39760 by decide +kernel];norm_num [coord])
  have h₂ : c 2 ≤ 0 := (hp 2).2.trans (by
    rw [show top 2 = -31470 by decide +kernel];norm_num [coord])
  have h₃ : 0 ≤ c 11 := le_trans (by
    rw [show bottom 11 = 31470 by decide +kernel];norm_num [coord]) (hp 11).1
  have h₄ : 0 ≤ c 12 := le_trans (by
    rw [show bottom 12 = 39760 by decide +kernel];norm_num [coord]) (hp 12).1
  rw [abs_of_nonpos h₁,abs_of_nonpos h₂] at hl
  rw [abs_of_nonneg h₃,abs_of_nonneg h₄] at hu
  fin_cases k
  · change 3.378e-16 ≤ classical.source.real (Ioc (c 0) (c 1))
    rw [reflect_mass,hc.1,neg_neg]
    exact (two_cells hl.1 hl.2).2
  · change 8.05e-11 ≤ classical.source.real (Ioc (c 1) (c 2))
    rw [reflect_mass]
    exact (two_cells hl.1 hl.2).1
  · change 8.05e-11 ≤ classical.source.real (Ioc (c 11) (c 12))
    rw [swap_mass]
    exact (two_cells hu.1 hu.2).1
  change 3.378e-16 ≤ classical.source.real (Ioc (c 12) (c 13))
  rw [swap_mass,hc.2.1]
  exact (two_cells hu.1 hu.2).2
end LiftCost
end Wits.Gaussian.V14.InlineTransfer

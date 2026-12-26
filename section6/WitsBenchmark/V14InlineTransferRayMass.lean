/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferStripPrice
public import WitsBenchmark.V14InlineTransferSeries

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.InlineTransfer
open Parameters Real
set_option maxHeartbeats 3600000
set_option maxRecDepth 12000

open Reference Central TableBound

theorem state_noise (x : ℝ) :
    classical.source.real (Ici x) = TableBound.Q (x/5) := by
  have he : (fun z => classical.σ*z) ⁻¹' Ici x = Ici (x/5) := by
    ext z
    change x ≤ 5*z ↔ x/5 ≤ z
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 5),mul_comm]
  rw [←rescaled classical,Measure.real,Measure.map_apply (by fun_prop) measurableSet_Ici,he]
  rfl

theorem state_bell (x : ℝ) : bell (x/5) = 5*dens classical x := by
  rw [bell_eq,Quad.shape,Local.Numbers.source_density (p:=classical) rfl x,
    show (x/5)^2/2=x^2/50 by ring,exp_neg]
  ring

theorem state_floors :
    1.0544e-10 ≤ dens classical 31.9722 ∧ 5.5403e-16 ≤ dens classical 40.3738 ∧
    5.55e-16 ≤ dens classical 40.37167 := by
  refine ⟨le_trans ?_ (strip_floor (n:=5111108) (m:=60293976649)
    (by norm_num) (by decide +kernel)),le_trans ?_ (strip_floor (n:=8150219) (m:=2886720336)
    (by norm_num) (by decide +kernel)),le_trans ?_ (strip_floor (n:=8149359) (m:=2889203987)
    (by norm_num) (by decide +kernel))⟩ <;> norm_num

theorem state_caps :
    dens classical 40.36 ≤ 5.67e-16 ∧ dens classical 49.4 ≤ 5.08e-23 := by
  exact ⟨strip_upper (n:=32578592) (m:=14083225854629477312199)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num),
    strip_upper (n:=48807200) (m:=157288488346168788226748883118)
    (by norm_num) (by norm_num) (by decide +kernel) (by norm_num)⟩

theorem tail_floors :
    8.055e-11 ≤ classical.source.real (Ici 31.9722) ∧
    3.379e-16 ≤ classical.source.real (Ici 40.3738) := by
  rw [state_noise,state_noise]
  constructor
  · apply le_trans _ (mills67 (by norm_num : (0:ℝ) < 31.9722/5)).1
    unfold series7 series6 series4
    rw [state_bell]
    have h := state_floors.1
    norm_num at h ⊢
    linarith only [h]
  apply le_trans _ (mills67 (by norm_num : (0:ℝ) < 40.3738/5)).1
  unfold series7 series6 series4
  rw [state_bell]
  have h := state_floors.2.1
  norm_num at h ⊢
  linarith only [h]

theorem tail_caps :
    classical.source.real (Ici 40.36) < 3.5e-16 ∧
    classical.source.real (Ici 49.4) < 3e-23 := by
  rw [state_noise,state_noise]
  constructor
  · apply lt_of_le_of_lt (mills4 (by norm_num : (0:ℝ) < 40.36/5))
    unfold series4
    rw [state_bell]
    have h := state_caps.1
    norm_num at h ⊢
    linarith only [h]
  apply lt_of_le_of_lt (mills4 (by norm_num : (0:ℝ) < 49.4/5))
  unfold series4
  rw [state_bell]
  have h := state_caps.2
  norm_num at h ⊢
  linarith only [h]

theorem subtract_mass {a b : ℝ} (hab : a ≤ b) :
    classical.source.real (Ico a b) =
      classical.source.real (Ici a)-classical.source.real (Ici b) := by
  have h : Ici a = Ico a b ∪ Ici b := by
    ext x
    simp only [mem_union,mem_Ici,mem_Ico]
    constructor
    · intro hx
      rcases lt_or_ge x b with g|g
      · exact Or.inl ⟨hx,g⟩
      exact Or.inr g
    rintro (⟨hx,_⟩|hx)
    · exact hx
    exact hab.trans hx
  rw [h,measureReal_union (s₁:=Ico a b) (s₂:=Ici b) (Set.disjoint_left.mpr fun _ hx hy => not_le.mpr hx.2 hy)
    measurableSet_Ici,add_sub_cancel_right]

theorem two_cells {x y : ℝ} (hx : x ∈ Icc (31.9720:ℝ) 31.9722)
    (hy : y ∈ Icc (40.3696:ℝ) 40.3738) :
    8.05e-11 ≤ classical.source.real (Ico x y) ∧
    3.378e-16 ≤ classical.source.real (Ico y 49.4) := by
  have hh : Antitone (fun t => classical.source.real (Ici t)) :=
    fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  rw [subtract_mass (by linarith only [hx.2,hy.1] : x ≤ y),
    subtract_mass (by linarith only [hy.2] : y ≤ 49.4)]
  constructor
  · linarith only [tail_floors.1,hh hx.2,tail_caps.1,
      hh (show 40.36 ≤ y by linarith only [hy.1])]
  linarith only [tail_floors.2,hh hy.2,tail_caps.2]

end Wits.Gaussian.V14.InlineTransfer

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14InlineTransferZZMass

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
open InlineTransfer Central Real
def lo6 (i : Bool) : ℝ := if i then 40.371522 else 40.36984
def hi6 (i : Bool) : ℝ := if i then 40.371804 else 40.37349
def lo5 : ℝ := 31.972092
def hi5 : ℝ := 31.972102
def p (i : Bool) : ℝ := if i then 3.3915e-16 else 3.3820e-16
def q (i : Bool) : ℝ := if i then 3.39315e-16 else 3.4026e-16
def rad (i : Bool) : ℝ := if i then 3.263e-12 else 4.276e-11
def pass (i : Bool) : ℝ := if i then 2.1503250588 else 0
def eps (i : Bool) : ℝ := if i then 0.000219 else 0.002748

theorem pass_ok (i : Bool) : 0 ≤ pass i ∧ rad i ≤ Fine.rad (pass i) := by
  cases i <;> constructor
  all_goals try norm_num [pass]
  all_goals
    unfold Fine.rad
    rw [add_comm,←sub_le_iff_le_add,Real.le_sqrt (by norm_num [rad]) (by norm_num)]
    norm_num [rad]

theorem floors :
    5.54339e-16 ≤ dens classical 40.37349 ∧ 5.55851e-16 ≤ dens classical 40.371804 := by
  refine ⟨le_trans ?_ (strip_floor (n:=8150094) (m:=2887081199)
    (by norm_num) (by decide +kernel)),le_trans ?_ (strip_floor (n:=8149413) (m:=2889047974)
    (by norm_num) (by decide +kernel))⟩ <;> norm_num

theorem ceil :
    dens classical 40.36984 ≤ 5.57620e-16 ∧ dens classical 40.371522 ≤ 5.56108e-16 := by
  exact ⟨strip_upper (n:=32594479) (m:=14308752588543346286072) (by norm_num)
    (by norm_num) (by decide +kernel) (by norm_num),
    strip_upper (n:=32597195) (m:=14347667909041214426661) (by norm_num)
    (by norm_num) (by decide +kernel) (by norm_num)⟩

theorem terminal_low (i : Bool) :
    p i + 3e-23 ≤ classical.source.real (Ici (hi6 i)) := by
  rw [state_noise]
  apply le_trans _ (mills67 (show 0 < hi6 i / 5 by cases i <;> norm_num [hi6])).1
  unfold series7 series6 series4
  rw [state_bell]
  obtain ⟨h₁,h₂⟩ := floors
  cases i <;> norm_num [hi6,p] at h₁ h₂ ⊢ <;> linarith only [h₁,h₂]

theorem terminal_high (i : Bool) :
    classical.source.real (Ici (lo6 i)) ≤ q i := by
  rw [state_noise]
  apply le_trans (mills67 (show 0 < lo6 i / 5 by cases i <;> norm_num [lo6])).2
  unfold series6 series4
  rw [state_bell]
  obtain ⟨h₁,h₂⟩ := ceil
  cases i <;> norm_num [lo6,q] at h₁ h₂ ⊢ <;> linarith only [h₁,h₂]

theorem terminal_mass {i : Bool} (hx : x ∈ Icc (lo6 i) (hi6 i)) :
    classical.source.real (Ioc x 49.4) ∈ Icc (p i) (q i) := by
  have ha : Antitone (fun z => classical.source.real (Ici z)) :=
    fun _ _ h => measureReal_mono (Ici_subset_Ici.mpr h)
  have hs : x ≤ 49.4 := hx.2.trans (by cases i <;> norm_num [hi6])
  rw [LiftCost.swap_mass,subtract_mass hs]
  exact ⟨le_sub_iff_add_le.mpr ((add_le_add le_rfl tail_caps.2.le).trans
    ((terminal_low i).trans (ha hx.2))), (sub_le_self _ measureReal_nonneg).trans
    ((ha hx.1).trans (terminal_high i))⟩
end Match
end Wits.Gaussian.V14.Inward.Reach.Joint

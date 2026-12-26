/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewSkyLink
public import WitsBenchmark.V14NewSlopeOuterLink_T
public import WitsBenchmark.PracInStop
public import WitsBenchmark.BWCash115Sky_M
public import WitsBenchmark.BWWidthTab

@[expose] public section

section
namespace Wits.Gaussian.Local.Low.Rise.Out
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
def grid146_0 := Small.grid146_0.map attempt
theorem check146_0 : grid146_0.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_0
def grid146_1 := Small.grid146_1.map attempt
theorem check146_1 : grid146_1.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_1
def grid146_2 := Small.grid146_2.map attempt
theorem check146_2 : grid146_2.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_2
def grid146_3 := Small.grid146_3.map attempt
theorem check146_3 : grid146_3.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_3
def grid146_4 := Small.grid146_4.map attempt
theorem check146_4 : grid146_4.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_4
def grid146_5 := Small.grid146_5.map attempt
theorem check146_5 : grid146_5.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_5
def grid146_6 := Small.grid146_6.map attempt
theorem check146_6 : grid146_6.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_6
def grid146_7 := Small.grid146_7.map attempt
theorem check146_7 : grid146_7.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_7
def grid146_8 := Small.grid146_8.map attempt
theorem check146_8 : grid146_8.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_8
def grid146_9 := Small.grid146_9.map attempt
theorem check146_9 : grid146_9.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_9
def grid146_10 := Small.grid146_10.map attempt
theorem check146_10 : grid146_10.all (accept ⟨124000,56680,63650,58200⟩) = true := grid _ _ Small.check146_10
def nodes146 := grid146_0 ++ grid146_1 ++ grid146_2 ++ grid146_3 ++ grid146_4 ++ grid146_5 ++ grid146_6 ++ grid146_7 ++ grid146_8 ++ grid146_9 ++ grid146_10

theorem ready146 : Ready ⟨124000,56680,63650,58200⟩ nodes146 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes146,List.all_append,check146_0,check146_1,check146_2,check146_3,check146_4,check146_5,check146_6,check146_7,check146_8,check146_9,check146_10,Bool.and_self]

theorem physical146 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 12.4 ≤ r) (hd : 4.6 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.24) :
    heights (p.fit T) (T r) nodes146 := by
  have hs : TravelSpec 0.24 4.8 4.35 3.34 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=3.1)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready146
    (by norm_num [read]) (by norm_num [read]) (by norm_num [read])

end
end Wits.Gaussian.Local.Low.Rise.Out
namespace Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
set_option maxRecDepth 50000
set_option maxHeartbeats 700000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section
theorem knot146_0 : valid panel146 ⟨4200,760,46,61⟩ ⟨-135,300,438⟩ 0 6610 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_1 : valid panel146 ⟨4200,760,46,61⟩ ⟨-105,300,438⟩ 1 6659 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_2 : valid panel146 ⟨4200,760,46,61⟩ ⟨-76,300,438⟩ 2 6700 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_3 : valid panel146 ⟨4200,760,46,61⟩ ⟨-50,300,438⟩ 3 6735 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_4 : valid panel146 ⟨4200,760,46,61⟩ ⟨0,268,429⟩ 4 6801 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_5 : valid panel146 ⟨4200,760,46,61⟩ ⟨22,268,429⟩ 5 6809 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_6 : valid panel146 ⟨4200,760,46,61⟩ ⟨43,268,429⟩ 6 6800 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_7 : valid panel146 ⟨4200,760,46,61⟩ ⟨62,268,429⟩ 7 6788 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_8 : valid panel146 ⟨4200,760,46,61⟩ ⟨79,268,429⟩ 8 6772 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_9 : valid panel146 ⟨4200,760,46,61⟩ ⟨132,223,403⟩ 9 6789 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_10 : valid panel146 ⟨4200,760,46,61⟩ ⟨144,223,403⟩ 10 6768 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_11 : valid panel146 ⟨4200,760,46,61⟩ ⟨177,174,399⟩ 11 6758 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_12 : valid panel146 ⟨4200,760,46,61⟩ ⟨187,174,399⟩ 12 6721 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_13 : valid panel146 ⟨4200,760,46,61⟩ ⟨195,174,399⟩ 13 6683 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_14 : valid panel146 ⟨4200,760,46,61⟩ ⟨202,174,399⟩ 14 6638 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem knot146_15 : valid panel146 ⟨4200,760,46,61⟩ ⟨252,181,309⟩ 15 6642 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg146) (W:=BW.Width.W760) (A:=BW.Width.g146) BW.Width.Hg146_ok BW.Width.W760_ok (by decide +kernel)

theorem path146 : Route panel146 ⟨4200,760,46,61⟩ 50850 15 ⟨252,181,309⟩ 6642 202094 := by
  have h0 := start_run (q:=50850) knot146_0 (by decide +kernel)
  have h1 := move_run h0 knot146_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot146_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot146_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot146_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot146_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot146_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot146_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot146_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 knot146_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 knot146_10 (by decide +kernel) (by decide +kernel)
  have h11 := move_run h10 knot146_11 (by decide +kernel) (by decide +kernel)
  have h12 := move_run h11 knot146_12 (by decide +kernel) (by decide +kernel)
  have h13 := move_run h12 knot146_13 (by decide +kernel) (by decide +kernel)
  have h14 := move_run h13 knot146_14 (by decide +kernel) (by decide +kernel)
  have h15 := move_run h14 knot146_15 (by decide +kernel) (by decide +kernel)
  exact h15

theorem slope146 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (4.6:ℝ) 6.1)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.50850 0.396 := by
  have ha := use_heights _ (Rise.Out.physical146 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.Out.nodes146.map Rise.Attempt.c = panel146 := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,760,46,61⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,760,46,61⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,760,46,61⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.50850:ℝ) = hurdle 50850 by norm_num [hurdle]]
  exact finish_run path146 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
end

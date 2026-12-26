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
def grid115_0 := Small.grid115_0.map attempt
theorem check115_0 : grid115_0.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_0
def grid115_1 := Small.grid115_1.map attempt
theorem check115_1 : grid115_1.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_1
def grid115_2 := Small.grid115_2.map attempt
theorem check115_2 : grid115_2.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_2
def grid115_3 := Small.grid115_3.map attempt
theorem check115_3 : grid115_3.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_3
def grid115_4 := Small.grid115_4.map attempt
theorem check115_4 : grid115_4.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_4
def grid115_5 := Small.grid115_5.map attempt
theorem check115_5 : grid115_5.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_5
def grid115_6 := Small.grid115_6.map attempt
theorem check115_6 : grid115_6.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_6
def grid115_7 := Small.grid115_7.map attempt
theorem check115_7 : grid115_7.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_7
def grid115_8 := Small.grid115_8.map attempt
theorem check115_8 : grid115_8.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_8
def grid115_9 := Small.grid115_9.map attempt
theorem check115_9 : grid115_9.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_9
def grid115_10 := Small.grid115_10.map attempt
theorem check115_10 : grid115_10.all (accept ⟨124000,48000,43500,33400⟩) = true := grid _ _ Small.check115_10
def nodes115 := grid115_0 ++ grid115_1 ++ grid115_2 ++ grid115_3 ++ grid115_4 ++ grid115_5 ++ grid115_6 ++ grid115_7 ++ grid115_8 ++ grid115_9 ++ grid115_10

theorem ready115 : Ready ⟨124000,48000,43500,33400⟩ nodes115 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes115,List.all_append,check115_0,check115_1,check115_2,check115_3,check115_4,check115_5,check115_6,check115_7,check115_8,check115_9,check115_10,Bool.and_self]

theorem physical115 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 12.4 ≤ r) (hd : 1.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.24) :
    heights (p.fit T) (T r) nodes115 := by
  have hs : TravelSpec 0.24 4.8 4.35 3.34 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=0.0)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready115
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
theorem knot115_0 : valid panel115 ⟨4200,760,15,25⟩ ⟨-395,301,696⟩ 0 6323 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_1 : valid panel115 ⟨4200,760,15,25⟩ ⟨-354,301,696⟩ 1 6214 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_2 : valid panel115 ⟨4200,760,15,25⟩ ⟨-316,301,696⟩ 2 6108 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_3 : valid panel115 ⟨4200,760,15,25⟩ ⟨-279,301,696⟩ 3 5998 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_4 : valid panel115 ⟨4200,760,15,25⟩ ⟨-244,301,696⟩ 4 5885 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_5 : valid panel115 ⟨4200,760,15,25⟩ ⟨-211,301,696⟩ 5 5770 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_6 : valid panel115 ⟨4200,760,15,25⟩ ⟨-180,301,696⟩ 6 5655 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem knot115_7 : valid panel115 ⟨4200,760,15,25⟩ ⟨-152,301,696⟩ 7 5545 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg115) (W:=BW.Width.W760) (A:=BW.Width.g115) BW.Width.Hg115_ok BW.Width.W760_ok (by decide +kernel)

theorem path115 : Route panel115 ⟨4200,760,15,25⟩ 50850 7 ⟨-152,301,696⟩ 5545 83128 := by
  have h0 := start_run (q:=50850) knot115_0 (by decide +kernel)
  have h1 := move_run h0 knot115_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot115_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot115_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot115_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot115_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot115_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot115_7 (by decide +kernel) (by decide +kernel)
  exact h7

theorem slope115 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (1.5:ℝ) 2.5)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.50850 0.396 := by
  have ha := use_heights _ (Rise.Out.physical115 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.Out.nodes115.map Rise.Attempt.c = panel115 := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,760,15,25⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,760,15,25⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,760,15,25⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.50850:ℝ) = hurdle 50850 by norm_num [hurdle]]
  exact finish_run path115 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
end

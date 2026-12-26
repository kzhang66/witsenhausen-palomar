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
def grid135_0 := Small.grid135_0.map attempt
theorem check135_0 : grid135_0.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_0
def grid135_1 := Small.grid135_1.map attempt
theorem check135_1 : grid135_1.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_1
def grid135_2 := Small.grid135_2.map attempt
theorem check135_2 : grid135_2.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_2
def grid135_3 := Small.grid135_3.map attempt
theorem check135_3 : grid135_3.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_3
def grid135_4 := Small.grid135_4.map attempt
theorem check135_4 : grid135_4.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_4
def grid135_5 := Small.grid135_5.map attempt
theorem check135_5 : grid135_5.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_5
def grid135_6 := Small.grid135_6.map attempt
theorem check135_6 : grid135_6.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_6
def grid135_7 := Small.grid135_7.map attempt
theorem check135_7 : grid135_7.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_7
def grid135_8 := Small.grid135_8.map attempt
theorem check135_8 : grid135_8.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_8
def grid135_9 := Small.grid135_9.map attempt
theorem check135_9 : grid135_9.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_9
def grid135_10 := Small.grid135_10.map attempt
theorem check135_10 : grid135_10.all (accept ⟨124000,53600,56500,49400⟩) = true := grid _ _ Small.check135_10
def nodes135 := grid135_0 ++ grid135_1 ++ grid135_2 ++ grid135_3 ++ grid135_4 ++ grid135_5 ++ grid135_6 ++ grid135_7 ++ grid135_8 ++ grid135_9 ++ grid135_10

theorem ready135 : Ready ⟨124000,53600,56500,49400⟩ nodes135 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes135,List.all_append,check135_0,check135_1,check135_2,check135_3,check135_4,check135_5,check135_6,check135_7,check135_8,check135_9,check135_10,Bool.and_self]

theorem physical135 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 12.4 ≤ r) (hd : 3.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.24) :
    heights (p.fit T) (T r) nodes135 := by
  have hs : TravelSpec 0.24 4.8 4.35 3.34 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=2.0)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready135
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
theorem knot135_0 : valid panel135 ⟨4200,760,35,46⟩ ⟨-251,753,279⟩ 0 6392 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_1 : valid panel135 ⟨4200,760,35,46⟩ ⟨-216,753,279⟩ 1 6392 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_2 : valid panel135 ⟨4200,760,35,46⟩ ⟨-183,753,279⟩ 2 6388 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_3 : valid panel135 ⟨4200,760,35,46⟩ ⟨-104,728,240⟩ 3 6414 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_4 : valid panel135 ⟨4200,760,35,46⟩ ⟨-77,728,240⟩ 4 6406 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_5 : valid panel135 ⟨4200,760,35,46⟩ ⟨-51,728,240⟩ 5 6394 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_6 : valid panel135 ⟨4200,760,35,46⟩ ⟨-27,728,240⟩ 6 6377 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_7 : valid panel135 ⟨4200,760,35,46⟩ ⟨-5,728,240⟩ 7 6355 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_8 : valid panel135 ⟨4200,760,35,46⟩ ⟨16,728,240⟩ 8 6312 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_9 : valid panel135 ⟨4200,760,35,46⟩ ⟨35,728,240⟩ 9 6262 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_10 : valid panel135 ⟨4200,760,35,46⟩ ⟨52,728,240⟩ 10 6209 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_11 : valid panel135 ⟨4200,760,35,46⟩ ⟨68,728,240⟩ 11 6151 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem knot135_12 : valid panel135 ⟨4200,760,35,46⟩ ⟨83,728,240⟩ 12 6089 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg135) (W:=BW.Width.W760) (A:=BW.Width.g135) BW.Width.Hg135_ok BW.Width.W760_ok (by decide +kernel)

theorem path135 : Route panel135 ⟨4200,760,35,46⟩ 50850 12 ⟨83,728,240⟩ 6089 151801 := by
  have h0 := start_run (q:=50850) knot135_0 (by decide +kernel)
  have h1 := move_run h0 knot135_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot135_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot135_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot135_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot135_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot135_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot135_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot135_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 knot135_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 knot135_10 (by decide +kernel) (by decide +kernel)
  have h11 := move_run h10 knot135_11 (by decide +kernel) (by decide +kernel)
  have h12 := move_run h11 knot135_12 (by decide +kernel) (by decide +kernel)
  exact h12

theorem slope135 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (3.5:ℝ) 4.6)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.50850 0.396 := by
  have ha := use_heights _ (Rise.Out.physical135 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.Out.nodes135.map Rise.Attempt.c = panel135 := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,760,35,46⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,760,35,46⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,760,35,46⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.50850:ℝ) = hurdle 50850 by norm_num [hurdle]]
  exact finish_run path135 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
end

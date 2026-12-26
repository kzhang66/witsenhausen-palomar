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
def grid125_0 := Small.grid125_0.map attempt
theorem check125_0 : grid125_0.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_0
def grid125_1 := Small.grid125_1.map attempt
theorem check125_1 : grid125_1.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_1
def grid125_2 := Small.grid125_2.map attempt
theorem check125_2 : grid125_2.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_2
def grid125_3 := Small.grid125_3.map attempt
theorem check125_3 : grid125_3.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_3
def grid125_4 := Small.grid125_4.map attempt
theorem check125_4 : grid125_4.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_4
def grid125_5 := Small.grid125_5.map attempt
theorem check125_5 : grid125_5.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_5
def grid125_6 := Small.grid125_6.map attempt
theorem check125_6 : grid125_6.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_6
def grid125_7 := Small.grid125_7.map attempt
theorem check125_7 : grid125_7.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_7
def grid125_8 := Small.grid125_8.map attempt
theorem check125_8 : grid125_8.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_8
def grid125_9 := Small.grid125_9.map attempt
theorem check125_9 : grid125_9.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_9
def grid125_10 := Small.grid125_10.map attempt
theorem check125_10 : grid125_10.all (accept ⟨124000,50800,50000,41400⟩) = true := grid _ _ Small.check125_10
def nodes125 := grid125_0 ++ grid125_1 ++ grid125_2 ++ grid125_3 ++ grid125_4 ++ grid125_5 ++ grid125_6 ++ grid125_7 ++ grid125_8 ++ grid125_9 ++ grid125_10

theorem ready125 : Ready ⟨124000,50800,50000,41400⟩ nodes125 := by
  refine ⟨by decide,by decide,by decide +kernel,?_⟩
  simp only [nodes125,List.all_append,check125_0,check125_1,check125_2,check125_3,check125_4,check125_5,check125_6,check125_7,check125_8,check125_9,check125_10,Bool.and_self]

theorem physical125 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : 12.4 ≤ r) (hd : 2.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ 0.24) :
    heights (p.fit T) (T r) nodes125 := by
  have hs : TravelSpec 0.24 4.8 4.35 3.34 := by norm_num [TravelSpec]
  exact heights_of_row ht hp hk hs hv (by linarith only [hd]) (e:=1.0)
    (by rw [le_sub_iff_add_le,le_min_iff];constructor <;> linarith only [hd])
    (by norm_num [read];linarith only [hr]) ready125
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
theorem knot125_0 : valid panel125 ⟨4200,760,25,35⟩ ⟨-224,276,541⟩ 0 6437 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_1 : valid panel125 ⟨4200,760,25,35⟩ ⟨-190,276,541⟩ 1 6381 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_2 : valid panel125 ⟨4200,760,25,35⟩ ⟨-158,276,541⟩ 2 6323 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_3 : valid panel125 ⟨4200,760,25,35⟩ ⟨-128,276,541⟩ 3 6265 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_4 : valid panel125 ⟨4200,760,25,35⟩ ⟨-100,276,541⟩ 4 6203 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_5 : valid panel125 ⟨4200,760,25,35⟩ ⟨-73,276,541⟩ 5 6140 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_6 : valid panel125 ⟨4200,760,25,35⟩ ⟨-48,276,541⟩ 6 6072 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_7 : valid panel125 ⟨4200,760,25,35⟩ ⟨-25,276,541⟩ 7 6005 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_8 : valid panel125 ⟨4200,760,25,35⟩ ⟨-4,276,541⟩ 8 5934 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_9 : valid panel125 ⟨4200,760,25,35⟩ ⟨0,317,541⟩ 9 5846 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem knot125_10 : valid panel125 ⟨4200,760,25,35⟩ ⟨19,317,541⟩ 10 5754 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg125) (W:=BW.Width.W760) (A:=BW.Width.g125) BW.Width.Hg125_ok BW.Width.W760_ok (by decide +kernel)

theorem path125 : Route panel125 ⟨4200,760,25,35⟩ 50850 10 ⟨19,317,541⟩ 5754 122529 := by
  have h0 := start_run (q:=50850) knot125_0 (by decide +kernel)
  have h1 := move_run h0 knot125_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot125_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot125_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot125_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot125_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot125_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot125_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot125_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 knot125_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 knot125_10 (by decide +kernel) (by decide +kernel)
  exact h10

theorem slope125 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (2.5:ℝ) 3.5)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.50850 0.396 := by
  have ha := use_heights _ (Rise.Out.physical125 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.Out.nodes125.map Rise.Attempt.c = panel125 := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,760,25,35⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,760,25,35⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,760,25,35⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.50850:ℝ) = hurdle 50850 by norm_num [hurdle]]
  exact finish_run path125 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming.Fast20.Outer
end

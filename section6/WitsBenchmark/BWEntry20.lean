/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14NewSlopeLink
public import WitsBenchmark.PracInStop
public import WitsBenchmark.PracRiseTop020
public import WitsBenchmark.BWWidthTab

@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming.Fast20
set_option maxRecDepth 48000
set_option maxHeartbeats 660000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section

theorem knot20_0 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-463,258,833⟩ 0 5386 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_1 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-420,258,833⟩ 1 5240 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_2 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-378,258,833⟩ 2 5086 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_3 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-339,258,833⟩ 3 4938 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_4 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-302,258,833⟩ 4 4788 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_5 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-267,258,833⟩ 5 4638 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_6 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-233,258,833⟩ 6 4485 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_7 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-202,258,833⟩ 7 4339 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_8 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-173,258,833⟩ 8 4192 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem knot20_9 : valid chart20 ⟨5000,1100,20,25⟩ ⟨-145,258,833⟩ 9 4043 = true :=
  BW.Width.valid_of (H:=BW.Width.Hg20) (W:=BW.Width.W1100) (A:=BW.Width.g20) BW.Width.Hg20_ok BW.Width.W1100_ok (by decide +kernel)

theorem path20 : Route chart20 ⟨5000,1100,20,25⟩ 39438 9 ⟨-145,258,833⟩ 4043 84841 := by
  have h0 := start_run (q:=39438) knot20_0 (by decide +kernel)
  have h1 := move_run h0 knot20_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot20_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot20_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot20_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot20_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot20_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot20_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot20_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 knot20_9 (by decide +kernel) (by decide +kernel)
  exact h9

theorem slope20 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (6.4:ℝ) 72) (hd : T r-r ∈ Icc (2.0:ℝ) 2.5)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 5 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.39438 0.483 := by
  have ha := use_heights _ (Rise.physical20 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.nodes20.map Rise.Attempt.c = chart20 := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨5000,1100,20,25⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨5000,1100,20,25⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨5000,1100,20,25⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.39438:ℝ) = hurdle 39438 by norm_num [hurdle]]
  exact finish_run path20 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end

end Wits.Gaussian.Local.Low.Incoming.Fast20

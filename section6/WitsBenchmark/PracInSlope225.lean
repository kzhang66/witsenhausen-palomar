/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInStop
public import WitsBenchmark.PracRiseTop225
public import WitsBenchmark.BWPracWidth219_M

@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming
set_option maxRecDepth 48000
set_option maxHeartbeats 660000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section

theorem path225 : Route [3647, 3670, 3693, 3716, 3740, 3764, 3789, 3814, 3840, 3866, 3892, 3919, 3946, 3974, 4002, 4031, 4060, 4090, 4121, 4151, 4183, 4216, 4249, 4282, 4317, 4352, 4388, 4425, 4463, 4501, 4541, 4581, 4622, 4665, 4708, 4753, 4799, 4846, 4895, 4944, 4996, 5048, 5103, 5158, 5216, 5275, 5336, 5399, 5464, 5531, 5600, 5672, 5746, 5822, 5902, 5984, 6070, 6163, 6261, 6363, 6469, 6579, 6694, 6813, 6939, 7071, 7210, 7357, 7512, 7676, 7850, 8035, 8231, 8441, 8664, 8902, 9158, 9430, 9722, 10036, 10371, 10732, 11120, 11537, 11985, 12467, 12969, 13484, 14013, 14554, 15107, 15673, 16250, 16837, 17435, 18042, 18658, 19281, 19912, 20549, 21192, 21839, 22490, 23146, 23808, 24474, 25145, 25819, 26497, 27178, 27861, 28546, 29232, 29920, 30608, 31297, 31987, 32676, 33364, 34052, 34740, 35426, 36111, 36795, 37477, 38157, 38836, 39514, 40189] ⟨4200,660,25,35⟩ 42089 11 ⟨0,337,588⟩ 4752 115336 := by
  have h0 := start_run (q:=42089) knot225_0 (by decide +kernel)
  have h1 := move_run h0 knot225_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot225_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot225_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot225_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot225_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot225_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot225_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot225_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 knot225_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 knot225_10 (by decide +kernel) (by decide +kernel)
  have h11 := move_run h10 knot225_11 (by decide +kernel) (by decide +kernel)
  exact h11

theorem slope225 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (2.5:ℝ) 3.5)
    (hv : R (p.fit T) (T r) ≤ 0.27) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.42089 0.444 := by
  have ha := use_heights _ (Rise.physical225 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.nodes225.map Rise.Attempt.c = [3647, 3670, 3693, 3716, 3740, 3764, 3789, 3814, 3840, 3866, 3892, 3919, 3946, 3974, 4002, 4031, 4060, 4090, 4121, 4151, 4183, 4216, 4249, 4282, 4317, 4352, 4388, 4425, 4463, 4501, 4541, 4581, 4622, 4665, 4708, 4753, 4799, 4846, 4895, 4944, 4996, 5048, 5103, 5158, 5216, 5275, 5336, 5399, 5464, 5531, 5600, 5672, 5746, 5822, 5902, 5984, 6070, 6163, 6261, 6363, 6469, 6579, 6694, 6813, 6939, 7071, 7210, 7357, 7512, 7676, 7850, 8035, 8231, 8441, 8664, 8902, 9158, 9430, 9722, 10036, 10371, 10732, 11120, 11537, 11985, 12467, 12969, 13484, 14013, 14554, 15107, 15673, 16250, 16837, 17435, 18042, 18658, 19281, 19912, 20549, 21192, 21839, 22490, 23146, 23808, 24474, 25145, 25819, 26497, 27178, 27861, 28546, 29232, 29920, 30608, 31297, 31987, 32676, 33364, 34052, 34740, 35426, 36111, 36795, 37477, 38157, 38836, 39514, 40189] := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,660,25,35⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,660,25,35⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,660,25,35⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.42089:ℝ) = hurdle 42089 by norm_num [hurdle]]
  exact finish_run path225 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming

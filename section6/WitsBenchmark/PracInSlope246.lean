/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInStop
public import WitsBenchmark.PracRiseTop246
public import WitsBenchmark.BWPracWidth219_M

@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming
set_option maxRecDepth 48000
set_option maxHeartbeats 660000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section

theorem path246 : Route [3283, 3302, 3321, 3340, 3359, 3379, 3399, 3418, 3439, 3459, 3480, 3501, 3522, 3544, 3566, 3588, 3611, 3633, 3657, 3680, 3704, 3728, 3752, 3777, 3802, 3828, 3854, 3880, 3907, 3934, 3962, 3990, 4019, 4048, 4078, 4108, 4139, 4171, 4203, 4236, 4269, 4303, 4338, 4374, 4410, 4447, 4485, 4524, 4564, 4605, 4647, 4690, 4734, 4779, 4826, 4874, 4923, 4973, 5026, 5079, 5135, 5192, 5250, 5311, 5374, 5439, 5506, 5575, 5647, 5721, 5799, 5879, 5962, 6049, 6141, 6237, 6339, 6445, 6558, 6676, 6802, 6934, 7076, 7225, 7384, 7553, 7733, 7926, 8131, 8350, 8585, 8837, 9107, 9397, 9708, 10044, 10405, 10794, 11214, 11667, 12155, 12682, 13249, 13849, 14467, 15101, 15752, 16418, 17100, 17795, 18504, 19226, 19959, 20702, 21455, 22217, 22986, 23762, 24544, 25331, 26121, 26914, 27709, 28506, 29303, 30101, 30897, 31693, 32486] ⟨4200,660,46,59⟩ 42089 17 ⟨248,363,219⟩ 5612 198340 := by
  have h0 := start_run (q:=42089) knot246_0 (by decide +kernel)
  have h1 := move_run h0 knot246_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot246_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot246_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot246_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot246_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot246_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot246_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot246_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 knot246_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 knot246_10 (by decide +kernel) (by decide +kernel)
  have h11 := move_run h10 knot246_11 (by decide +kernel) (by decide +kernel)
  have h12 := move_run h11 knot246_12 (by decide +kernel) (by decide +kernel)
  have h13 := move_run h12 knot246_13 (by decide +kernel) (by decide +kernel)
  have h14 := move_run h13 knot246_14 (by decide +kernel) (by decide +kernel)
  have h15 := move_run h14 knot246_15 (by decide +kernel) (by decide +kernel)
  have h16 := move_run h15 knot246_16 (by decide +kernel) (by decide +kernel)
  have h17 := move_run h16 knot246_17 (by decide +kernel) (by decide +kernel)
  exact h17

theorem slope246 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (4.6:ℝ) 5.9)
    (hv : R (p.fit T) (T r) ≤ 0.27) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.42089 0.444 := by
  have ha := use_heights _ (Rise.physical246 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.nodes246.map Rise.Attempt.c = [3283, 3302, 3321, 3340, 3359, 3379, 3399, 3418, 3439, 3459, 3480, 3501, 3522, 3544, 3566, 3588, 3611, 3633, 3657, 3680, 3704, 3728, 3752, 3777, 3802, 3828, 3854, 3880, 3907, 3934, 3962, 3990, 4019, 4048, 4078, 4108, 4139, 4171, 4203, 4236, 4269, 4303, 4338, 4374, 4410, 4447, 4485, 4524, 4564, 4605, 4647, 4690, 4734, 4779, 4826, 4874, 4923, 4973, 5026, 5079, 5135, 5192, 5250, 5311, 5374, 5439, 5506, 5575, 5647, 5721, 5799, 5879, 5962, 6049, 6141, 6237, 6339, 6445, 6558, 6676, 6802, 6934, 7076, 7225, 7384, 7553, 7733, 7926, 8131, 8350, 8585, 8837, 9107, 9397, 9708, 10044, 10405, 10794, 11214, 11667, 12155, 12682, 13249, 13849, 14467, 15101, 15752, 16418, 17100, 17795, 18504, 19226, 19959, 20702, 21455, 22217, 22986, 23762, 24544, 25331, 26121, 26914, 27709, 28506, 29303, 30101, 30897, 31693, 32486] := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,660,46,59⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,660,46,59⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,660,46,59⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.42089:ℝ) = hurdle 42089 by norm_num [hurdle]]
  exact finish_run path246 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming

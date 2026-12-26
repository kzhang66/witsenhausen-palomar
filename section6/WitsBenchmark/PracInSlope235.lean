/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInStop
public import WitsBenchmark.PracRiseTop235
public import WitsBenchmark.BWPracWidth219_M

@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming
set_option maxRecDepth 48000
set_option maxHeartbeats 660000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section

theorem path235 : Route [3463, 3484, 3505, 3526, 3547, 3569, 3591, 3613, 3636, 3659, 3682, 3706, 3730, 3754, 3778, 3803, 3829, 3855, 3881, 3908, 3935, 3963, 3991, 4019, 4048, 4078, 4108, 4139, 4171, 4203, 4235, 4269, 4303, 4338, 4373, 4410, 4447, 4485, 4524, 4564, 4605, 4646, 4689, 4733, 4778, 4825, 4872, 4921, 4972, 5023, 5077, 5132, 5188, 5246, 5307, 5369, 5433, 5499, 5567, 5638, 5711, 5787, 5866, 5948, 6034, 6123, 6215, 6311, 6411, 6517, 6627, 6744, 6867, 6996, 7132, 7277, 7430, 7593, 7766, 7950, 8146, 8355, 8578, 8816, 9071, 9344, 9636, 9950, 10288, 10650, 11040, 11459, 11910, 12396, 12918, 13466, 14029, 14608, 15200, 15806, 16426, 17058, 17702, 18357, 19023, 19699, 20384, 21077, 21778, 22486, 23201, 23922, 24648, 25378, 26112, 26848, 27588, 28329, 29071, 29814, 30557, 31299, 32042, 32783, 33522, 34260, 34997, 35731, 36463] ⟨4200,660,35,46⟩ 42089 14 ⟨128,288,470⟩ 5065 154633 := by
  have h0 := start_run (q:=42089) knot235_0 (by decide +kernel)
  have h1 := move_run h0 knot235_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot235_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot235_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot235_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot235_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot235_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot235_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot235_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 knot235_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 knot235_10 (by decide +kernel) (by decide +kernel)
  have h11 := move_run h10 knot235_11 (by decide +kernel) (by decide +kernel)
  have h12 := move_run h11 knot235_12 (by decide +kernel) (by decide +kernel)
  have h13 := move_run h12 knot235_13 (by decide +kernel) (by decide +kernel)
  have h14 := move_run h13 knot235_14 (by decide +kernel) (by decide +kernel)
  exact h14

theorem slope235 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (3.5:ℝ) 4.6)
    (hv : R (p.fit T) (T r) ≤ 0.27) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.42089 0.444 := by
  have ha := use_heights _ (Rise.physical235 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.nodes235.map Rise.Attempt.c = [3463, 3484, 3505, 3526, 3547, 3569, 3591, 3613, 3636, 3659, 3682, 3706, 3730, 3754, 3778, 3803, 3829, 3855, 3881, 3908, 3935, 3963, 3991, 4019, 4048, 4078, 4108, 4139, 4171, 4203, 4235, 4269, 4303, 4338, 4373, 4410, 4447, 4485, 4524, 4564, 4605, 4646, 4689, 4733, 4778, 4825, 4872, 4921, 4972, 5023, 5077, 5132, 5188, 5246, 5307, 5369, 5433, 5499, 5567, 5638, 5711, 5787, 5866, 5948, 6034, 6123, 6215, 6311, 6411, 6517, 6627, 6744, 6867, 6996, 7132, 7277, 7430, 7593, 7766, 7950, 8146, 8355, 8578, 8816, 9071, 9344, 9636, 9950, 10288, 10650, 11040, 11459, 11910, 12396, 12918, 13466, 14029, 14608, 15200, 15806, 16426, 17058, 17702, 18357, 19023, 19699, 20384, 21077, 21778, 22486, 23201, 23922, 24648, 25378, 26112, 26848, 27588, 28329, 29071, 29814, 30557, 31299, 32042, 32783, 33522, 34260, 34997, 35731, 36463] := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,660,35,46⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,660,35,46⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,660,35,46⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.42089:ℝ) = hurdle 42089 by norm_num [hurdle]]
  exact finish_run path235 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming

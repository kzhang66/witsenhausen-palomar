/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInStop
public import WitsBenchmark.PracRiseTop219
public import WitsBenchmark.BWPracWidth219_M

@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming
set_option maxRecDepth 48000
set_option maxHeartbeats 660000000
set_option Elab.async false
open MeasureTheory ProbabilityTheory Set Filter Topology
open Parameters Trace
noncomputable section

theorem path219 : Route [3769, 3794, 3819, 3844, 3870, 3897, 3924, 3951, 3979, 4007, 4036, 4066, 4096, 4127, 4158, 4190, 4222, 4256, 4290, 4325, 4360, 4397, 4434, 4472, 4511, 4551, 4592, 4634, 4677, 4721, 4767, 4814, 4861, 4910, 4961, 5013, 5066, 5122, 5178, 5237, 5297, 5359, 5423, 5489, 5557, 5627, 5700, 5775, 5852, 5933, 6015, 6103, 6197, 6298, 6405, 6516, 6632, 6752, 6877, 7007, 7143, 7286, 7437, 7595, 7762, 7940, 8128, 8327, 8539, 8766, 9007, 9265, 9540, 9835, 10151, 10491, 10855, 11246, 11667, 12120, 12593, 13078, 13575, 14085, 14607, 15140, 15685, 16239, 16804, 17377, 17960, 18550, 19147, 19751, 20360, 20974, 21591, 22212, 22835, 23459, 24087, 24719, 25356, 25996, 26640, 27286, 27935, 28586, 29239, 29894, 30549, 31206, 31863, 32520, 33178, 33836, 34494, 35151, 35808, 36464, 37119, 37773, 38426, 39078, 39729, 40379, 41027, 41674, 42319] ⟨4200,660,19,25⟩ 42089 8 ⟨-203,258,833⟩ 4746 84306 := by
  have h0 := start_run (q:=42089) knot219_0 (by decide +kernel)
  have h1 := move_run h0 knot219_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 knot219_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 knot219_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 knot219_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 knot219_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 knot219_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 knot219_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 knot219_8 (by decide +kernel) (by decide +kernel)
  exact h8

theorem slope219 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (12.4:ℝ) 72) (hd : T r-r ∈ Icc (1.9:ℝ) 2.5)
    (hv : R (p.fit T) (T r) ≤ 0.27) (hj : 4.2 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.42089 0.444 := by
  have ha := use_heights _ (Rise.physical219 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.nodes219.map Rise.Attempt.c = [3769, 3794, 3819, 3844, 3870, 3897, 3924, 3951, 3979, 4007, 4036, 4066, 4096, 4127, 4158, 4190, 4222, 4256, 4290, 4325, 4360, 4397, 4434, 4472, 4511, 4551, 4592, 4634, 4677, 4721, 4767, 4814, 4861, 4910, 4961, 5013, 5066, 5122, 5178, 5237, 5297, 5359, 5423, 5489, 5557, 5627, 5700, 5775, 5852, 5933, 6015, 6103, 6197, 6298, 6405, 6516, 6632, 6752, 6877, 7007, 7143, 7286, 7437, 7595, 7762, 7940, 8128, 8327, 8539, 8766, 9007, 9265, 9540, 9835, 10151, 10491, 10855, 11246, 11667, 12120, 12593, 13078, 13575, 14085, 14607, 15140, 15685, 16239, 16804, 17377, 17960, 18550, 19147, 19751, 20360, 20974, 21591, 22212, 22835, 23459, 24087, 24719, 25356, 25996, 26640, 27286, 27935, 28586, 29239, 29894, 30549, 31206, 31863, 32520, 33178, 33836, 34494, 35151, 35808, 36464, 37119, 37773, 38426, 39078, 39729, 40379, 41027, 41674, 42319] := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨4200,660,19,25⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨4200,660,19,25⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨4200,660,19,25⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.42089:ℝ) = hurdle 42089 by norm_num [hurdle]]
  exact finish_run path219 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming

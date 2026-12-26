/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.BWEntry25_T
public import WitsBenchmark.BWEntryHigh_T
public import WitsBenchmark.PracRiseTop030
public import WitsBenchmark.BWWidthTab

@[expose] public section

namespace Wits.Gaussian.Local.Low.Incoming.Sharp
set_option maxRecDepth 48000
set_option maxHeartbeats 660000000
set_option Elab.async false

open MeasureTheory ProbabilityTheory Set
open Parameters Trace
noncomputable section

theorem quad_mono (a b : ℤ) {x y : ℤ} (hx : 0 ≤ x) (hy : x ≤ y) :
    quad a b y ≤ quad a b x := by
  by_cases h : 0 < a ∧ b < 0 ∧ -b*10000 ≤ 2*a*x
  · have hl : 0 < a ∧ b < 0 ∧ -b*10000 ≤ 2*a*y :=
      ⟨h.1,h.2.1,h.2.2.trans (mul_le_mul_of_nonneg_left hy (by have := h.1; positivity))⟩
    rw [quad,if_pos hl,quad,if_pos h]
  conv_rhs => rw [quad,if_neg h]
  apply le_min
  · have h0 := Incoming.minimum (N:=a) (M:=b) (J₀:=y) (v:=0)
      ⟨le_rfl,by exact_mod_cast (hx.trans hy)⟩
    simp only [zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,mul_zero,add_zero] at h0
    exact_mod_cast h0
  have h0 := Incoming.minimum (N:=a) (M:=b) (J₀:=y) (v:=x)
    ⟨by exact_mod_cast hx,by exact_mod_cast hy⟩
  rw [mul_right_comm (b:ℝ) 10000] at h0
  exact_mod_cast h0

def old : List ℤ := [3971, 3997, 4023, 4050, 4077, 4105, 4133, 4162, 4191, 4221, 4251, 4282, 4314, 4346, 4378, 4412, 4446, 4481, 4516, 4553, 4590, 4628, 4667, 4707, 4747, 4789, 4832, 4875, 4920, 4966, 5013, 5062, 5112, 5163, 5216, 5269, 5325, 5382, 5441, 5501, 5564, 5628, 5694, 5763, 5833, 5906, 5982, 6064, 6151, 6245, 6345, 6454, 6570, 6694, 6823, 6958, 7098, 7244, 7397, 7558, 7728, 7907, 8097, 8298, 8512, 8740, 8984, 9244, 9523, 9823, 10146, 10494, 10869, 11275, 11715, 12182, 12662, 13155, 13661, 14178, 14707, 15246, 15796, 16356, 16925, 17501, 18085, 18676, 19271, 19871, 20475, 21081, 21687, 22294, 22900, 23504, 24105, 24706, 25312, 25921, 26534, 27150, 27769, 28390, 29013, 29638, 30265, 30893, 31522, 32153, 32784, 33415, 34047, 34679, 35311, 35943, 36575, 37206, 37837, 38467, 39096, 39725, 40353, 40981, 41607, 42232, 42856, 43480, 44102]

theorem lead_better (i : ℤ) :
    0 ≤ lead chart i ∧ lead chart i ≤ lead old i := by
  have h : (List.range 129).all (fun n =>
      decide (0 ≤ chart[n]?.getD 0 ∧ chart[n]?.getD 0 ≤ old[n]?.getD 0)) = true :=
    by decide +kernel
  unfold lead
  split
  next hi => exact of_decide_eq_true (List.all_eq_true.mp h _ (List.mem_range.mpr (by omega)))
  omega

theorem knots_better (b : Region) (c : Tune) (i j a z : ℤ) :
    knotCost b c i j a (lead old i) z ≤ knotCost b c i j a (lead chart i) z := by
  have hs := lead_better i
  unfold knotCost
  exact min_le_min (quad_mono _ _ hs.1 hs.2) le_rfl

theorem costs_better (b : Region) (c : Tune) (j : ℕ) (l : List ℕ) :
    (l.map (area old b c j)).sum ≤ (l.map (area chart b c j)).sum := by
  induction l with
  | nil => exact le_rfl
  | cons n l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact add_le_add (add_le_add (knots_better ..) (knots_better ..)) ih

theorem raise {a d : ℤ} {c : Tune} {j : ℕ} {v w : ℤ}
    (h : valid old ⟨5000,1100,25,30⟩ c j v = true)
    (hr : (w-v)*800 ≤ 64*(min (a*c.eta) (d*c.eta)-min (25*c.eta) (30*c.eta))) :
    valid chart ⟨5000,1100,a,d⟩ c j w = true := by
  have ht : 0 ≤ total := by decide +kernel
  have hs : regionSum old ⟨5000,1100,25,30⟩ c j 560 ≤
      regionSum chart ⟨5000,1100,a,d⟩ c j 560 := costs_better ⟨5000,1100,25,30⟩ c j _
  obtain ⟨h1,h2,h3,h4,h5⟩ := of_decide_eq_true h
  apply decide_eq_true
  refine ⟨h1,h2,h3,h4,?_⟩
  change (v + 1 - 10000)*800*total ≤ 100000*regionSum old ⟨5000,1100,25,30⟩ c j 560 +
    64*min (25*c.eta) (30*c.eta)*total at h5
  change (w + 1 - 10000)*800*total ≤ 100000*regionSum chart ⟨5000,1100,a,d⟩ c j 560 +
    64*min (a*c.eta) (d*c.eta)*total
  linarith only [hs,h5,mul_le_mul_of_nonneg_right hr ht]

end
end Wits.Gaussian.Local.Low.Incoming.Sharp

namespace Wits.Gaussian.Local.Low.Incoming.Sharp
set_option maxRecDepth 48000
set_option maxHeartbeats 660000000
set_option Elab.async false

open MeasureTheory ProbabilityTheory Set
open Parameters Trace
noncomputable section

theorem rise30_0 : valid chart ⟨5000,1100,30,39⟩ ⟨-463,258,833⟩ 0 5082 = true :=
  raise knot25_0 (by decide +kernel)

theorem rise30_1 : valid chart ⟨5000,1100,30,39⟩ ⟨-307,216,736⟩ 1 5096 = true :=
  raise knot25_1 (by decide +kernel)

theorem rise30_2 : valid chart ⟨5000,1100,30,39⟩ ⟨-270,216,736⟩ 2 4993 = true :=
  raise knot25_2 (by decide +kernel)

theorem rise30_3 : valid chart ⟨5000,1100,30,39⟩ ⟨-235,216,736⟩ 3 4887 = true :=
  raise knot25_3 (by decide +kernel)

theorem rise30_4 : valid chart ⟨5000,1100,30,39⟩ ⟨-202,216,736⟩ 4 4782 = true :=
  raise knot25_4 (by decide +kernel)

theorem rise30_5 : valid chart ⟨5000,1100,30,39⟩ ⟨-172,216,736⟩ 5 4680 = true :=
  raise knot25_5 (by decide +kernel)

theorem rise30_6 : valid chart ⟨5000,1100,30,39⟩ ⟨-142,216,736⟩ 6 4572 = true :=
  raise knot25_6 (by decide +kernel)

theorem rise30_7 : valid chart ⟨5000,1100,30,39⟩ ⟨-115,216,736⟩ 7 4469 = true :=
  raise knot25_7 (by decide +kernel)

theorem rise30_8 : valid chart ⟨5000,1100,30,39⟩ ⟨-90,216,736⟩ 8 4362 = true :=
  raise knot25_8 (by decide +kernel)

theorem rise30_9 : valid chart ⟨5000,1100,30,39⟩ ⟨-66,216,736⟩ 9 4253 = true :=
  raise knot25_9 (by decide +kernel)

theorem rise30_10 : valid chart ⟨5000,1100,30,39⟩ ⟨-44,216,736⟩ 10 4143 = true :=
  raise knot25_10 (by decide +kernel)

theorem rise30_11 : valid chart ⟨5000,1100,30,39⟩ ⟨-23,216,736⟩ 11 4032 = true :=
  raise knot25_11 (by decide +kernel)

theorem path30 : Route chart ⟨5000,1100,30,39⟩ 39438 14 ⟨314,291,131⟩ 4006 126148 := by
  have h0 := start_run (q:=39438) rise30_0 (by decide +kernel)
  have h1 := move_run h0 rise30_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 rise30_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 rise30_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 rise30_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 rise30_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 rise30_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 rise30_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 rise30_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 rise30_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 rise30_10 (by decide +kernel) (by decide +kernel)
  have h11 := move_run h10 rise30_11 (by decide +kernel) (by decide +kernel)
  have h12 := move_run h11 rise30_12 (by decide +kernel) (by decide +kernel)
  have h13 := move_run h12 rise30_13 (by decide +kernel) (by decide +kernel)
  have h14 := move_run h13 rise30_14 (by decide +kernel) (by decide +kernel)
  exact h14

theorem slope30 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (6.4:ℝ) 72) (hd : T r-r ∈ Icc (3.0:ℝ) 3.9)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 5 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.39438 0.483 := by
  have ha := use_heights _ (Rise.physical30 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.nodes30.map Rise.Attempt.c = chart := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨5000,1100,30,39⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨5000,1100,30,39⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨5000,1100,30,39⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.39438:ℝ) = hurdle 39438 by norm_num [hurdle]]
  exact finish_run path30 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

theorem rise39_0 : valid chart ⟨5000,1100,39,44⟩ ⟨-463,258,833⟩ 0 4897 = true :=
  raise knot25_0 (by decide +kernel)

theorem rise39_1 : valid chart ⟨5000,1100,39,44⟩ ⟨-307,216,736⟩ 1 4974 = true :=
  raise knot25_1 (by decide +kernel)

theorem rise39_2 : valid chart ⟨5000,1100,39,44⟩ ⟨-270,216,736⟩ 2 4885 = true :=
  raise knot25_2 (by decide +kernel)

theorem rise39_3 : valid chart ⟨5000,1100,39,44⟩ ⟨-235,216,736⟩ 3 4793 = true :=
  raise knot25_3 (by decide +kernel)

theorem rise39_4 : valid chart ⟨5000,1100,39,44⟩ ⟨-202,216,736⟩ 4 4701 = true :=
  raise knot25_4 (by decide +kernel)

theorem rise39_5 : valid chart ⟨5000,1100,39,44⟩ ⟨-172,216,736⟩ 5 4611 = true :=
  raise knot25_5 (by decide +kernel)

theorem rise39_6 : valid chart ⟨5000,1100,39,44⟩ ⟨-142,216,736⟩ 6 4515 = true :=
  raise knot25_6 (by decide +kernel)

theorem rise39_7 : valid chart ⟨5000,1100,39,44⟩ ⟨-115,216,736⟩ 7 4423 = true :=
  raise knot25_7 (by decide +kernel)

theorem rise39_8 : valid chart ⟨5000,1100,39,44⟩ ⟨-90,216,736⟩ 8 4326 = true :=
  raise knot25_8 (by decide +kernel)

theorem rise39_9 : valid chart ⟨5000,1100,39,44⟩ ⟨-66,216,736⟩ 9 4227 = true :=
  raise knot25_9 (by decide +kernel)

theorem rise39_10 : valid chart ⟨5000,1100,39,44⟩ ⟨-44,216,736⟩ 10 4125 = true :=
  raise knot25_10 (by decide +kernel)

theorem rise39_11 : valid chart ⟨5000,1100,39,44⟩ ⟨-23,216,736⟩ 11 4023 = true :=
  raise knot25_11 (by decide +kernel)

theorem path39 : Route chart ⟨5000,1100,39,44⟩ 39438 16 ⟨333,338,63⟩ 4051 142266 := by
  have h0 := start_run (q:=39438) rise39_0 (by decide +kernel)
  have h1 := move_run h0 rise39_1 (by decide +kernel) (by decide +kernel)
  have h2 := move_run h1 rise39_2 (by decide +kernel) (by decide +kernel)
  have h3 := move_run h2 rise39_3 (by decide +kernel) (by decide +kernel)
  have h4 := move_run h3 rise39_4 (by decide +kernel) (by decide +kernel)
  have h5 := move_run h4 rise39_5 (by decide +kernel) (by decide +kernel)
  have h6 := move_run h5 rise39_6 (by decide +kernel) (by decide +kernel)
  have h7 := move_run h6 rise39_7 (by decide +kernel) (by decide +kernel)
  have h8 := move_run h7 rise39_8 (by decide +kernel) (by decide +kernel)
  have h9 := move_run h8 rise39_9 (by decide +kernel) (by decide +kernel)
  have h10 := move_run h9 rise39_10 (by decide +kernel) (by decide +kernel)
  have h11 := move_run h10 rise39_11 (by decide +kernel) (by decide +kernel)
  have h12 := move_run h11 rise39_12 (by decide +kernel) (by decide +kernel)
  have h13 := move_run h12 rise39_13 (by decide +kernel) (by decide +kernel)
  have h14 := move_run h13 rise39_14 (by decide +kernel) (by decide +kernel)
  have h15 := move_run h14 rise39_15 (by decide +kernel) (by decide +kernel)
  have h16 := move_run h15 rise39_16 (by decide +kernel) (by decide +kernel)
  exact h16

theorem slope39 {p : Parameters} {T : ℝ → ℝ} {r : ℝ}
    (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (6.4:ℝ) 72) (hd : T r-r ∈ Icc (3.9:ℝ) 4.4)
    (hv : R (p.fit T) (T r) ≤ 0.24) (hj : 5 ≤ T r-leftSignal T r) :
    Rising (R (p.fit T)) r (T r) 0.39438 0.483 := by
  have ha := use_heights _ (Rise.physical30 ht hp hk hr.1 (by linarith only [hd.1]) hv)
  have he : Rise.nodes30.map Rise.Attempt.c = chart := by decide +kernel
  rw [he] at ha
  have h0 : size (⟨5000,1100,39,44⟩ : Region).jump ≤ T r-leftSignal T r := by
    norm_num [size];linarith only [hj]
  have h1 : T r-r ∈ band ⟨5000,1100,39,44⟩ := by
    norm_num [band,mem_Icc];constructor <;> linarith only [hd.1,hd.2]
  have h2 := fill_region ht hp hk ⟨by linarith only [hr.1],hr.2⟩
    (by linarith only [hd.1]) hv (b:=⟨5000,1100,39,44⟩) (by norm_num [spacing])
    (by norm_num [conditions,size]) h0 ha
  rw [show (0.39438:ℝ) = hurdle 39438 by norm_num [hurdle]]
  exact finish_run path39 (by decide +kernel) (by decide +kernel)
    (by norm_num [coord]) ht hk h2 h0 h1

end
end Wits.Gaussian.Local.Low.Incoming.Sharp

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterMix
public import WitsBenchmark.V14SavingOuterOmitted

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
open Central

def obs (n : ℕ) : ℝ := 1.5+(n:ℝ)*0.01

theorem obs_lo (n : ℕ) : 1.5 ≤ obs n := by
  unfold obs
  exact le_add_of_nonneg_right (by positivity)

theorem next_obs (n : ℕ) : obs (n+1) = obs n+0.01 := by
  unfold obs
  rw [Nat.cast_succ]
  ring


open Saving.Near
variable {A Q L U : ℝ}

def coverB (v y : ℝ) := bell (max 0 (max (y-v) (v-(y+0.01))))

def obsCap (d v U B y : ℝ) :=
  if max (2/y) 0.61 < v*B/(U+B) then v^2*harm U B else (v+d)^2*harm U B

def obsTable (d v : ℝ) (U B : ℝ → ℝ) :=
  (∑ i ∈ Finset.range 1650, 0.01*obsCap d v (U (obs i)) (B (obs i)) (obs i)) +
    debit (v-1.5) + debit (18-v)

theorem obs_point (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hr : a-r ≤ L) (hQ : Q ≤ 5.75) (hi : IncomingData T (R (p.fit T)) r a)
    (ho : Reach T (R (p.fit T)) a q) (hd : RadiusOK a (a-r) d)
    (hc : 1.5 ≤ y) (hv : 1.15 ≤ v) (hz : z ∈ Icc y (y+0.01))
    (hU : envelope p A Q L y ≤ U) (hB : coverB v y ≤ B) :
    observation_loss p T (a+q) a v z ≤ obsCap d v U B y := by
  have hb := branch_mix ht hp ha hq hr hQ hi ho hd hz.1 hc hv hU
    ((Geo.observation_box hz).trans hB)
  dsimp only [obsCap,observation_loss]
  split
  · exact hb.2 (le_of_lt (by assumption))
  exact hb.1

theorem obs_sum {C : ℝ → ℝ} (hi : Integrable f)
    (hb : ∀ y, 1.5 ≤ y → ∀ z ∈ Icc y (y+0.01), f z ≤ C y) (n : ℕ) :
    (∫ x in (1.5:ℝ)..obs n, f x) ≤ ∑ i ∈ Finset.range n, 0.01*C (obs i) := by
  induction n with
  | zero => simp [obs]
  | succ n ih =>
    rw [next_obs,Finset.sum_range_succ,← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=obs n)) hi.intervalIntegrable]
    refine add_le_add ih ?_
    have hh := intervalIntegral.integral_mono_on (by linarith : obs n ≤ obs n+0.01)
      hi.intervalIntegrable intervalIntegrable_const (hb _ (obs_lo n))
    rwa [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at hh

theorem obs_total {C : ℝ → ℝ} (h0 : ∀ z, 0 ≤ f z)
    (hb : ∀ y, 1.5 ≤ y → ∀ z ∈ Icc y (y+0.01), f z ≤ C y)
    (hl : (∫ x in Iio (1.5:ℝ), f x) ≤ l) (hu : (∫ x in Ioi (18:ℝ), f x) ≤ u) :
    (∫ x, f x) ≤ (∑ i ∈ Finset.range 1650, 0.01*C (obs i)) + l + u := by
  by_cases hi : Integrable f
  · have hh := obs_sum hi hb 1650
    rw [show obs 1650=18 by norm_num [obs],intervalIntegral.integral_of_le (by norm_num)] at hh
    have he := integral_add_compl (s:=Iic (1.5:ℝ)) measurableSet_Iic hi
    have hs : Ioi (1.5:ℝ) = Ioc 1.5 18 ∪ Ioi 18 := by
      ext x
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · intro h
        rcases le_or_gt x 18 with h1|h1
        · exact Or.inl ⟨h,h1⟩
        exact Or.inr h1
      rintro (⟨h,_⟩|h) <;> linarith
    have hd : Disjoint (Ioc (1.5:ℝ) 18) (Ioi 18) :=
      disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx.2 hy)
    rw [compl_Iic,integral_Iic_eq_integral_Iio,hs,setIntegral_union hd measurableSet_Ioi
      hi.integrableOn hi.integrableOn] at he
    linarith only [he,hl,hh,hu]
  rw [integral_undef hi]
  have hh : 0 ≤ (∑ i ∈ Finset.range 1650, 0.01*C (obs i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num)
      ((h0 (obs i)).trans (hb _ (obs_lo i) _ ⟨le_rfl,by linarith⟩))
  exact add_nonneg (add_nonneg hh ((integral_nonneg h0).trans hl)) ((integral_nonneg h0).trans hu)


theorem obs_upper {U B : ℝ → ℝ} (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5)
    (ha : a ≤ A) (hc : a ≤ 41) (hq : q ≤ Q) (hr : a-r ≤ L) (hQ : Q ≤ 5.75)
    (hi : IncomingData T (R (p.fit T)) r a) (ho : Reach T (R (p.fit T)) a q)
    (hd : RadiusOK a (a-r) d) (hv : v ∈ Icc (5:ℝ) 10)
    (hU : ∀ y, 1.5 ≤ y → envelope p A Q L y ≤ U y) (hB : ∀ y, 1.5 ≤ y → coverB v y ≤ B y) :
    (∫ z, harm (Packet.P p.source (Iic (a+q)) T z) (φ (a+v) z) *
      (a+v-Packet.H p.source (Iic (a+q)) T z)^2) ≤ obsTable d v U B := by
  rw [← integral_add_left_eq_self _ a]
  have h1 : 5.5 ≤ a+q := by linarith only [hi.first,ho.lower]
  have he : |a| ≤ 41 := abs_le.mpr ⟨by linarith only [hi.first],hc⟩
  exact obs_total (C:=fun y => obsCap d v (U y) (B y) y) (loss_nonnegative ht (a+q) a v)
    (fun y h _ hz => obs_point ht hp ha hq hr hQ hi ho hd h (by linarith only [hv.1]) hz
      (hU y h) (hB y h))
    (below_tail ht hk hp h1 he hv) (above_tail ht hk hp h1 he hv)


end Wits.Gaussian.V14.Geo.OuterTrial

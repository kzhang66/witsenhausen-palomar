/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingFrontMix

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo.Opening
open Parameters Local Local.Low TableBound Real
set_option maxHeartbeats 2000000
variable {h : ℝ → ℝ} {a b r q d z l e m t w B : ℝ}
open Trace Packet
variable {u v x y s : ℝ} {p : Parameters} {T f : ℝ → ℝ}
variable {A Q θ : ℝ}
def obs (n : ℕ) : ℝ := 1.5+(n:ℝ)*0.005

theorem obs_lo (n : ℕ) : 1.5 ≤ obs n := by
  unfold obs
  exact le_add_of_nonneg_right (by positivity)

theorem next_obs (n : ℕ) : obs (n+1) = obs n+0.005 := by
  unfold obs
  rw [Nat.cast_succ]
  ring

def obsCap (p : Parameters) (A Q v y : ℝ) :=
  let U := envelope p A Q y
  let B := bell (max 0 (max (y-v) (v-(y+0.005))))
  if max (2/y) 0.5 ≤ v*B/(U+B) then v^2*harm U B else (v+0.176)^2*harm U B

def obsTable (p : Parameters) (A Q v : ℝ) :=
  (∑ i ∈ Finset.range 2500, 0.005*obsCap p A Q v (obs i)) + debit (v-1.5) + debit (14-v)

theorem obs_point (ht : T ∈ p.canonical) (hp : p.σ=5) (ha : a ≤ A) (hq : q ≤ Q)
    (hQ : Q ≤ 4.2) (h0 : a ∈ Icc (4:ℝ) 11.4) (h1 : 1.5 ≤ q)
    (hw : Saving.Front.Window T a q) (hc : 1.5 ≤ y) (hv : 6.19 ≤ v)
    (hz : z ∈ Icc y (y+0.005)) :
    observation_loss p T (a+q) a v z ≤ obsCap p A Q v y := by
  have hb := branch_mix ht hp ha hq hQ h0 h1 hw hz.1 hc hv (observation_box hz)
  dsimp only [obsCap,observation_loss]
  split
  · exact hb.2 (by assumption)
  exact hb.1

theorem obs_sum {C : ℝ → ℝ} (hi : Integrable f)
    (hb : ∀ y, 1.5 ≤ y → ∀ z ∈ Icc y (y+0.005), f z ≤ C y) (n : ℕ) :
    (∫ x in (1.5:ℝ)..obs n, f x) ≤ ∑ i ∈ Finset.range n, 0.005*C (obs i) := by
  induction n with
  | zero => simp [obs]
  | succ n ih =>
    rw [next_obs,Finset.sum_range_succ,← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=obs n)) hi.intervalIntegrable]
    refine add_le_add ih ?_
    have hh := intervalIntegral.integral_mono_on (by linarith : obs n ≤ obs n+0.005)
      hi.intervalIntegrable intervalIntegrable_const (hb _ (obs_lo n))
    rwa [intervalIntegral.integral_const,add_sub_cancel_left,smul_eq_mul] at hh

theorem obs_total {C : ℝ → ℝ} (h0 : ∀ z, 0 ≤ f z)
    (hb : ∀ y, 1.5 ≤ y → ∀ z ∈ Icc y (y+0.005), f z ≤ C y)
    (hl : (∫ x in Iio (1.5:ℝ), f x) ≤ l) (hu : (∫ x in Ioi (14:ℝ), f x) ≤ u) :
    (∫ x, f x) ≤ (∑ i ∈ Finset.range 2500, 0.005*C (obs i)) + l + u := by
  by_cases hi : Integrable f
  · have hh := obs_sum hi hb 2500
    rw [show obs 2500=14 by norm_num [obs],intervalIntegral.integral_of_le (by norm_num)] at hh
    have he := integral_add_compl (s:=Iic (1.5:ℝ)) measurableSet_Iic hi
    have hs : Ioi (1.5:ℝ) = Ioc 1.5 14 ∪ Ioi 14 := by
      ext x
      simp only [mem_union,mem_Ioc,mem_Ioi]
      constructor
      · intro h
        rcases le_or_gt x 14 with h1|h1
        · exact Or.inl ⟨h,h1⟩
        exact Or.inr h1
      rintro (⟨h,_⟩|h) <;> linarith
    have hd : Disjoint (Ioc (1.5:ℝ) 14) (Ioi 14) :=
      disjoint_left.mpr (fun _ hx hy => not_lt.mpr hx.2 hy)
    rw [compl_Iic,integral_Iic_eq_integral_Iio,hs,setIntegral_union hd measurableSet_Ioi
      hi.integrableOn hi.integrableOn] at he
    linarith only [he,hl,hh,hu]
  rw [integral_undef hi]
  have hh : 0 ≤ (∑ i ∈ Finset.range 2500, 0.005*C (obs i)) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by norm_num)
      ((h0 (obs i)).trans (hb _ (obs_lo i) _ ⟨le_rfl,by linarith⟩))
  exact add_nonneg (add_nonneg hh ((integral_nonneg h0).trans hl)) ((integral_nonneg h0).trans hu)

theorem obs_upper (ht : T ∈ p.canonical) (hk : p.k=0.2) (hp : p.σ=5) (ha : a ≤ A)
    (hq : q ≤ Q) (hQ : Q ≤ 4.2) (h0 : a ∈ Icc (4:ℝ) 11.4) (h1 : 1.5 ≤ q)
    (hw : Saving.Front.Window T a q) (hv : v ∈ Icc (6.19:ℝ) 7.4) :
    (∫ z, harm (Packet.P p.source (Iic (a+q)) T z) (φ (a+v) z) *
      (a+v-Packet.H p.source (Iic (a+q)) T z)^2) ≤ obsTable p A Q v := by
  rw [← integral_add_left_eq_self _ a]
  have hr : 5.5 ≤ a+q := by linarith [h0.1]
  have he : |a| ≤ 11.4 := abs_le.mpr ⟨by linarith [h0.1],h0.2⟩
  exact obs_total (C:=obsCap p A Q v) (loss_nonnegative ht (a+q) a v)
    (fun _ hc _ hz => obs_point ht hp ha hq hQ h0 h1 hw hc hv.1 hz)
    (below_tail ht hk hp hr he hv) (above_tail ht hk hp hr he hv)

end Wits.Gaussian.V14.Geo.Opening

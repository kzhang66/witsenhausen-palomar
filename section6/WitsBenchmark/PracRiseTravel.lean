/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseEndpoint
public import WitsBenchmark.PracWayTransport

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Rise
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Numbers Parameters Trace
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

def allowed (K L J s v : ℝ) :=
  0 ≤ v ∧ (v ≤ max 0.06 (s/K) ∨ (J ≤ s ∧ 3.4 ≤ v) ∨ L ≤ s)

def cover (K L J z c s b : ℝ) := ∀ v, allowed K L J s v → heightScore c z v ≤ b

theorem physical (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hrow : TravelSpec V a b j) (hr : R (p.fit T) (T r) ≤ V)
    (hd : 1.5 ≤ T r-r) (he : e ≤ min (T r-r) 4.6-1.5)
    (hK : 0 < K) (ha : K ≤ a+0.28*e) (hb : L ≤ b+0.65*e) (hj : J ≤ j+0.8*e)
    (hs : 0 ≤ s) : allowed K L J s (T (r+s)-T r) := by
  let v := T (r+s)-T r
  have hv : 0 ≤ v :=
    sub_nonneg.mpr (mono_choice p.Kpos (Remote.canonical_policy ht).opt (le_add_of_nonneg_right hs))
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hg := Probe.eq_S4_5 ht hrow (ho r) (s:=s) (d:=v) (by rw [show T r+v=T (r+s) by unfold v;ring];exact ho _) hr hd
  dsimp only at hg
  refine ⟨hv,?_⟩
  rcases le_total v 0.06 with h|h
  · exact .inl (le_max_of_le_left h)
  rcases le_total v 1.47 with hh|hh
  · rcases min_le_iff.mp (hg.1 ⟨h,hh⟩) with h1 | h1
    · left
      apply le_max_of_le_right
      rw [le_div_iff₀ hK]
      exact le_trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_right (by linarith only [ha,he]) hv) h1
    exact .inr (.inr (by linarith only [h1,hb,he]))
  rcases le_total v 3.4 with h1|h1
  · exact .inr (.inr (by linarith only [hg.2.1 ⟨hh,h1⟩,hb,he]))
  exact .inr (.inl ⟨by linarith only [hg.2.2 h1,hj,he],h1⟩)

def cut (K L J c : ℝ) := min (K*c) (min L J)

theorem before_cut (hk : 0 < K) (hc : 0.06 ≤ c) (hs : s < cut K L J c)
    (hv : allowed K L J s v) : heightScore c z v ≤ 0 := by
  obtain ⟨h1,h2,h3⟩ := show s < K*c ∧ s < L ∧ s < J by simpa [cut] using hs
  have h : v ≤ c := by
    rcases hv.2 with h|h|h
    · exact le_trans h (max_le hc ((div_le_iff₀ hk).mpr (by linarith only [h1])))
    · exact (not_le.mpr h3 h.1).elim
    exact (not_le.mpr h2 h).elim
  exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (Real.exp_pos _).le

theorem cover_nonneg (hk : 0 < K) (hc : 0 ≤ c) (hs : cut K L J c ≤ t)
    (hb : cover K L J z c t b) : 0 ≤ b := by
  have pos (v : ℝ) (hv : c ≤ v) (h : allowed K L J t v) :=
    le_trans (show 0 ≤ heightScore c z v from mul_nonneg (sub_nonneg.mpr hv) (Real.exp_pos _).le)
      (hb v h)
  rcases min_le_iff.mp hs with h|h
  · exact pos c le_rfl ⟨hc,.inl (le_max_of_le_right ((le_div_iff₀ hk).mpr (by linarith only [h])))⟩
  rcases min_le_iff.mp h with h|h
  · exact pos c le_rfl ⟨hc,.inr (.inr h)⟩
  exact pos (max c 3.4) (le_max_left ..)
    ⟨hc.trans (le_max_left ..),.inr (.inl ⟨h,le_max_right ..⟩)⟩

end Wits.Gaussian.Local.Low.Rise

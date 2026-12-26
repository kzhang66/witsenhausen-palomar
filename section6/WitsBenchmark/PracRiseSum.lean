/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseBin
public import WitsBenchmark.PracRiseAverage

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

variable {U : Band} {W : Attempt}

def span (U : Band) (T : ℝ → ℝ) (r : ℝ) :=
  ∀ s, 0 ≤ s → allowed (read U.k) (read U.l) (read U.j) s (T (r+s)-T r)

def data (p : Parameters) (T : ℝ → ℝ) (r : ℝ) (W : Attempt) :=
  integrand p T r (read W.z) (read W.c)

def mass (p : Parameters) (r : ℝ) (U : Band) (W : Attempt) :=
  factor p r (read U.base) (cut (read U.k) (read U.l) (read U.j) (read W.c))

theorem apply_trial (hp : p.σ=5) (hr : read U.base ≤ r) (h : Trial U W) (ha : span U T r)
    (hs : 0 ≤ s) (ht : s ≤ t)
    (hh : ∀ v, allowed (read U.k) (read U.l) (read U.j) t v →
      kernel (read U.base) s * heightScore (read W.c) (read W.z) v ≤ b) :
    data p T r W s ≤ mass p r U W * b := by
  have he : cover (read U.k) (read U.l) (read U.j) (read W.z) (read W.c) t
      (b / kernel (read U.base) s) :=
    fun v hv => (le_div_iff₀ (kernel_pos ..)).mpr (by rw [mul_comm];exact hh v hv)
  have hh' := use_cover hp hr (read_pos.mpr h.rate) (read_cost h) ht (ha s hs) he
  rw [mul_div_cancel₀ _ (kernel_pos ..).ne'] at hh'
  exact hh'

theorem running (ht : T ∈ p.canonical) (hp : p.σ=5) (hr : read U.base ≤ r)
    (h : Trial U W) (ha : span U T r) (n : ℕ) :
    (∫ s in (0:ℝ)..mark n, data p T r W s) ≤ mass p r U W * val (sumTop U W n)/20 := by
  have hi : Integrable (data p T r W) := (average ht _ _ _).1
  induction n with
  | zero => simp [mark_eq,val,sumTop]
  | succ n ih =>
    have h0 : 0 ≤ mark n := by rw [mark_eq];positivity
    have h1 : mark (n+1)-mark n = 1/20 := by rw [mark_eq,mark_eq];push_cast;ring
    have he : sumTop U W (n+1) = sumTop U W n + sumCell U W n := by
      simp [sumTop,List.range_succ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hi.intervalIntegrable (b:=mark n)) hi.intervalIntegrable,he,
      show ∀ a b, val (a+b) = val a + val b by intros;unfold val;rw [Int.cast_add,add_div],
      mul_add,add_div]
    apply add_le_add ih
    have he' : (∫ _s in (mark n)..(mark (n+1)), mass p r U W * val (sumCell U W n)) =
        mass p r U W * val (sumCell U W n)/20 := by
      rw [intervalIntegral.integral_const,h1,smul_eq_mul];ring
    rw [← he']
    apply intervalIntegral.integral_mono_on (by linarith only [h1]) hi.intervalIntegrable
      intervalIntegrable_const
    exact fun s hs => apply_trial hp hr h ha (h0.trans hs.1) hs.2 (fun _ hv => bin h hs hv)

end Wits.Gaussian.Local.Low.Rise

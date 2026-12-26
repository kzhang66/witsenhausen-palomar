/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRiseSum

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
def last (U : Band) (W : Attempt) := val (ray W.z W.c W.allL 0 (offset U 90000))

theorem ray_last (h : Trial U W) (hv : 0 ≤ v) :
    kernel (read U.base) 9 * heightScore (read W.c) (read W.z) v ≤ last U W :=
  ray_cover h.right h.allExp (le_trans (by norm_num [read]) hv)
    (lt_of_lt_of_le (by decide) h.base) (by decide) (by norm_num [read])

theorem end_ray (h : Trial U W) (hv : 0 ≤ v) (hs : 9 ≤ s) :
    kernel (read U.base) s * heightScore (read W.c) (read W.z) v ≤ last U W * tail 9 s := by
  have h1 : 0 ≤ last U W := by
    have hh := ray_last h (show 0 ≤ read W.c by linarith only [read_cost h])
    simpa [heightScore] using hh
  have ht : 0 < tail 9 s := Real.exp_pos _
  rcases le_total (heightScore (read W.c) (read W.z) v) 0 with hp|hp
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (kernel_pos ..).le hp) (mul_nonneg h1 ht.le)
  have hk := kernel_end (a:=read U.base) (by linarith only [read_base h]) hs
  apply le_trans (mul_le_mul_of_nonneg_right hk hp)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right (ray_last h hv) ht.le

theorem final_integral (ht : T ∈ p.canonical) (hp : p.σ=5) (hr : read U.base ≤ r)
    (h : Trial U W) (ha : span U T r) :
    (∫ s in Ioi (9:ℝ), data p T r W s) ≤ mass p r U W * (last U W*2) := by
  have hi : Integrable (data p T r W) := (average ht _ _ _).1
  obtain ⟨hv,he⟩ := end_integral 9
  have he' : (∫ s in Ioi (9:ℝ), mass p r U W * (last U W*tail 9 s)) =
      mass p r U W * (last U W*2) := by rw [integral_const_mul,integral_const_mul,he]
  rw [← he']
  apply integral_mono_ae hi.integrableOn ((hv.const_mul _).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have hh : 9 ≤ s := le_of_lt hs
  exact apply_trial hp hr h ha ((by norm_num : (0:ℝ) ≤ 9).trans hh) le_rfl
    (fun _ hm => end_ray h hm.1 hh)

theorem global_height (ht : T ∈ p.canonical) (hp : p.σ=5) (hr : read U.base ≤ r)
    (h : Trial U W) (ha : span U T r) :
    p.fit T (T r+read W.z)-T r ≤ read W.c := by
  have hi : Integrable (data p T r W) := (average ht _ _ _).1
  apply height ht (by linarith only [read_cost h])
  change (∫ s in Ioi (0:ℝ), data p T r W s) ≤ 0
  have h1 := running ht hp hr h ha 180
  rw [show mark 180 = 9 by norm_num [mark_eq],intervalIntegral.integral_of_le (by norm_num)] at h1
  have h2 := final_integral ht hp hr h ha
  have h3 : Ioi (0:ℝ) = Ioc (0:ℝ) 9 ∪ Ioi 9 := by
    ext x
    simp only [mem_Ioi,mem_union,mem_Ioc]
    constructor
    · intro hx
      rcases le_or_gt x 9 with hx'|hx'
      · exact .inl ⟨hx,hx'⟩
      exact .inr hx'
    rintro (⟨hx,_⟩|hx)
    · exact hx
    linarith only [hx]
  have h4 : Disjoint (Ioc (0:ℝ) 9) (Ioi 9) :=
    disjoint_left.mpr (fun _ hx hy => (not_lt.mpr hx.2) hy)
  rw [h3,setIntegral_union h4 measurableSet_Ioi hi.integrableOn hi.integrableOn]
  apply le_trans (add_le_add h1 h2)
  have h5 : val (sumTop U W 180) + 40*last U W ≤ 0 := by
    have h6 : (sumTop U W 180:ℝ)+40*(ray W.z W.c W.allL 0 (offset U 90000):ℝ) ≤ 0 :=
      by exact_mod_cast h.sum
    unfold last val
    linarith only [h6]
  have h7 : 0 ≤ mass p r U W := factor_nonneg ..
  linarith only [mul_nonpos_of_nonneg_of_nonpos h7 h5]

end Wits.Gaussian.Local.Low.Rise

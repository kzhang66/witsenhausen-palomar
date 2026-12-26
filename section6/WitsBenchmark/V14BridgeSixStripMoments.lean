/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSixStripDensity
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
variable {T h : ℝ → ℝ} {u x y z : ℝ}

open Central
theorem signs (i : Fin 6) :
    0 < width i ∧ width i < cut i ∧ 0 < highD i := by
  fin_cases i <;> norm_num [cut,width,highD,pc1,pc2,pc3,pc4,pc5,pc6,Matrix.cons_val]

def bill (d : Fin 6 → ℝ) (j : ℕ) := 2 * ∑ i : Fin 6, d i * (width i)^(j+1)
def rounded (j : ℕ) := bill (fun i => dens classical (cut i - width i)) j
theorem table (j : ℕ) : rounded j ∈ Icc (bill lowD j) (bill highD j) :=
  ⟨mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
     mul_le_mul_of_nonneg_right (density_checks i).1 (pow_nonneg (signs i).1.le _))) (by norm_num),
   mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun i _ =>
     mul_le_mul_of_nonneg_right (density_checks i).2 (pow_nonneg (signs i).1.le _))) (by norm_num)⟩

/-- Replacing the unrounded input by the displayed ceilings increases
the three budgets beyond the published intermediate thresholds. -/
theorem audit_widths :
    1.57e-10 < rounded 0 ∧ 1.63e-19 < rounded 1 ∧ 2.01e-27 < rounded 2 ∧
    bill highD 0 < 1.59e-10 ∧ bill highD 1 < 1.67e-19 ∧ bill highD 2 < 2.09e-27 := by
  refine ⟨lt_of_lt_of_le ?_ (table 0).1,lt_of_lt_of_le ?_ (table 1).1,
    lt_of_lt_of_le ?_ (table 2).1,?_,?_,?_⟩ <;>
    norm_num [bill,Fin.sum_univ_succ,width,lowD,highD,Matrix.cons_val]

theorem high_on {i : Fin 6} (h : cut i-width i ≤ |x|) : dens classical x ≤ highD i := by
  apply le_trans _ (density_checks i).2
  rw [Wits.Gaussian.V14.density_identity,Wits.Gaussian.V14.density_identity]
  apply mul_le_mul_of_nonneg_left _ (by have := classical.hs;positivity)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply neg_le_neg
  simpa only [sq_abs] using pow_le_pow_left₀ (sub_nonneg.mpr (signs i).2.1.le) h 2

/-- A cover by the twelve intervals. No disjointness or lower bound on
their lengths is required. The displacement is zero away from this cover. -/
structure Cover (Y : ℝ → ℝ) (D : Bool → Fin 6 → Set ℝ) : Prop where
  meas : Measurable Y
  sets : ∀ s i, MeasurableSet (D s i)
  finite : ∀ s i, volume (D s i) ≠ ⊤
  lengths : ∀ s i, volume.real (D s i) ≤ width i
  location : ∀ s i x, x ∈ D s i → cut i-width i ≤ |x|
  moves : ∀ x, x ≠ Y x → ∃ s i, x ∈ D s i ∧ |x-Y x| ≤ width i

variable {Y : ℝ → ℝ} {D : Bool → Fin 6 → Set ℝ}
theorem Cover.cost (H : Cover Y D) (s : Bool) (i : Fin 6) :
    classical.source.real (D s i) ≤ highD i * width i := by
  let S := D s i
  have hf : Integrable (S.indicator (fun _ => (1:ℝ))) classical.source :=
    (integrable_const _).indicator (H.sets s i)
  obtain ⟨hi,he⟩ := Gain.to_density (p := classical) hf
  have h : (fun x => dens classical x * S.indicator (fun _ => (1:ℝ)) x) =
      S.indicator (dens classical) := by
    funext x;by_cases h : x ∈ S <;> simp [h]
  rw [h] at hi he
  rw [integral_indicator (H.sets s i),integral_indicator (H.sets s i),
    setIntegral_const,smul_eq_mul,mul_one] at he
  rw [← he]
  have hk : IntegrableOn (fun _ => highD i) S :=
    integrableOn_const (ne_of_lt ((lt_top_iff_ne_top.mpr (H.finite s i))))
  apply (setIntegral_mono_on ((integrable_indicator_iff (H.sets s i)).mp hi) hk
    (H.sets s i) (fun x hx => high_on (H.location s i x hx))).trans
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (H.lengths s i) (signs i).2.2.le

def moved (Y : ℝ → ℝ) := {x | x ≠ Y x}
def power (Y : ℝ → ℝ) (j : ℕ) := (moved Y).indicator (fun x => |x-Y x|^j)
theorem Cover.moved_meas (H : Cover Y D) : MeasurableSet (moved Y) :=
  (measurableSet_eq_fun measurable_id H.meas).compl

theorem Cover.moments (H : Cover Y D) (j : ℕ) :
    Integrable (power Y j) classical.source ∧
    (∫ x, power Y j x ∂classical.source) ≤ bill highD j := by
  let f := fun s i => (D s i).indicator (fun _ => (width i)^j)
  let g := fun s x => ∑ i, f s i x
  have hf (s i) : Integrable (f s i) classical.source :=
    (integrable_const _).indicator (H.sets s i)
  have hg (s) : Integrable (g s) classical.source := integrable_finsetSum _ (fun i _ => hf s i)
  have hn (s i x) : 0 ≤ f s i x := indicator_nonneg (fun _ _ => pow_nonneg (signs i).1.le _) x
  have hg' (s x) : 0 ≤ g s x := Finset.sum_nonneg fun i _ => hn s i x
  have hu (s) : (∫ x, g s x ∂classical.source) ≤ ∑ i, highD i * (width i)^(j+1) := by
    unfold g
    rw [integral_finsetSum _ (fun i _ => hf s i)]
    apply Finset.sum_le_sum
    intro i _
    unfold f
    rw [integral_indicator (H.sets s i),setIntegral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (H.cost s i) (pow_nonneg (signs i).1.le j)).trans
      (le_of_eq (by ring))
  have h (x) : power Y j x ≤ g false x + g true x := by
    by_cases h : x ∈ moved Y
    · obtain ⟨s,i,hx,hxi⟩ := H.moves x h
      have hl : power Y j x ≤ g s x := by
        rw [power,indicator_of_mem h]
        apply le_trans _ (Finset.single_le_sum (f := fun i => f s i x)
          (fun i _ => hn s i x) (Finset.mem_univ i))
        change |x-Y x|^j ≤ f s i x
        rw [show f s i x = (width i)^j from indicator_of_mem hx _]
        exact pow_le_pow_left₀ (abs_nonneg _) hxi _
      cases s
      · exact hl.trans (le_add_of_nonneg_right (hg' true x))
      exact hl.trans (le_add_of_nonneg_left (hg' false x))
    rw [power,indicator_of_notMem h]
    exact add_nonneg (hg' _ _) (hg' _ _)
  have hY := H.meas
  have hm : Measurable (power Y j) :=
    ((measurable_id.sub hY).abs.pow_const j).indicator H.moved_meas
  have hp : Integrable (power Y j) classical.source := by
    apply ((hg false).add (hg true)).mono' hm.aestronglyMeasurable
    filter_upwards with x
    have hx : 0 ≤ power Y j x := indicator_nonneg (fun _ _ => by positivity) _
    rw [Real.norm_eq_abs,abs_of_nonneg hx]
    exact h x
  refine ⟨hp,?_⟩
  apply (integral_mono hp ((hg false).add (hg true)) h).trans
  change (∫ x, g false x + g true x ∂classical.source) ≤ _
  rw [integral_add (hg false) (hg true),bill,two_mul]
  exact add_le_add (hu false) (hu true)

theorem Cover.budgets (H : Cover Y D) :
    classical.source.real (moved Y) < 1.59e-10 ∧
    Integrable (fun x => |x-Y x|) classical.source ∧
    (∫ x, |x-Y x| ∂classical.source) < 1.67e-19 ∧
    (∫ x, (x-Y x)^2 ∂classical.source) < 2.09e-27 := by
  obtain ⟨_,_,_,h0,h1,h2⟩ := audit_widths
  have h := (H.moments 0).2.trans_lt h0
  unfold power at h
  simp only [pow_zero,integral_indicator H.moved_meas,setIntegral_const,smul_eq_mul,mul_one] at h
  have h' := H.moments 1
  have h'' := (H.moments 2).2.trans_lt h2
  have he : power Y 1 = (fun x => |x-Y x|) ∧ power Y 2 = (fun x => (x-Y x)^2) := by
    constructor <;> funext x <;> by_cases hx : x ∈ moved Y
    · rw [power,indicator_of_mem hx,pow_one]
    · rw [power,indicator_of_notMem hx,sub_eq_zero.mpr (not_ne_iff.mp hx),abs_zero]
    · rw [power,indicator_of_mem hx,sq_abs]
    · rw [power,indicator_of_notMem hx,sub_eq_zero.mpr (not_ne_iff.mp hx)];norm_num
  rw [he.1] at h'
  rw [he.2] at h''
  exact ⟨h,h'.1,h'.2.trans_lt h1,h''⟩
end Wits.Gaussian.V14.ClassicalBounds

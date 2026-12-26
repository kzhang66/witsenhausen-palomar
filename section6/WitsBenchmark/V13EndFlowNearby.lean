/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowGrowth

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

def AtEnds (C : ι → Cell) (f : ℝ → ℝ) (i : ι) (B a : ℝ) :=
  ∀ x, (x = left (C i) a ∨ x = right (C i) a) →
    ∀ y : ℝ, gauss (y-val (C i) a x)/total C f y 0 a ≤ B * (1+|y|)

theorem nearby_ends (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (i : ι) (hc : ContDiff ℝ 1 (C i).u) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ a in 𝓝 t, AtEnds C f i B a := by
  obtain ⟨K,δ,hd,hh⟩ := nearby C hf hs
  let c := C i
  let l := left c t - 1
  let r := right c t + 1
  have hl : left c t < right c t := hs i
  have hm : l < r := by unfold l r;linarith
  let d := min ((right c t - left c t)/2) 1
  have hw : 0 < d := lt_min (by linarith) zero_lt_one
  have hw' : d < right c t-left c t := (min_le_left _ _).trans_lt (by linarith)
  obtain ⟨b,_,hb⟩ := (isCompact_Icc (a:=l) (b:=r)).exists_isMinOn
    (nonempty_Icc.mpr hm.le) hf.continuousOn
  obtain ⟨L,hL,hu⟩ := local_lipschitz (l:=l) (r:=r) hc
  have h₁ : Continuous (left c) := by unfold left cut;fun_prop
  have h₂ : Continuous (right c) := by unfold right cut;fun_prop
  have h₃ : ∀ᶠ a in 𝓝 t, l < left c a :=
    (isOpen_lt continuous_const h₁).eventually_mem (by change l < left c t;unfold l;linarith)
  have h₄ : ∀ᶠ a in 𝓝 t, right c a < r :=
    (isOpen_lt h₂ continuous_const).eventually_mem (by change right c t < r;unfold r;linarith)
  have h₅ : ∀ᶠ a in 𝓝 t, d < right c a-left c a :=
    (isOpen_lt continuous_const (h₂.sub h₁)).eventually_mem hw'
  refine ⟨rateLimit K L d (f b),?_,?_⟩
  · have := hp b
    unfold rateLimit
    positivity
  · filter_upwards [Metric.ball_mem_nhds t hd,h₃,h₄,h₅] with a ha h₆ h₇ h₈
    intro x hx y
    have hs' : Icc (left c a) (right c a) ⊆ Icc l r := Icc_subset_Icc h₆.le h₇.le
    have hn := (hh a ha).ordered i
    have hv : x ∈ Icc l r := by
      apply hs'
      rcases hx with hx|hx <;> rw [hx]
      · exact left_mem_Icc.mpr hn.le
      · exact right_mem_Icc.mpr hn.le
    exact boundary_likelihood hf hp (hh a ha) (hp b) hw (min_le_right _ _) hL i h₈.le
      (fun _ hy => hb (hs' hy)) hx (fun _ hy => hu x hv _ (hs' hy)) y

theorem every_end (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ j, left (C j) t < right (C j) t)
    (hc : ∀ i, ContDiff ℝ 1 (C i).u) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ a in 𝓝 t, ∀ i, AtEnds C f i B a := by
  choose b hb h using fun i => nearby_ends hf hp hs i (hc i)
  refine ⟨∑ i, b i,Finset.sum_nonneg (fun i _ => (hb i).le),?_⟩
  rw [eventually_all]
  intro i
  filter_upwards [h i] with a ha
  intro x hx y
  exact (ha x hx y).trans (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f:=b) (fun j _ => (hb j).le) (Finset.mem_univ i))
    (by positivity))

end Wits.Gaussian.V13.Flow

/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeRefinedWidth
public import Mathlib.MeasureTheory.Order.Group.Lattice

@[expose] public section

/- Estimates of the probability and the first two moments on the actual
   switching intervals. No uniform estimate of the local receiving risk. -/
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Inward.Arc
open Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 5600000
set_option maxRecDepth 6800
variable {d : Fin 12 → ℝ} {θ : ℝ} {v : Fin 14 → ℝ} {T : ℝ → ℝ}

theorem bands (hd : precise d) : moved (align d) = ⋃ k, band d k := by
  ext x
  rw [mem_iUnion]
  refine ⟨in_band,?_⟩
  rintro ⟨i,hi⟩
  change x ≠ align d x
  rw [translate hd.narrower hi]
  intro h
  exact (nearby hd.narrower hi).2.2.1 (h ▸ hi : x+d i ∈ band d i)

theorem short_length (hd : precise d) (s : Bool) (i : Fin 6) :
    volume.real (patch d s i) ≤ reduced i := by
  rw [patch,band,Real.volume_real_Ioo]
  have h := hd (key s i)
  rw [level_key,abs_le] at h
  have hw := (reduced_budget i).2.1
  rw [max_le_iff,max_def,min_def]
  split <;> constructor <;> linarith [h.1,h.2]

theorem short_cost (hd : precise d) (s : Bool) (i : Fin 6) :
    classical.source.real (patch d s i) ≤ highD i * reduced i := by
  have H := covers hd.narrower
  let S := patch d s i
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
  exact mul_le_mul_of_nonneg_left (short_length hd s i) (signs i).2.2.le


theorem short_move (hd : precise d) (x : ℝ) (h : x ≠ align d x) :
    ∃ s i, x ∈ patch d s i ∧ |x-align d x| ≤ reduced i := by
  obtain ⟨i,hx⟩ := in_band h
  refine ⟨side i,level i,by rwa [patch,key_round],?_⟩
  rw [translate hd.narrower hx,sub_add_cancel_left,abs_neg]
  exact hd i

theorem short_moments (hd : precise d) (j : ℕ) :
    Integrable (power (align d) j) classical.source ∧
    (∫ x, power (align d) j x ∂classical.source) ≤ reducedBill j := by
  have H := covers hd.narrower
  let f := fun s i => (patch d s i).indicator (fun _ => (reduced i)^j)
  let g := fun s x => ∑ i, f s i x
  have hf (s i) : Integrable (f s i) classical.source :=
    (integrable_const _).indicator (H.sets s i)
  have hg (s) : Integrable (g s) classical.source := integrable_finsetSum _ (fun i _ => hf s i)
  have hn (s i x) : 0 ≤ f s i x := indicator_nonneg (fun _ _ => pow_nonneg (reduced_budget i).2.1.le _) x
  have hg' (s x) : 0 ≤ g s x := Finset.sum_nonneg fun i _ => hn s i x
  have hu (s) : (∫ x, g s x ∂classical.source) ≤ ∑ i, highD i * (reduced i)^(j+1) := by
    unfold g
    rw [integral_finsetSum _ (fun i _ => hf s i)]
    apply Finset.sum_le_sum
    intro i _
    unfold f
    rw [integral_indicator (H.sets s i),setIntegral_const,smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (short_cost hd s i) (pow_nonneg (reduced_budget i).2.1.le j)).trans
      (le_of_eq (by ring))
  have h (x) : power (align d) j x ≤ g false x + g true x := by
    by_cases h : x ∈ moved (align d)
    · obtain ⟨s,i,hx,hxi⟩ := short_move hd x h
      have hl : power (align d) j x ≤ g s x := by
        rw [power,indicator_of_mem h]
        apply le_trans _ (Finset.single_le_sum (f := fun i => f s i x)
          (fun i _ => hn s i x) (Finset.mem_univ i))
        change |x-align d x|^j ≤ f s i x
        rw [show f s i x = (reduced i)^j from indicator_of_mem hx _]
        exact pow_le_pow_left₀ (abs_nonneg _) hxi _
      cases s
      · exact hl.trans (le_add_of_nonneg_right (hg' true x))
      exact hl.trans (le_add_of_nonneg_left (hg' false x))
    rw [power,indicator_of_notMem h]
    exact add_nonneg (hg' _ _) (hg' _ _)
  have hY := H.meas
  have hm : Measurable (power (align d) j) :=
    ((measurable_id.sub hY).abs.pow_const j).indicator H.moved_meas
  have hp : Integrable (power (align d) j) classical.source := by
    apply ((hg false).add (hg true)).mono' hm.aestronglyMeasurable
    filter_upwards with x
    have hx : 0 ≤ power (align d) j x := indicator_nonneg (fun _ _ => by positivity) _
    rw [Real.norm_eq_abs,abs_of_nonneg hx]
    exact h x
  refine ⟨hp,?_⟩
  apply (integral_mono hp ((hg false).add (hg true)) h).trans
  change (∫ x, g false x + g true x ∂classical.source) ≤ _
  rw [integral_add (hg false) (hg true),reducedBill,two_mul]
  exact add_le_add (hu false) (hu true)

theorem short_budgets (hd : precise d) :
    classical.source.real (moved (align d)) < 1.497e-10 ∧
    Integrable (fun x => |x-align d x|) classical.source ∧
    (∫ x, |x-align d x| ∂classical.source) < 1.478e-19 ∧
    (∫ x, (x-align d x)^2 ∂classical.source) < 1.313e-27 := by
  have H := covers hd.narrower
  obtain ⟨h0,h1,h2⟩ := small_bill
  have h := (short_moments hd 0).2.trans_lt h0
  unfold power at h
  simp only [pow_zero,integral_indicator H.moved_meas,setIntegral_const,smul_eq_mul,mul_one] at h
  have h' := short_moments hd 1
  have h'' := (short_moments hd 2).2.trans_lt h2
  have he : power (align d) 1 = (fun x => |x-align d x|) ∧ power (align d) 2 = (fun x => (x-align d x)^2) := by
    constructor <;> funext x <;> by_cases hx : x ∈ moved (align d)
    · rw [power,indicator_of_mem hx,pow_one]
    · rw [power,indicator_of_notMem hx,sub_eq_zero.mpr (not_ne_iff.mp hx),abs_zero]
    · rw [power,indicator_of_mem hx,sq_abs]
    · rw [power,indicator_of_notMem hx,sub_eq_zero.mpr (not_ne_iff.mp hx)];norm_num
  rw [he.1] at h'
  rw [he.2] at h''
  exact ⟨h,h'.1,h'.2.trans_lt h1,h''⟩


def switchRegion (θ : ℝ) (v : Fin 14 → ℝ) :=
  ⋃ k, band (offset θ (interior v)) k

theorem switch_of_radius
    (ht : |θ-pinned| < 9.685e-10) (hs : radius T θ v ≤ 2.344e-12) :
    classical.source.real (switchRegion θ v) < 1.497e-10 ∧
    (∫ x, |x-align (offset θ (interior v)) x| ∂classical.source) < 1.478e-19 ∧
    (∫ x, (x-align (offset θ (interior v)) x)^2 ∂classical.source) < 1.313e-27 := by
  have hd := reduced_for_phase ht.le (v:=interior v)
    (W:=Wcost T θ (interior v) (label θ v)) hs
  obtain ⟨hp,_,h1,h2⟩ := short_budgets hd
  rw [bands hd] at hp
  exact ⟨hp,h1,h2⟩

theorem switch_of_tests (ht : T ∈ classical.canonical) (hc : Tests T θ v) :
    classical.source.real (switchRegion θ v) < 1.57e-10 := by
  obtain ⟨_,_,hθ,hr,_⟩ := from_tests ht hc
  exact (switch_of_radius hθ hr).1.trans (by norm_num)

end Wits.Gaussian.V14.Inward.Arc

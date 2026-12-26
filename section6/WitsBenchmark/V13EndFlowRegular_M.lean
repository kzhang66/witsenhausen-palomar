/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V13EndFlowEnvelope

@[expose] public section

/-! ### V13EndFlowRegular -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {C : ι → Cell} {f : ℝ → ℝ} {R t : ℝ}

theorem continuous_slab (c : Cell) (t : ℝ) {g : ℝ → ℝ → ℝ → ℝ}
    (hc : Continuous (fun p : ℝ × ℝ => g p.1 t p.2)) :
    Continuous (fun y => slab c (g y) t) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f:=fun y x => g y t x) hc _ _

theorem posterior_continuous [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) :
    Continuous (fun y => receiver C f y 0 t) := by
  unfold receiver
  refine Continuous.div₀ ?_ ?_ fun y => (strictly_positive C hf hp y 0 t hs).ne'
  · refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_slab _ _ (g:=fun y => inside (C i) f y 0 0)
    unfold inside density zed gauss val
    fun_prop
  · refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_slab _ _ (g:=fun y => density (C i) f y 0)
    unfold density zed gauss val
    fun_prop

theorem continuous_cost [Nonempty ι] (hf : Continuous f) (hp : ∀ x, 0 < f x)
    (hs : ∀ i, left (C i) t < right (C i) t) : Continuous (best C f t) ∧
    Continuous (bestChange C f t) := by
  let b := fun y => receiver C f y 0 t
  have hb : Continuous b := posterior_continuous hf hp hs
  constructor
  · refine continuous_finsetSum Finset.univ fun i _ => ?_
    have := (C i).hu
    apply continuous_slab _ _ (g:=fun y => loss (C i) f y (b y))
    unfold loss density zed gauss val
    fun_prop
  · refine continuous_finsetSum Finset.univ fun i _ => Continuous.add ?_ ?_
    · have := (C i).hu
      apply continuous_slab _ _ (g:=fun y => force (C i) f y (b y))
      unfold force density zed gauss val
      fun_prop
    · change Continuous (fun y => traceTerm (C i) (loss (C i) f y (b y)) t)
      unfold traceTerm loss density zed gauss
      fun_prop

end Wits.Gaussian.V13.Flow
end
end

/-! ### V13EndFlowWidth -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {ι : Type} [Fintype ι] {f : ℝ → ℝ}

def sizeAt (c : Cell) (f : ℝ → ℝ) (t x : ℝ) :=
  |c.q| + |c.vl| + |c.vr| + |right c t - left c t| + |val c t x| + |f x|

theorem size_bound (c : Cell) (hf : Continuous f) (a : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ t ∈ Icc (a-1) (a+1), ∀ x ∈ Icc (left c t) (right c t),
        sizeAt c f t x ≤ R := by
  let B := |c.l|+|c.r|+(|a|+1)*(|c.vl|+|c.vr|)
  have hi : IsCompact (Icc (a-1) (a+1) ×ˢ Icc (-B) B) :=
    isCompact_Icc.prod isCompact_Icc
  have hc : Continuous (Function.uncurry (sizeAt c f)) := by
    have := c.hu
    unfold Function.uncurry sizeAt right left cut val
    fun_prop
  obtain ⟨R,hR⟩ := hi.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨|R|,abs_nonneg _,?_⟩
  intro t ht x hx
  have ht' : |t| ≤ |a|+1 := by
    rw [abs_le]
    constructor <;> linarith [ht.1,ht.2,le_abs_self a,neg_le_abs a]
  have he (d w : ℝ) : |cut d w t| ≤ |d| + (|a|+1)*|w| := by
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right ht' (abs_nonneg _)
  have h₁ := (abs_le.mp (he c.l c.vl)).1
  have h₂ := (abs_le.mp (he c.r c.vr)).2
  have hz : x ∈ Icc (-B) B := by
    have h₃ : cut c.l c.vl t ≤ x := hx.1
    have h₄ : x ≤ cut c.r c.vr t := hx.2
    unfold B
    constructor <;> nlinarith [abs_nonneg c.l,abs_nonneg c.r,abs_nonneg c.vr,
      abs_nonneg c.vl,abs_nonneg a]
  exact (le_abs_self _).trans ((hR (t,x) ⟨ht,hz⟩).trans (le_abs_self R))

theorem uniform_size (C : ι → Cell) (hf : Continuous f) (a : ℝ) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ t ∈ Icc (a-1) (a+1), ∀ i,
      ∀ x ∈ Icc (left (C i) t) (right (C i) t), sizeAt (C i) f t x ≤ R := by
  choose r hr hs using fun i => size_bound (C i) hf a
  refine ⟨1+∑ i, r i,le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hr i),?_⟩
  exact fun t ht i x hx => (hs i t ht x hx).trans
    ((Finset.single_le_sum (f:=r) (fun j _ => hr j) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left zero_le_one))

structure Window (C : ι → Cell) (f : ℝ → ℝ) (R t : ℝ) : Prop where
  large : 1 ≤ R
  ordered : ∀ i, left (C i) t < right (C i) t
  bound : ∀ i x, x ∈ Icc (left (C i) t) (right (C i) t) → sizeAt (C i) f t x ≤ R

theorem nearby (C : ι → Cell) (hf : Continuous f) {a : ℝ}
    (hs : ∀ j, left (C j) a < right (C j) a) :
    ∃ R : ℝ, ∃ δ : ℝ, 0 < δ ∧ ∀ t ∈ Metric.ball a δ, Window C f R t := by
  obtain ⟨R,hR,hh⟩ := uniform_size C hf a
  have he : ∀ᶠ t in 𝓝 a, ∀ j, left (C j) t < right (C j) t := by
    rw [eventually_all]
    intro j
    exact (isOpen_lt (show Continuous (left (C j)) by unfold left cut; fun_prop)
      (show Continuous (right (C j)) by unfold right cut; fun_prop)).eventually_mem (hs j)
  have hw : ∀ᶠ t in 𝓝 a, Window C f R t := by
    filter_upwards [he,Icc_mem_nhds (by linarith : a-1 < a) (by linarith : a < a+1)]
      with t ht hi
    exact ⟨hR,ht,hh t hi⟩
  obtain ⟨δ,hd,h⟩ := Metric.eventually_nhds_iff.mp hw
  exact ⟨R,δ,hd,fun t ht => h ht⟩

end Wits.Gaussian.V13.Flow
end
end

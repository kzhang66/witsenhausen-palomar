/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFacing

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

open Route Sites
variable {N : ℕ}
def bill (h : ℝ → ℝ) (E : Facing) (t : ℝ) := E.ceiling t - E.physical h
def actual (h : ℝ → ℝ) (E : Facing) (t : ℝ) := E.fee t - E.physical h

theorem bill_bounds (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D)
    (E : Facing) : Integrable (bill h E) uniform ∧ (∫ t, bill h E t ∂uniform) ≤ 0 := by
  obtain ⟨hi,hu⟩ := E.integral hc hD hh
  refine ⟨hi.sub (integrable_const _),?_⟩
  unfold bill
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  exact sub_nonpos.mpr hu

def envelopeSum (h : ℝ → ℝ) (F : ℤ → ℝ → ℝ) (E : Fin N → Facing) (t : ℝ) :=
  total Numbers.window scaled F t + ∑ i, bill h (E i) t

def chargedSum (h : ℝ → ℝ) (F : ℤ → ℝ → ℝ) (E : Fin N → Facing) (t : ℝ) :=
  total Numbers.window scaled F t + ∑ i, actual h (E i) t

theorem concrete_bound (ht : f ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    {F : ℤ → ℝ → ℝ} (hF : ∀ i ∈ Numbers.window, Quote (site i)
      (Remote.score p f (p.fit f) (site i)) (F i)) (E : Fin N → Facing) :
    Integrable (envelopeSum (p.fit f) F E) uniform ∧
      (∫ t, envelopeSum (p.fit f) F E t ∂uniform) ≤ p.optimum+1/37500 := by
  obtain ⟨h1,h2⟩ := debit_row ht hs hk hF
  letI : IsProbabilityMeasure (p.source.map f) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have ha (i : Fin N) := bill_bounds (post_cont _) (by have := p.hs;positivity)
    (Remote.canonical_policy ht).recv (E i)
  have hi (i : Fin N) (_ : i ∈ Finset.univ) := (ha i).1
  have h3 := integrable_finsetSum Finset.univ hi
  refine ⟨h1.add h3,?_⟩
  unfold envelopeSum Parameters.fit
  rw [integral_add h1 h3,integral_finsetSum _ hi]
  exact (add_le_of_nonpos_right (Finset.sum_nonpos fun i _ => (ha i).2)).trans h2

theorem charge_below (h : ℝ → ℝ) (F : ℤ → ℝ → ℝ) (E : Fin N → Facing) (ht : t ∈ Ico (0:ℝ) 1) :
    chargedSum h F E t ≤ envelopeSum h F E t :=
  add_le_add le_rfl (Finset.sum_le_sum fun i _ => sub_le_sub ((E i).below ht) le_rfl)

theorem lift_integer (ht : f ∈ p.canonical) (hs : p.σ=5) (hk : p.k^2=0.04)
    {F : ℤ → ℝ → ℝ} (hF : ∀ i ∈ Numbers.window, Quote (site i)
      (Remote.score p f (p.fit f) (site i)) (F i))
    (E : Fin N → Facing) {P : Program} {D : Vertex → ℤ}
    (dp : P.Lower D 16579826864)
    (bridge : ∀ t ∈ Ico (0:ℝ) 1, ∃ cost, P.Complete cost ∧
      (cost:ℝ)/10^11 ≤ chargedSum (p.fit f) F E t) :
    0.16577160197 < p.optimum := by
  obtain ⟨h1,h2⟩ := concrete_bound ht hs hk hF E
  apply Reference.path_bound h1 _ h2
  filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ico (a:=(0:ℝ)) (b:=1))] with t ht'
  obtain ⟨cost,hp,hu⟩ := bridge t ht'
  exact (div_le_div_of_nonneg_right (by exact_mod_cast dp.any_path hp : (16579826864:ℝ) ≤ cost)
    (by norm_num)).trans (hu.trans (charge_below _ _ _ ht'))

end Wits.Gaussian.Local.Table

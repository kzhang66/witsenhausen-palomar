/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInRoute
public import WitsBenchmark.PracTraceCurvature

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Low.Incoming
set_option maxHeartbeats 6800000
set_option maxRecDepth 7800
open Real (exp)
open Parameters Trace TableBound
variable {H F G β δ : ℝ → ℝ} {B η ρ θ : ℝ}
variable {v w s g K L J D V τ a₀ p₀ q₀ : ℝ}
variable {x y d z a b r t u c e l j k : ℝ} {i n m : ℕ} {p : Parameters} {T : ℝ → ℝ}

variable {j : ℕ} {b : Region} {c : Tune} {A : List ℤ} {v E q : ℤ}

def Rising (f : ℝ → ℝ) (r u l W : ℝ) :=
  ∃ y, u < y ∧ y-u ≤ W ∧ 0 < deriv f y ∧
    0.04*(u-r)+0.00001 < deriv f y/2-deriv f u/2 ∧
    ∀ x ∈ Icc u y, l < deriv (deriv f) x/2

theorem finish_run {W : ℝ} (ha : Route A b q j c v E)
    (he : 3200*b.hi+8 < E) (hn : 0 < j) (hw : coord (j:ℤ) ≤ W)
    (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hh : covered A b (localH p T r)) (hj : size b.jump ≤ T r-leftSignal T r)
    (hd : T r-r ∈ band b) :
    Rising (R (p.fit T)) r (T r) (hurdle q) W := by
  obtain ⟨h0,h1⟩ := ha.2.2 ht hk hh hj hd
  have hl : 0.04*(T r-r)+0.00001 < action E := by
    have h2 : 3200*(b.hi:ℝ)+8 < E := by exact_mod_cast he
    unfold action;linarith only [hd.2,h2]
  have ho := (Remote.canonical_policy ht).opt r
  rw [hk] at ho
  have hs := Wits.stationary ho ((actual ht).diff _).hasDerivAt
  refine ⟨T r+coord j,lt_add_of_pos_right _ (by unfold coord;positivity),
    by linarith only [hw],by linarith only [hs,hl,h0],hl.trans_le h0,?_⟩
  intro x hx
  have he' := h1 hn (x-T r) ⟨sub_nonneg.mpr hx.1,by linarith only [hx.2]⟩
  rwa [add_sub_cancel] at he'

theorem fill_region (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (hr : r ∈ Icc (0:ℝ) 72) (hd : 1.5 ≤ T r-r) (hv : R (p.fit T) (T r) ≤ V)
    (hb : spacing b) (hc : conditions V (size b.jump) (size b.q))
    (hj : size b.jump ≤ T r-leftSignal T r) (hh : ceiling A (localH p T r)) :
    covered A b (localH p T r) := by
  have h0 : V ≤ 0.27 := by rcases hc with h|h|h <;> linarith only [h.1]
  exact ⟨hb,hh,fun z => (posterior_growth ht hp hk hr hd (hv.trans h0) z).2,
    fun z hz => low_wall ht hc hj hv hz⟩

def Joins (T f : ℝ → ℝ) (r α β W : ℝ) :=
  ∃ y, y-T r < W ∧ TraceProfile f r (T r) y α β ∧
    EqOn T (inverseBranch f y) (Icc r y) ∧
    ∀ x ∈ Ioo r y, AnalyticAt ℝ T x ∧ 0 < deriv T x ∧ deriv T x < α

theorem rising_join {α μ W : ℝ}
    (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (hr : r < T r)
    (hv : R (p.fit T) (T r) ≤ 0.27) (ha : Columns l α μ)
    (hh : Rising (R (p.fit T)) r (T r) l W) :
    Joins T (R (p.fit T)) r α μ W := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  obtain ⟨q,hq,hw,he,_,hl⟩ := hh
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hb : 0 ≤ 2*p.σ := by have := p.hs;positivity
  obtain ⟨y,hy,hpr⟩ := advance_by_curvature (post_cont _) (post_mono _) hb
    (Remote.canonical_policy ht).recv (ho r) hr (hv.trans_lt (by norm_num)) hq.le he hl ha
  refine ⟨y,by linarith only [hy,hw],hpr,?_⟩
  obtain ⟨_,_,_,_,h0,_,h1,h2,_⟩ := hpr
  have heq : EqOn T (inverseBranch (R (p.fit T)) y) (Icc r y) := by
    intro x hx
    rcases hx.1.eq_or_lt with h|h
    · subst x;exact h0.symm
    exact (active_inverse (post_cont _) (post_mono _) hb (Remote.canonical_policy ht).recv
      ((h1 _ ⟨h,hx.2⟩).2 _ (ho x)) (ho x)).1.symm
  refine ⟨heq,?_⟩
  intro x hx
  have hn : T =ᶠ[𝓝 x] inverseBranch (R (p.fit T)) y :=
    Filter.eventuallyEq_of_mem (Icc_mem_nhds hx.1 hx.2) (fun _ hy => heq hy)
  have h3 := h2 x (Ioo_subset_Icc_self hx)
  rw [hn.deriv_eq]
  exact ⟨h3.1.congr hn.symm,h3.2⟩

end Wits.Gaussian.Local.Low.Incoming

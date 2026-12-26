/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketRelative

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.Local.Scatter.Narrow
set_option maxHeartbeats 5800000
set_option maxRecDepth 6200
open Low
open Parameters Trace TableBound
open Real (exp)
variable {w b t v d z x y a m n D e r k l g B W A X Y : ℝ}
variable {s : Side} {p : Parameters} {T F : ℝ → ℝ} 
variable {i j : ℕ} {q u h : ℤ}

variable {S E : Set ℝ}
def Edge (F : ℝ → ℝ) (r a e b : ℝ) :=
  ∃ v, Opt 0.04 F r v ∧ b ≤ e*(v-a)
def Exit (F : ℝ → ℝ) (r a e : ℝ) :=
  ∃ v, Opt 0.04 F r v ∧ 4.6 ≤ e*(v-a) ∧ 4.2 ≤ e*(v-inverseBranch F a r)

theorem actual_opt (ht : T ∈ p.canonical) (hk : p.k^2=0.04) (x : ℝ) :
    Opt 0.04 (R (p.fit T)) x (T x) := by
  rw [← hk];exact (Remote.canonical_policy ht).opt x

theorem internal (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (h : Portion (R (p.fit T)) a l r) :
    ∀ᵐ v ∂group p T (Ioo l r), v ∈ shell (R (p.fit T)) a l r := by
  let F := inverseBranch (R (p.fit T)) a
  have hc : ContinuousOn F (Icc l r) :=
    fun x hx => (data ht h hx).2.2.2.2.1.continuousAt.continuousWithinAt
  have hs := (isCompact_Icc.image_of_continuousOn hc).measurableSet
  apply (ae_map_iff ht.1.sig.aemeasurable hs).mpr
  filter_upwards [ae_cond_mem measurableSet_Ioo] with x hx
  have hl : l ∈ Icc l r := left_mem_Icc.mpr (hx.1.trans hx.2).le
  have hr : r ∈ Icc l r := right_mem_Icc.mpr (hx.1.trans hx.2).le
  exact (isPreconnected_Icc.image F hc).ordConnected.out (mem_image_of_mem F hl)
    (mem_image_of_mem F hr)
    ⟨ordered (by norm_num) hx.1 (data ht h hl).1 (actual_opt ht hk x),
      ordered (by norm_num) hx.2 (actual_opt ht hk x) (data ht h hr).1⟩

theorem oriented_support (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hE : (e=1 ∧ E=Ioi r) ∨ (e=-1 ∧ E=Iio r)) (hv : Opt 0.04 (R (p.fit T)) r v) :
    ∀ᵐ y ∂group p T E, e*v ≤ e*y := by
  have hm : MeasurableSet E := by
    rcases hE with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact measurableSet_Ioi
    exact measurableSet_Iio
  have hm' : MeasurableSet {y : ℝ | e*v ≤ e*y} :=
    measurableSet_le measurable_const (measurable_const.mul measurable_id)
  apply (ae_map_iff ht.1.sig.aemeasurable hm').mpr
  filter_upwards [ae_cond_mem hm] with x hx
  rcases hE with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simpa using (ordered (by norm_num) (mem_Ioi.mp hx) hv (actual_opt ht hk x))
  simpa using (ordered (by norm_num) (mem_Iio.mp hx) (actual_opt ht hk x) hv)

theorem support_edge (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hE : (e=1 ∧ E=Ioi r) ∨ (e=-1 ∧ E=Iio r))
    (h : Edge (R (p.fit T)) r a e b) :
    ∀ᵐ y ∂group p T E, b ≤ e*(y-a) := by
  obtain ⟨v,hv,hb⟩ := h
  filter_upwards [oriented_support ht hk hE hv] with y hy
  linarith only [hy,hb]

theorem support_exit (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (h : Portion (R (p.fit T)) a l r) (hx : Exit (R (p.fit T)) b a e)
    (hE : (e=1 ∧ E=Ioi r ∧ b=r) ∨ (e=-1 ∧ E=Iio l ∧ b=l))
    (hm : p.source.real E ≤ 0.405*share p l r) :
    Exposed (group p T E) (shell (R (p.fit T)) a l r) e a (p.source.real E) (share p l r) := by
  obtain ⟨v,hv,h1,h2⟩ := hx
  have he : (e=1 ∧ E=Ioi b) ∨ (e=-1 ∧ E=Iio b) := by
    rcases hE with ⟨g,q,rfl⟩|⟨g,q,rfl⟩
    · exact Or.inl ⟨g,q⟩
    exact Or.inr ⟨g,q⟩
  refine ⟨hm,?_⟩
  filter_upwards [oriented_support ht hk he hv] with y hy
  refine ⟨by linarith only [h1,hy],?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hh := (strict_piece (actual ht) (fun _ hz => data ht h hz)).monotoneOn
  rcases hE with ⟨rfl,_,rfl⟩|⟨rfl,_,rfl⟩
  · linarith only [h2,hy,hh hx (right_mem_Icc.mpr (hx.1.trans hx.2)) hx.2]
  linarith only [h2,hy,hh (left_mem_Icc.mpr (hx.1.trans hx.2)) hx hx.1]

end Wits.Gaussian.Local.Scatter.Narrow

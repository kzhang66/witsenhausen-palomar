/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFuture
public import Wits.Suffix

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Low
open Parameters
set_option maxHeartbeats 3300000
variable {v : ℝ → ℝ} {a z : ℝ}
variable {h : ℝ → ℝ} {B : ℝ} {p : Parameters} {T : ℝ → ℝ}
variable {f : ℝ → ℝ} {u x y d e : ℝ}
open Real (sin cos)
open scoped Real
variable {P₁ P₂ m n m' l r g L U : ℝ}
open Real (exp sqrt)
open Packet
variable {H A D α β k : ℝ}
variable {j s p₁ p₂ J M N : ℝ}
variable {W : ℝ}

open Trace

def ComparisonAt (p : Parameters) (T : ℝ → ℝ) (a r : ℝ) :=
    let h := p.fit T
    let ν := ProbabilityTheory.cond p.source (Ioi r)
    let U := Packet.L p.source (Iic r) T h
    let G := a+gamma (r-a)
    (∀ x < r, T x ≤ G) ∧
    (∀ v : ℝ, (∫ x, row 0.04 (R h) x (T x) ∂ν) + U ≤
      0.04*(∫ x, (v-x)^2 ∂ν)+∫ y, harm (Packet.P p.source (Iic r) T y) (φ v y)*
        (v-Packet.H p.source (Iic r) T y)^2) ∧
    ∀ u, Opt 0.04 (R h) r u → u ≠ leftSignal T r →
    ∀ w : ℝ, 0 ≤ w →
      (u-G)^2*(∫ y in Ici (a+1), harm (Packet.P p.source (Iic r) T y) (w*φ u y))-w*R h u ≤ U

theorem comparison_at (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (hx : OutCut (R (p.fit T)) T a r) : ComparisonAt p T a r := by
  have hm := mono_choice p.Kpos (Remote.canonical_policy ht).opt
  have hh : ∀ x < r, T x ≤ a+gamma (r-a) := by
    intro x h
    have hb : BddAbove (T '' Iio r) :=
      ⟨T r,by rintro _ ⟨y,hy,rfl⟩;exact hm (le_of_lt hy)⟩
    have h1 : T x ≤ leftSignal T r := le_csSup hb (mem_image_of_mem T h)
    linarith only [h1,hx.2.2.2.2.2.2.1]
  have h := lemma_S3_6 p ht.1 ht.2.1 hh
  dsimp only at h
  rw [hk] at h
  refine ⟨hh,h.1,?_⟩
  intro u hu hn w hw
  have hz := (hx.2.2.2.2.2.2.2.2.1 u hu).resolve_left hn
  have h0 := gamma_spec (show r-a ∈ Icc (0:ℝ) 4.2 by
    constructor <;> linarith [hx.1.1,hx.1.2])
  exact h.2 u (a+1) w (by linarith only [hz.1,h0.1.2]) hw

def FutureAt (h T : ℝ → ℝ) (a r : ℝ) :=
  (∀ s : ℝ, 0 ≤ s →
    (max (sqrt 0.036*(r-a)-0.2*s) 0)^2 ≤ row 0.04 (R h) (r+s) (T (r+s))) ∧
  ∀ u : ℝ, Opt 0.04 (R h) r u →
    (0.036*(r-a)^2 ≤ R h u+0.04*(u-r)^2 ∧ R h u+0.04*(u-r)^2 ≤ 0.16+0.04*(r-a)^2) ∧
    ∀ s : ℝ, 0 ≤ s → ∃ e : ℝ, 0 ≤ e ∧
      row 0.04 (R h) (r+s) (T (r+s)) = R h (u+e)+0.04*((u-r)+e-s)^2 ∧
      0 ≤ R h (u+e) ∧ R h u-0.04*e*(2*(u-r)+e) ≤ R h (u+e) ∧
      (∀ n : ℝ, 0 < n → (e^2*overlap e n-R h u)/n ≤ R h (u+e)) ∧
      (e ≤ 1.94 → 0.35+(R h u-0.35)*cos (freq*e)-0.08*(u-r)*sin (freq*e)/freq ≤ R h (u+e))

theorem future_at (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ B)
    (hg : ∀ y, |h y| ≤ 2*|y|+B) (ha : Center (R h) a) (hr : R h a < 0.16)
    (ht : ∀ x, Opt 0.04 (R h) x (T x)) (hx : OutCut (R h) T a r) : FutureAt h T a r := by
  have hf := forced hc hm hb hg
  refine ⟨fun _ hs => sqrt_cone hf ha hx hs _,fun u ho =>
    ⟨cut_consistency hf ha hr hx ho,fun s hs => ?_⟩⟩
  rcases hs.eq_or_lt with h|h
  · subst s
    refine ⟨0,le_rfl,?_,later_risks hc hm hb hg ho le_rfl⟩
    rw [add_zero,add_zero,add_zero,sub_zero,le_antisymm (ht r u) (ho (T r)),row,add_comm]
  have hv := ordered (by norm_num) (show r < r+s by linarith) ho (ht (r+s))
  refine ⟨_,sub_nonneg.mpr hv,?_,later_risks hc hm hb hg ho (sub_nonneg.mpr hv)⟩
  rw [add_sub_cancel,row]
  ring

theorem actual_comparison (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a < 0.16) :
    ∃ r, OutCut (R (p.fit T)) T a r ∧ ComparisonAt p T a r ∧ FutureAt (p.fit T) T a r := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  have hc : Continuous (p.fit T) := post_cont _
  have hm : Monotone (p.fit T) := post_mono _
  obtain ⟨B,hb,hg⟩ : ∃ B : ℝ, 0 ≤ B ∧ ∀ y, |p.fit T y| ≤ 2*|y|+B :=
    ⟨_,by have := p.hs;positivity,(Remote.canonical_policy ht).recv⟩
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  obtain ⟨r,hx⟩ := ray_cut hc hm hb hg ha hr ho ht.2.2
  exact ⟨r,hx,comparison_at ht hk hx,future_at hc hm hb hg ha hr ho hx⟩

end Wits.Gaussian.Local.Low

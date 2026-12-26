/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracFarDone
public import WitsBenchmark.PracBoundReal_M
public import WitsBenchmark.V14SavingNearComparison

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Saving
open Parameters Local Local.Low Trace Packet
open Real (exp sin cos)
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {p : Parameters} {T h f : ℝ → ℝ}
variable {a b d e g k l m n r s t u v w x y z θ ρ D V α β : ℝ}

namespace Near
open TableBound
variable {q L θ' ζ c M : ℝ}

def sideValue (T : ℝ → ℝ) (a q x : ℝ) :=
  if x = q then leftSignal T (a+q) else T (a+x)

def rate (q : ℝ) := if q ≤ 3 then (0.18:ℝ) else 0.20

structure Reach (T f : ℝ → ℝ) (a q : ℝ) : Prop where
  lower : 1.2 ≤ q
  upper : q ≤ 5.75
  slab : ∀ x ∈ Icc 0 q,
    let u := sideValue T a q x
    Opt 0.04 f (a+x) u ∧ 0 ≤ u-a ∧ u-a < 0.90 ∧ u-a ≤ 0.20*x ∧
      (x ∈ Icc (1.2:ℝ) 3 → u-a ≤ 0.18*x)
  price : ∀ x ∈ Icc 0 q, ∀ u, Opt 0.04 f (a+x) u →
    f a+0.032*x^2 ≤ row 0.04 f (a+x) u
  regular : ∀ x ∈ Icc 0 q, NearChart f a q x (sideValue T a q x)
  unique : ∀ x ∈ Ico 0 q, ∀ u, Opt 0.04 f (a+x) u → u=T (a+x)

theorem same_small (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a ≤ 0.22) (h : NearConclusion (R (p.fit T)) a L)
    (hx : x ∈ Icc 0 L)
    (hu : Opt 0.04 (R (p.fit T)) (a+x) u) (hv : Opt 0.04 (R (p.fit T)) (a+x) v)
    (hs : u-a < 0.90) (hg : v-a < 0.90) : u = v := by
  have aux (w : ℝ) (ho : Opt 0.04 (R (p.fit T)) (a+x) w) :
      0 ≤ w-a ∧ RootAt (R (p.fit T)) a x (w-a) := by
    have ho' : Opt 0.04 (R (p.fit T)) (a+x) (a+(w-a)) := by rwa [add_sub_cancel]
    exact ⟨(displacement ht ha hr hx.1 ho').1,root_opt (actual ht) ho'⟩
  obtain ⟨hu',hu''⟩ := aux _ hu
  obtain ⟨hv',hv''⟩ := aux _ hv
  linarith only [h.2.2.1 x hx _ ⟨hu',hs⟩ _ ⟨hv',hg⟩ hu'' hv'']

theorem keep (ht : T ∈ p.canonical) (hk : p.k^2=0.04)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a ≤ 0.22)
    (h : NearConclusion (R (p.fit T)) a L)
    (hq : 1.2 ≤ q) (hL : L ≤ 5.75) (hqL : q ≤ L)
    (hb : ∀ x ∈ Ico 0 q, ∀ u, Opt 0.04 (R (p.fit T)) (a+x) u → u-a < 0.90)
    (hs : leftSignal T (a+q)-a < 0.90) :
    Reach T (R (p.fit T)) a q := by
  have ho := (Remote.canonical_policy ht).opt
  rw [hk] at ho
  have hl : Opt 0.04 (R (p.fit T)) (a+q) (leftSignal T (a+q)) :=
    closed_choice (actual ht).diff.continuous (tendsto_id.mono_left nhdsWithin_le_nhds)
      ((mono_choice (by norm_num : (0:ℝ)<0.04) ho).tendsto_nhdsLT (a+q)) (.of_forall ho)
  have he (x : ℝ) (hx : x ∈ Icc 0 q) :
      Opt 0.04 (R (p.fit T)) (a+x) (sideValue T a q x) ∧ sideValue T a q x-a < 0.90 := by
    unfold sideValue
    split
    · subst x
      exact ⟨hl,hs⟩
    · rename_i hn
      exact ⟨ho _,hb x ⟨hx.1,lt_of_le_of_ne hx.2 hn⟩ _ (ho _)⟩
  have hc (x : ℝ) (hx : x ∈ Icc 0 q) : x ∈ Icc 0 L := ⟨hx.1,hx.2.trans hqL⟩
  refine ⟨hq,hqL.trans hL,?_,?_,?_,?_⟩
  · intro x hx
    obtain ⟨ht',hv'⟩ := he x hx
    exact ⟨ht',(near_coords ht ha hr ⟨hx.1,(hc x hx).2.trans hL⟩ ht').1,hv',
      h.2.1 x (hc x hx) _ ht' hv'⟩
  · intro x hx u hu
    refine near_price ?_ hx.1 (basic_center ht ha) hu
    intro y hy
    have hy' : y ∈ Icc 0 q := ⟨hy.1,hy.2.trans hx.2⟩
    obtain ⟨ht',hv'⟩ := he y hy'
    exact ⟨_,ht',(h.2.1 y (hc y hy') _ ht' hv').1⟩
  · intro x hx
    obtain ⟨ht',hv'⟩ := he x hx
    obtain ⟨F,hf,hg,hw,hd,hm⟩ := h.2.2.2.1 x (hc x hx) _ ht' hv'
    refine ⟨F,hf,hg,hw,hd,?_⟩
    filter_upwards [hm] with y hy
    exact fun hy' => hy (hc _ hy')
  · intro x hx u hu
    exact same_small ht ha hr h (hc x (Ico_subset_Icc_self hx)) hu (ho _) (hb x hx _ hu)
      (hb x hx _ (ho _))

end Near
end Wits.Gaussian.V14.Saving

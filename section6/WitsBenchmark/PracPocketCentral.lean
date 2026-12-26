/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketSymmetric
public import WitsBenchmark.PracPocketSupports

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

structure Middle (F : ℝ → ℝ) (a l r : ℝ) : Prop where
  arc : Portion F a l r
  center : |a| ≤ 4
  left : l ≤ a-2.5
  right : a+2.5 ≤ r
  before : Edge F l a (-1) 5.67
  after : Edge F r a 1 5.67

theorem mass_ratio {E : Set ℝ} (ha : 0.285 < share p l r) (hd : Disjoint E (Ioo l r)) :
    p.source.real E ≤ 2.6*share p l r := by
  have h : p.source.real E + share p l r ≤ 1 := by
    rw [share,← measureReal_union hd measurableSet_Ioo]
    exact measureReal_le_one
  linarith only [ha,h]

theorem two_sides (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (h : Middle (R (p.fit T)) a l r) :
    TwoSides (p.source.map T) (shell (R (p.fit T)) a l r) a := by
  have hm := ht.1.sig
  have h1 := centered hp h.center h.left h.right
  have h2 := h.arc.contains.1.trans h.arc.contains.2
  refine ⟨_,_,_,grp_prob (open_mass p h2) hm,grp_prob (plus_mass p r) hm,
    grp_prob (minus_mass p l) hm,_,_,_,regroup_all p hm h2 (by
      change 0.034 ≤ share p l r;linarith only [h1]),
    internal ht hk h.arc, mass_ratio h1 ?_,mass_ratio h1 ?_,
    support_edge ht hk (Or.inl ⟨rfl,rfl⟩) h.after,
    support_edge ht hk (Or.inr ⟨rfl,rfl⟩) h.before⟩
  · exact disjoint_left.mpr (fun _ he hi => not_lt.mpr hi.2.le he)
  exact disjoint_left.mpr (fun _ he hi => not_lt.mpr hi.1.le he)

theorem valley_data (ht : T ∈ p.canonical) (h : Portion (R (p.fit T)) a l r) :
    let f := R (p.fit T)
    Valley f (shell f a l r) a ∧ Radius (shell f a l r) a 0.52 := by
  let f := R (p.fit T)
  let F := inverseBranch f a
  have hf := actual ht
  have he : a ∈ Icc l r := Ioo_subset_Icc_self h.contains
  have hc : ContinuousOn F (Icc l r) :=
    fun x hx => (data ht h hx).2.2.2.2.1.continuousAt.continuousWithinAt
  refine ⟨⟨hf,h.center.2,?_,isPreconnected_Icc.image _ hc,?_⟩,?_⟩
  · refine ⟨a,he,?_⟩
    have hh := data ht h he
    have h1 := hf.minimal h.center hh.2.1
    have h2 := hh.1 a
    unfold row at h2
    by_contra hn
    linarith only [h1,h2,sq_pos_of_ne_zero (sub_ne_zero.mpr hn)]
  · rintro _ ⟨x,hx,rfl⟩
    exact ⟨x,h.reach x hx,(data ht h hx).1⟩
  rintro _ ⟨x,hx,rfl⟩
  exact (data ht h hx).2.2.1.le

theorem central_cap (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (h : Middle (R (p.fit T)) a l r) :
    ∀ x ∈ Icc l r, CapData (R (p.fit T)) a x := by
  letI : IsProbabilityMeasure (p.source.map T) := (Measure.isProbabilityMeasure_map_iff ht.1.sig.aemeasurable).mpr inferInstance
  obtain ⟨hf,hw⟩ := valley_data ht h.arc
  intro x hx
  have he := central_sequence hf (two_sides ht hp hk h) hw
    (mem_image_of_mem (inverseBranch (R (p.fit T)) a) hx)
  exact ⟨data ht h.arc hx,lt_of_le_of_lt he.1 (by norm_num),lt_of_lt_of_le (by norm_num) he.2⟩

end Wits.Gaussian.Local.Scatter.Narrow

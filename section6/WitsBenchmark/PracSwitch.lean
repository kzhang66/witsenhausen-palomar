/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracChoose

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

variable {b w c : ℝ}

def sideRows (f : ℝ → ℝ) (a b c : ℝ) :=
  {x | x ∈ Icc a b ∧ ∃ u, |u-c| ≤ 0.972 ∧ Opt 0.04 f x u}

theorem side_closed (hf : Continuous f) (a b c : ℝ) : IsClosed (sideRows f a b c) := by
  let S := (Icc a b) ×ˢ Icc (c-0.972) (c+0.972)
  let T := {p : ℝ × ℝ | Opt 0.04 f p.1 p.2}
  have ht : IsClosed T := by
    have he : T = ⋂ w : ℝ, {p : ℝ × ℝ | row 0.04 f p.1 p.2 ≤ row 0.04 f p.1 w} := by
      ext
      simp [T,Opt]
    rw [he]
    apply isClosed_iInter
    intro w
    unfold row
    exact isClosed_le (by fun_prop) (by fun_prop)
  have he : sideRows f a b c = Prod.fst '' (S ∩ T) := by
    ext y
    constructor
    · rintro ⟨hy,u,hu,ho⟩
      obtain ⟨h1,h2⟩ := abs_le.mp hu
      exact ⟨(y,u),⟨⟨hy,⟨by change c-0.972 ≤ u;linarith,by change u ≤ c+0.972;linarith⟩⟩,
        ho⟩,rfl⟩
    rintro ⟨⟨z,u⟩,⟨⟨hz,hu⟩,ho⟩,rfl⟩
    change u ∈ Icc (c-0.972) (c+0.972) at hu
    exact ⟨hz,u,abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩,ho⟩
  rw [he]
  exact (((isCompact_Icc.prod isCompact_Icc).inter_right ht).image continuous_fst).isClosed

theorem side_cut (hf : Forced f) (ha : Center f a) (hb : Center f b) (hl : 6.193 ≤ b-a)
    (hu : u ∈ basin f a) (hw : w ∈ basin f b) :
    u < w ∧ 0.972 < |u-b| ∧ 0.972 < |w-a| := by
  have hx := abs_lt.mp ((hf.radius ha hu).trans reach_bounds.2)
  have hy := abs_lt.mp ((hf.radius hb hw).trans reach_bounds.2)
  refine ⟨by linarith,?_,?_⟩
  · linarith [neg_le_abs (u-b)]
  linarith [le_abs_self (w-a)]

theorem cross_exists (hf : Forced f) (ha : Center f a) (hb : Center f b)
    (hl : 6.193 ≤ b-a) (h1 : Opt 0.04 f a a) (h2 : Opt 0.04 f b b)
    (hex : ∀ x, ∃ u, Opt 0.04 f x u)
    (hs : ∀ x ∈ Icc a b, ∀ u, Opt 0.04 f x u → u ∈ basin f a ∨ u ∈ basin f b) :
    ∃ x ∈ Icc a b, ∃ u ∈ basin f a, ∃ w ∈ basin f b, Opt 0.04 f x u ∧ Opt 0.04 f x w := by
  have ha' : a ∈ basin f a := mem_connectedComponentIn ha.1
  have hb' : b ∈ basin f b := mem_connectedComponentIn hb.1
  have hh : Icc a b ⊆ sideRows f a b a ∪ sideRows f a b b := by
    intro y hy
    obtain ⟨u,ho⟩ := hex y
    rcases hs y hy u ho with h|h
    · exact Or.inl ⟨hy,u,((hf.radius ha h).trans reach_bounds.2).le,ho⟩
    exact Or.inr ⟨hy,u,((hf.radius hb h).trans reach_bounds.2).le,ho⟩
  have hx : a ∈ Icc a b := ⟨le_rfl,by linarith⟩
  have hy : b ∈ Icc a b := ⟨by linarith,le_rfl⟩
  obtain ⟨z,hz,⟨_,u,hu,ho⟩,_,w,hw,hw'⟩ := isPreconnected_closed_iff.mp
    isPreconnected_Icc _ _ (side_closed hf.diff.continuous a b a)
    (side_closed hf.diff.continuous a b b) hh
    ⟨a,hx,hx,a,by norm_num,h1⟩ ⟨b,hy,hy,b,by norm_num,h2⟩
  refine ⟨z,hz,u,?_,w,?_,ho,hw'⟩
  · exact (hs z hz u ho).resolve_right (fun h => (not_lt.mpr hu)
      (side_cut hf ha hb hl ha' h).2.2)
  exact (hs z hz w hw').resolve_left (fun h => (not_lt.mpr hw)
    (side_cut hf ha hb hl h hb').2.1)

end Wits.Gaussian.Local.Low

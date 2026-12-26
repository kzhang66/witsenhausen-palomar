/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracIncoming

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

variable {b : ℝ}

def BranchData (f : ℝ → ℝ) (a x : ℝ) :=
  let F := inverseBranch f a
  Opt 0.04 f x (F x) ∧ F x ∈ basin f a ∧ |F x-a| < 0.52 ∧
  0.203 < deriv (deriv f) (F x)/2 ∧ AnalyticAt ℝ F x ∧
  0 < deriv F x ∧ deriv F x < 0.165

theorem on_both_sides (ht : T ∈ p.canonical)
    (ha : Center (R (p.fit T)) a) (hr : R (p.fit T) a < 0.16)
    (ho : Opt 0.04 (R (p.fit T)) x u) (hu : u ∈ basin (R (p.fit T)) a)
    (hs : |x-a| ≤ 4.15) : BranchData (R (p.fit T)) a x := by
  obtain ⟨hf,han,hp,he⟩ := physical_branch ht hu ho
  have hh : |u-a| < 0.52 ∧ 0.203 < deriv (deriv (R (p.fit T))) u/2 := by
    obtain ⟨e,s,d,h1,h2,h3,h4⟩ :
        ∃ e s d : ℝ, |e|=1 ∧ s ∈ Icc (0:ℝ) 4.15 ∧ a+e*s=x ∧ a+e*d=u := by
      rcases le_total a x with h|h
      · exact ⟨1,x-a,u-a,by norm_num,⟨sub_nonneg.mpr h,(le_abs_self _).trans hs⟩,by ring,by ring⟩
      refine ⟨-1,a-x,a-u,by norm_num,⟨sub_nonneg.mpr h,?_⟩,by ring,by ring⟩
      linarith only [hs,neg_le_abs (x-a)]
    have hh := lemma_S3_5 ht ha hr h1 h2 (d := d) (by rwa [h3,h4]) (by rwa [h4])
    rw [h4] at hh
    have hd : |u-a|=d := by
      rw [show u-a=e*d by linarith,abs_mul,h1,one_mul,abs_of_nonneg hh.1]
    rw [hd]
    exact hh.2.2
  have hu' : deriv (inverseBranch (R (p.fit T)) a) x < 0.165 := by
    linarith only [he,hp,mul_lt_mul_of_pos_right hh.2 hp]
  unfold BranchData
  dsimp only
  rw [hf]
  exact ⟨ho,hu,hh.1,hh.2,han,hp,hu'⟩

theorem strict_piece {s : Set ℝ} (hf : Forced f) (hs : ∀ x ∈ s, BranchData f a x) :
    StrictMonoOn (inverseBranch f a) s := by
  intro x hx y hy hxy
  have h1 := (hs x hx).1
  have h2 := (hs y hy).1
  apply (ordered (by norm_num) hxy h1 h2).lt_of_ne
  intro he
  have h3 := Wits.stationary h1 (hf.diff _).hasDerivAt
  rw [he] at h3
  linarith only [hxy,h3,Wits.stationary h2 (hf.diff _).hasDerivAt]

theorem full_pair (ht : T ∈ p.canonical) (ha : Center (R (p.fit T)) a)
    (hr : R (p.fit T) a < 0.16) (hb : Center (R (p.fit T)) b)
    (hr' : R (p.fit T) b < 0.16) (hl : 6.193 ≤ b-a) (hs : b-a ≤ 7.222) :
    let f := R (p.fit T)
    ∃ r ∈ Icc a b, r-a ∈ Ioo (2.5:ℝ) 4 ∧ b-r ∈ Ioo (2.5:ℝ) 4 ∧
      ExactlyTwo f a b r ∧ (∀ y ∈ Icc a b, Tie f y ↔ y=r) ∧
      (∀ x ∈ Icc a r, BranchData f a x) ∧ StrictMonoOn (inverseBranch f a) (Icc a r) ∧
      (∀ x ∈ Icc r b, BranchData f b x) ∧ StrictMonoOn (inverseBranch f b) (Icc r b) := by
  obtain ⟨_,r,hx,h1,h2,h3,h4,h5,h6⟩ := switch_of_gap_bounds ht ha hr hb hr' hl hs
  have h3' := h3
  obtain ⟨v,hv,w,hw,_,ho⟩ := h3'
  have h7 (x : ℝ) (h : x ∈ Icc a r) : BranchData (R (p.fit T)) a x := by
    have hd : |x-a| ≤ 4.15 := abs_le.mpr ⟨by linarith [h.1],by linarith [h.2,h1.2]⟩
    rcases h.2.eq_or_lt with e|e
    · subst x
      exact on_both_sides ht ha hr ((ho v).mpr (Or.inl rfl)) hv hd
    have hh := h5 x ⟨h.1,e⟩
    obtain ⟨u,hu,_⟩ := hh.1
    exact on_both_sides ht ha hr hu (hh.2 u hu) hd
  have h8 (x : ℝ) (h : x ∈ Icc r b) : BranchData (R (p.fit T)) b x := by
    have hd : |x-b| ≤ 4.15 := abs_le.mpr ⟨by linarith [h.1,h2.2],by linarith [h.2]⟩
    rcases h.1.eq_or_lt with e|e
    · subst x
      exact on_both_sides ht hb hr' ((ho w).mpr (Or.inr rfl)) hw hd
    have hh := h6 x ⟨e,h.2⟩
    obtain ⟨u,hu,_⟩ := hh.1
    exact on_both_sides ht hb hr' hu (hh.2 u hu) hd
  exact ⟨r,hx,h1,h2,h3,h4,h7,strict_piece (actual ht) h7,h8,strict_piece (actual ht) h8⟩

end Wits.Gaussian.Local.Low

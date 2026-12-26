/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketCentral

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

theorem separation_left (ho : CapData F b l) (hs : 6.193 ≤ a-b) :
    Edge F l a (-1) 5.99 :=
  ⟨_,ho.1.1,by linarith only [hs,(abs_lt.mp ho.2.1).2]⟩

theorem separation_right (ho : CapData F b r) (hs : 6.193 ≤ b-a) :
    Edge F r a 1 5.99 :=
  ⟨_,ho.1.1,by linarith only [hs,(abs_lt.mp ho.2.1).1]⟩

def East (F : ℝ → ℝ) (a l r : ℝ) :=
  a ∈ Icc (4:ℝ) 11.4 ∧ l ≤ a-2.5 ∧ a+2.15 ≤ r ∧
  Exit F r a 1 ∧ ∃ b y, Middle F b y l ∧ 6.193 ≤ a-b

def West (F : ℝ → ℝ) (a l r : ℝ) :=
  a ∈ Icc (-11.4:ℝ) (-4) ∧ l ≤ a-2.15 ∧ a+2.5 ≤ r ∧
  Exit F l a (-1) ∧ ∃ b y, Middle F b r y ∧ 6.193 ≤ b-a

theorem east_pattern (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (h : Portion (R (p.fit T)) a l r) (he : East (R (p.fit T)) a l r) :
    Pattern (p.source.map T) (shell (R (p.fit T)) a l r) a := by
  obtain ⟨ha,hl,hr,hx,b,y,hm,hs⟩ := he
  have hh := exterior hp ha.1 ha.2 hl hr
  have hn := separation_left (central_cap ht hp hk hm l (right_mem_Icc.mpr
    (hm.arc.contains.1.trans hm.arc.contains.2).le)) hs
  have h1 := ht.1.sig
  have h2 := h.contains.1.trans h.contains.2
  refine ⟨_,_,_,grp_prob (open_mass p h2) h1,grp_prob (plus_mass p r) h1,
    grp_prob (minus_mass p l) h1,_,_,_,regroup_all p h1 h2 hh.1.le,internal ht hk h,
    Or.inl ⟨support_exit ht hk h hx (Or.inl ⟨rfl,rfl,rfl⟩) hh.2,
      ?_,support_edge ht hk (Or.inr ⟨rfl,rfl⟩) hn⟩⟩
  apply le_trans measureReal_le_one
  change 1 ≤ 30*share p l r
  linarith only [hh.1]

theorem west_pattern (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (h : Portion (R (p.fit T)) a l r) (he : West (R (p.fit T)) a l r) :
    Pattern (p.source.map T) (shell (R (p.fit T)) a l r) a := by
  obtain ⟨ha,hl,hr,hx,b,y,hm,hs⟩ := he
  have hh := exterior_left hp ha.2 ha.1 hl hr
  have hn := separation_right (central_cap ht hp hk hm r (left_mem_Icc.mpr
    (hm.arc.contains.1.trans hm.arc.contains.2).le)) hs
  have h1 := ht.1.sig
  have h2 := h.contains.1.trans h.contains.2
  refine ⟨_,_,_,grp_prob (open_mass p h2) h1,grp_prob (plus_mass p r) h1,
    grp_prob (minus_mass p l) h1,_,_,_,regroup_all p h1 h2 hh.1.le,internal ht hk h,
    Or.inr (Or.inl ⟨⟨?_,support_edge ht hk (Or.inl ⟨rfl,rfl⟩) hn⟩,
      support_exit ht hk h hx (Or.inr ⟨rfl,rfl,rfl⟩) hh.2⟩)⟩
  apply le_trans measureReal_le_one
  change 1 ≤ 30*share p l r
  linarith only [hh.1]

end Wits.Gaussian.Local.Scatter.Narrow

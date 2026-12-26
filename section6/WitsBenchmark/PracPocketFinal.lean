/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracPocketNeighbors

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

def FullPiece (F : ℝ → ℝ) (a l r : ℝ) :=
  Portion F a l r ∧ (Middle F a l r ∨ East F a l r ∨ West F a l r)

theorem middle_of_adjacent (h : Portion F a l r) (ha : |a| ≤ 4)
    (hl : 2.5 ≤ a-l) (hr : 2.5 ≤ r-a)
    (hx : 6.193 ≤ a-x) (hy : 6.193 ≤ y-a)
    (h1 : BranchData F x l) (h2 : BranchData F y r) :
    Middle F a l r := by
  refine ⟨h,ha,by linarith only [hl],by linarith only [hr],⟨_,h1.1,?_⟩,⟨_,h2.1,?_⟩⟩
  · linarith only [hx,(abs_lt.mp h1.2.2.1).2]
  linarith only [hy,(abs_lt.mp h2.2.2.1).1]

theorem piece_cap (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (h : FullPiece (R (p.fit T)) a l r) :
    ∀ x ∈ Icc l r, CapData (R (p.fit T)) a x := by
  rcases h with ⟨ha,h⟩
  rcases h with h|h|h
  · exact central_cap ht hp hk h
  · exact full_cap ht ha (east_pattern ht hp hk ha h)
  exact full_cap ht ha (west_pattern ht hp hk ha h)

theorem lemma_S4_3 (ht : T ∈ p.canonical) (hp : p.σ=5) (hk : p.k^2=0.04)
    (h : FullPiece (R (p.fit T)) a l r) :
    let f := R (p.fit T)
    let F := inverseBranch f a
    (∀ x ∈ Icc l r, |F x-a| < 0.175 ∧ 0.9294 < deriv (deriv f) (F x)/2 ∧
        0 < deriv F x ∧ deriv F x < 0.042) ∧
    (∀ b y, FullPiece f b r y → 6.193 ≤ b-a →
      5.843 < inverseBranch f b r-F r ∧ 2.7 < r-a ∧ 2.7 < b-r) := by
  have hl := piece_cap ht hp hk h
  have ha := h.1.contains
  have he : a ∈ Icc l r := Ioo_subset_Icc_self ha
  constructor
  · intro x hx
    exact ⟨(hl x hx).2.1,(hl x hx).2.2,(packet_bill ht h.1.center he hx hl).1 x hx⟩
  intro b y hb hs
  have hr := piece_cap ht hp hk hb
  have hd := hb.1.contains
  have hh := packet_length ht h.1.center hb.1.center h.1.risk hb.1.risk
    (show r ∈ Icc a b from ⟨ha.2.le,hd.1.le⟩) hs
    (fun z hz => hl z ⟨ha.1.le.trans hz.1,hz.2⟩) (fun z hz => hr z ⟨hz.1,hz.2.trans hd.2.le⟩)
  exact ⟨hh.2.2,hh.1,hh.2.1⟩

end Wits.Gaussian.Local.Scatter.Narrow

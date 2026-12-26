/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCounts

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Sites
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters
variable {u c s : ℝ} {p : Parameters}

variable {i j d' : ℤ}

theorem gap_error (a z t : ℝ) :
    |site (index z t-index a t)-(z-a)| < 0.04 := by
  rw [site,Int.cast_sub,index,index,abs_lt]
  have h1 := Int.floor_le (z/0.04+t)
  have h2 := Int.lt_floor_add_one (z/0.04+t)
  have h3 := Int.floor_le (a/0.04+t)
  have h4 := Int.lt_floor_add_one (a/0.04+t)
  simp only [show z / 0.04 = 25*z by ring, show a / 0.04 = 25*a by ring] at *
  constructor <;> linarith

theorem adjacent_floor {m : ℤ} (hm : site m ≤ z-a) (a' : ℝ) :
    m ≤ index z a'-index a a' := by
  have hu := (abs_lt.mp (gap_error a z a')).1
  by_contra! he
  have hq : ((index z a'-index a a':ℤ):ℝ)+1 ≤ m := by
    exact_mod_cast (show index z a'-index a a'+1 ≤ m by omega)
  unfold site at *
  linarith

theorem true_edge (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) (hz : Center (R h) z)
    (haz : a < z) (t : ℝ) :
    88 ≤ index z t - index a t ∧
    (R h a < 0.16 → R h z < 0.16 → 115 ≤ index z t - index a t) := by
  obtain ⟨h1,_,h2⟩ := separation hc hm hb hg ha hz haz.ne'
  rw [abs_of_pos (sub_pos.mpr haz)] at h1 h2
  constructor
  · apply adjacent_floor;unfold site;norm_num;linarith
  intro hG hZ
  apply adjacent_floor
  unfold site;norm_num;linarith only [h2 hG hZ]

theorem close_edge (hij : j-i < 200) (he : |site (j-i)-(z-a)| < 0.04) :
    z-a < 8 := by
  have ha : ((j-i:ℤ):ℝ) ≤ 199 := by exact_mod_cast (show j-i ≤ 199 by omega)
  unfold site at he
  linarith only [(abs_lt.mp he).1,ha]

theorem long_edge (hij : 200 ≤ j-i) (he : |site (j-i)-(z-a)| < 0.04) :
    7.96 < z-a := by
  have ha : (200:ℝ) ≤ ((j-i:ℤ):ℝ) := by exact_mod_cast hij
  unfold site at he
  linarith only [(abs_lt.mp he).2,ha]

theorem face_right {L : Option ℝ} {l m : ℤ}
    (hc : Counts (territory h a L (some z)) i l m) (hi : |site i-a| < 0.04)
    (hd : i < d') : takes h a z (site d') ↔ d' ≤ i+m := by
  have ha : a < site d' := by
    have hi' : (i:ℝ)+1 ≤ d' := by exact_mod_cast (show i+1 ≤ d' by omega)
    unfold site at *
    linarith only [(abs_lt.mp hi).1,hi']
  have he := hc.2.2.2.2 d'
  rw [territory,face,if_neg (not_lt_of_ge ha.le),owns] at he
  exact he.trans (and_iff_right (by have := hc.1;omega))

theorem face_left {U : Option ℝ} {r n : ℤ}
    (hc : Counts (territory h z (some a) U) j n r) (hj : |site j-z| < 0.04)
    (hd : d' < j) : takes h z a (site d') ↔ j-n ≤ d' := by
  have ha : site d' < z := by
    have hi' : (d':ℝ)+1 ≤ j := by exact_mod_cast (show d'+1 ≤ j by omega)
    unfold site at *
    linarith only [(abs_lt.mp hj).2,hi']
  have he := hc.2.2.2.2 d'
  rw [territory,face,if_pos ha,owns] at he
  exact he.trans (and_iff_left (by have := hc.2.2.1;omega))

end Wits.Gaussian.Local.Sites

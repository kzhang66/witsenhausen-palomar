/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInDerivativeBounds
public import WitsBenchmark.PracInChord_M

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

def adjusted (t z k u η g v : ℝ) :=
  atNode t k u η g v z - (debitT t z v+debitZ t z k u η g v)/12800

theorem adjusted_eq (hv : 0 ≤ v) (he : e=1 ∨ e= -1) (t z k u η g : ℝ) :
    adjusted t z k u η g (e*v) = proxy t z e k u η g v := by
  unfold adjusted atNode basic extra1 debitT debitZ proxy aPoly bPoly aBase bBase
  have h1 : |e*v| = v := by
    rcases he with rfl|rfl <;> simp [abs_of_nonneg hv]
  have h2' : (e*v)^2 = v^2 := by
    rcases he with rfl|rfl <;> ring
  simp only [h1,h2']
  ring

def cutK (i : ℤ) (v k : ℝ) :=
  if 0 ≤ v then 0 else if patch i then k else 0

theorem cut_pos (i : ℤ) (v : ℝ) (hk : 0 ≤ k) : 0 ≤ cutK i v k := by
  unfold cutK
  split_ifs <;> first | exact hk | exact le_rfl

theorem projected (b : Region) (c : Tune) (i j a h w : ℤ)
    (hi : |coord a| ≤ 8) (hj : |coord (a-j)| ≤ 8)
    (hv : v ∈ Icc (-Rise.read w) (Rise.read h)) :
    money (knotCost b c i j a h w) ≤
      adjusted (coord j) (coord a) (cutK i v (size c.k)) (cutK i v (size c.u))
        (size c.eta) (size b.jump) v := by
  refine le_trans (knot_bound b c i j a h w hi hj hv) (le_of_eq ?_)
  unfold cutK
  by_cases h0 : 0 ≤ v
  · simp only [if_pos h0]
    rw [← adjusted_eq h0 (Or.inl rfl),one_mul]
  simp only [if_neg h0]
  rw [← adjusted_eq (by linarith only [h0] : 0 ≤ -v) (Or.inr rfl),neg_one_mul,neg_neg]

theorem near_both (hx : x ∈ Icc a (a+0.025)) (hb : b=a ∨ b=a+0.025) : |x-b| ≤ 0.025 := by
  rcases hb with rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith only [hx.1,hx.2]

def vertexCondition (a b : ℝ) :=
  |a| ≤ 0.6 ∧ |b| ≤ 8 ∧ |b-a| ≤ 8

theorem z_chord (v η : ℝ) (hk : 0 ≤ k) (hu : 0 ≤ u) (hg : 0 ≤ g)
    (ha : ∀ y ∈ Icc b (b+0.025), allowed k u y)
    (hb : ∀ y : ℝ, y=b ∨ y=b+0.025 → vertexCondition t y)
    (hz : z ∈ Icc b (b+0.025)) :
    blend (40*(z-b)) (adjusted t b k u η g v) (adjusted t (b+0.025) k u η g v)
      ≤ atNode t k u η g v z -
        blend (40*(z-b)) (debitT t b v) (debitT t (b+0.025) v)/12800 := by
  have h0 (y : ℝ) (hy : y ∈ Icc b (b+0.025)) (a : ℝ) (ha' : a=b ∨ a=b+0.025) :
      |atNodeZZ t k u η g v y| ≤ debitZ t a k u η g v := by
    obtain ⟨ht,h1,h2⟩ := hb a ha'
    exact pay_observation v η ht h2 h1 (near_both hy ha') hk hu hg (ha y hy)
  have hc := chord_paid (atNode_d t k u η g v) (atNode_dd t k u η g v)
    ((abs_nonneg _).trans (h0 _ hz _ (Or.inl rfl))) ((abs_nonneg _).trans (h0 _ hz _ (Or.inr rfl)))
    (fun y hy => ⟨(le_abs_self _).trans (h0 y hy _ (Or.inl rfl)),
      (le_abs_self _).trans (h0 y hy _ (Or.inr rfl))⟩) hz
  unfold adjusted blend
  unfold blend at hc
  linarith only [hc]

end Wits.Gaussian.Local.Low.Incoming

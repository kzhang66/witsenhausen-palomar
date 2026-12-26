/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInAdjusted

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

def portion (a x : ℝ) := 40*(x-a)
def shortInterval (a : ℝ) := Icc a (a+0.025)
def edge (a b : ℝ) := b=a ∨ b=a+0.025
def rectangle (a b : ℝ) :=
  (∀ y ∈ shortInterval a, |y| ≤ 0.6) ∧ ∀ u, edge a u → ∀ v, edge b v → vertexCondition u v

def timeDebit (b z v a : ℝ) :=
  blend (portion b z) (debitT a b v) (debitT a (b+0.025) v)

theorem t_chord (v : ℝ) (hr : rectangle a b) (ht : t ∈ shortInterval a) (hz : z ∈ shortInterval b) :
    blend (portion a t) (basic a z v-timeDebit b z v a/12800)
      (basic (a+0.025) z v-timeDebit b z v (a+0.025)/12800) ≤ basic t z v := by
  have h0 (y : ℝ) (hy : y ∈ shortInterval a) (p : ℝ) (hp : edge a p)
      (q : ℝ) (hq : edge b q) : |basicTT y z v| ≤ debitT p q v := by
    apply pay_time v (hr.1 y hy) (hr.2 p hp q hq).2.2
    rw [show z-y-(q-p) = z-q-(y-p) by ring]
    exact (triangle_sub (near_both hz hq) (near_both hy hp)).trans (by norm_num)
  have h1 (y : ℝ) (hy : y ∈ shortInterval a) (p : ℝ) (hp : edge a p) :
      |basicTT y z v| ≤ timeDebit b z v p :=
    blend_high (part_unit hz) (h0 y hy p hp _ (Or.inl rfl)) (h0 y hy p hp _ (Or.inr rfl))
  exact chord_paid (basic_t z v) (basic_tt z v)
    ((abs_nonneg _).trans (h1 t ht _ (Or.inl rfl))) ((abs_nonneg _).trans (h1 t ht _ (Or.inr rfl)))
    (fun y hy => ⟨(le_abs_self _).trans (h1 y hy _ (Or.inl rfl)),
      (le_abs_self _).trans (h1 y hy _ (Or.inr rfl))⟩) ht

def nodeDiff (t k u η g v z : ℝ) := atNode t k u η g v z - basic t z v
def line (b z k u η g v t : ℝ) :=
  blend (portion b z) (adjusted t b k u η g v) (adjusted t (b+0.025) k u η g v)

theorem rectangle_bound {k' u' η' : ℝ}
    (v η : ℝ) (hr : rectangle a b) (ht : t ∈ shortInterval a) (hz : z ∈ shortInterval b)
    (hk : 0 ≤ k) (hu : 0 ≤ u) (hg : 0 ≤ g) (ha : ∀ y ∈ shortInterval b, allowed k u y)
    (hk' : 0 ≤ k') (hu' : 0 ≤ u') (ha' : ∀ y ∈ shortInterval b, allowed k' u' y) :
    blend (portion a t) (line b z k u η g v a) (line b z k' u' η' g v (a+0.025))
      ≤ basic t z v + blend (portion a t) (nodeDiff a k u η g v z)
        (nodeDiff (a+0.025) k' u' η' g v z) := by
  have hc := t_chord v hr ht hz
  have he := blend_le (part_unit ht) (z_chord v η hk hu hg ha (hr.2 _ (Or.inl rfl)) hz)
    (z_chord v η' hk' hu' hg ha' (hr.2 _ (Or.inr rfl)) hz)
  unfold nodeDiff line
  simp only [timeDebit,portion,blend] at hc he ⊢
  linarith only [hc,he]

end Wits.Gaussian.Local.Low.Incoming

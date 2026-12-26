/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracInCells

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

variable {j : ℕ} {i : ℤ} {b : Region} {c d : Tune} {A : List ℤ}

def covered (A : List ℤ) (b : Region) (H : ℝ → ℝ) :=
  spacing b ∧ ceiling A H ∧ (∀ z, |H z| ≤ 2*|z|+18) ∧
    ∀ z, -1.72 ≤ z → -size b.jump/(1+size b.q*exp (size b.jump*(z+1.72))) ≤ H z

def floorAt (A : List ℤ) (b : Region) (c d : Tune) (j : ℕ) (t : ℝ) (i : ℤ) (z : ℝ) :=
  blend (portion (coord j) t)
    (lineMoney b c i j (lead A i) (rear b i) z)
    (lineMoney b d i (j+1:ℤ) (lead A i) (rear b i) z)

theorem cell_point (hv : covered A b H) (hc : regular c) (hd : regular d)
    (hi : -280 ≤ i) (hi' : i < 280) (hj : j < 24) (ht : t ∈ shortInterval (coord j))
    (hz : z ∈ Ioo (coord i) (coord i+0.025)) :
    floorAt A b c d j t i z ≤ whole t (coord j) c d (size b.jump) H z := by
  have hz' : z ∈ shortInterval (coord i) := Ioo_subset_Icc_self hz
  have hr := grid_rectangle hi hi' hj
  have hz0 : z ∈ Icc (coord i) (coord (i+1)) := by rwa [next_coord]
  have h0 : H z ∈ Icc (-Rise.read (rear b i)) (Rise.read (lead A i)) :=
    ⟨rear_limit hv.1 (hv.2.2.1 z) (hv.2.2.2 z) hz0,lead_limit (hv.2.2.1 z) hv.2.1 hz0⟩
  have hl := at_line b c _ _ (hr.2 _ (Or.inl rfl)) hz' h0
  have hr' := at_line b d _ _ (j₀:=(j:ℤ)+1)
    (hr.2 _ (Or.inr (next_coord _))) hz' h0
  rw [next_coord] at hr'
  refine le_trans (blend_le (part_unit ht) hl hr') ?_
  have hg : 0 ≤ size b.jump := by unfold size;have := hv.1.1;positivity
  have h1 := rectangle_bound (η':=size d.eta) (H z) (size c.eta) hr ht hz'
    (cut_pos i (H z) hc.2.1) (cut_pos i (H z) hc.2.2) hg (fun _ hy => patch_allowed _ _ _ hy)
    (cut_pos i (H z) hd.2.1) (cut_pos i (H z) hd.2.2) (fun _ hy => patch_allowed _ _ _ hy)
  refine le_trans h1 (le_of_eq ?_)
  rw [discount_node _ _ _ _ _ H (patch_here hz),discount_node _ _ _ _ _ H (patch_here hz)]
  unfold whole charge blend portion
  ring

end Wits.Gaussian.Local.Low.Incoming

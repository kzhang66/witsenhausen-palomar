/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.CP49Basis_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
open V13

abbrev Polynomial := List (List ℤ)
def scale : ℕ := 800000000000000000000
def ordinate (c : ℤ) : ℝ := (c:ℝ)/(scale:ℝ)
def center (B : Polynomial) (t : ℝ) := evaluate t ordinate 0 (B.headD [])
def trial (B : Polynomial) (t z : ℝ) := evaluate z (evaluate t ordinate 0) 0 B

theorem center_sub (B : Polynomial) (t z : ℝ) :
    trial B t z - center B t = evaluate z (evaluate t ordinate 0) 1 B.tail := by
  cases B <;> simp [trial,center,evaluate,cheb]

def price (a b : Axis) (B : Polynomial) := summed b (summed a Int.natAbs 0) 1 B.tail
def valid (a b : Axis) (δ : ℕ) (B : Polynomial) : Bool :=
  0 < a.d && 0 < b.d && B.tail.length ≤ b.depth &&
    B.tail.all (fun r => r.length ≤ a.depth + 1) &&
    1000 * price a b B < δ * (b.scale*(a.scale*scale))

theorem profile_radius {B : Polynomial} {a b : Axis} {δ : ℕ} (hc : valid a b δ B = true)
    (ha : 1 ≤ a.value) (hb : 1 ≤ b.value) {t z : ℝ} (ht : |t| ≤ a.value)
    (hz : |z| ≤ b.value) :
    |trial B t z - center B t| < (δ:ℝ)/1000 := by
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hc
  obtain ⟨⟨⟨⟨h₁,h₂⟩,h₃⟩,h₄⟩,h₅⟩ := hc
  have hi (c : ℤ) : |ordinate c| ≤ ((c.natAbs:ℕ):ℝ)/(scale:ℝ) := by
    rw [ordinate,abs_div,show |(scale:ℝ)| = (scale:ℝ) from abs_of_nonneg (Nat.cast_nonneg _),Nat.cast_natAbs,Int.cast_abs]
  have hj (r : List ℤ) (hr : r ∈ B.tail) :
      |evaluate t ordinate 0 r| ≤ (summed a Int.natAbs 0 r:ℝ)/((a.scale*scale:ℕ):ℝ) :=
    evaluate_bound h₁ ha ht (fun c _ => hi c) (h₄ r hr)
  rw [center_sub]
  apply lt_of_le_of_lt (evaluate_bound h₂ hb hz hj (Nat.add_le_add_right h₃ _))
  have hp : 0 < b.scale*(a.scale*scale) := by unfold Axis.scale scale;positivity
  rw [div_lt_div_iff₀ (by exact_mod_cast hp) (by norm_num),mul_comm _ (1000:ℝ)]
  exact_mod_cast h₅

def phaseA : Axis := ⟨1129,1080,20⟩
def phaseB : Axis := ⟨1,1,20⟩
def cellA : Axis := ⟨229,200,10⟩
def endA : Axis := ⟨1,1,10⟩
def cellB : Axis := ⟨57,50,10⟩

theorem phase_ellipse {θ : ℝ} (hθ : 0 ≤ θ) (hθ' : θ ≤ 3.356) :
    |2*θ/3.29462462351828166-1| ≤ phaseA.value := by
  rw [abs_le]
  constructor <;> norm_num [phaseA,Axis.value] <;> linarith

theorem within_cell {l r x ε : ℝ} (hp : l < r) (hl : l-ε ≤ x) (hr : x ≤ r+ε) :
    |(2*x-r-l)/(r-l)| ≤ 1+2*ε/(r-l) := by
  have h : 0 < r-l := by linarith
  rw [abs_div,abs_of_pos h,←div_self h.ne',←add_div,div_le_div_iff_of_pos_right h,abs_le]
  constructor <;> linarith

theorem cell12 {l r x : ℝ} (hp : 6.09 < r-l) (hl : l-0.43 ≤ x) (hr : x ≤ r+0.43) :
    |(2*x-r-l)/(r-l)| ≤ cellA.value := by
  apply (within_cell (by linarith) hl hr).trans
  rw [←le_sub_iff_add_le',div_le_iff₀ (by linarith : 0 < r-l)]
  norm_num [cellA,Axis.value]
  linarith

theorem cell13 {l r x : ℝ} (hp : 6.58 < r-l) (hl : l-0.45 ≤ x) (hr : x ≤ r+0.45) :
    |(2*x-r-l)/(r-l)| ≤ cellB.value := by
  apply (within_cell (by linarith) hl hr).trans
  rw [←le_sub_iff_add_le',div_le_iff₀ (by linarith : 0 < r-l)]
  norm_num [cellB,Axis.value]
  linarith

end Wits.Gaussian.V14.Outer

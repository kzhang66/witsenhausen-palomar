/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeMatrixSource

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.RayProof
open Parameters Reference Allocation SplitTotals
set_option maxRecDepth 24000
set_option maxHeartbeats 5200000
variable {T : ℝ → ℝ} {A O : Set ℝ} {x α L : ℝ}
open Packet
namespace Signal
variable {i : Bool} {j : Bin} {p q : Scores} {v : ℝ}
def shareLo := ceilingMass true 49.4 / 0.0004
def shareHi (j : Bin) := ceilingMass true (edge j) / 0.9996

theorem shareLo_nonnegative : 0 ≤ shareLo :=
  div_nonneg measureReal_nonneg (by norm_num)
theorem shareHi_nonnegative (j : Bin) : 0 ≤ shareHi j :=
  div_nonneg measureReal_nonneg (by norm_num)

/-- On the straddling interval we take the smaller of the two bounds.
    For the last split we simply omit x ≥ 50.4. -/
def payable (j : Bin) (p q : Scores) (x : ℝ) : ℝ :=
  if x < edge j then affine p x
  else if j.val < 1000 then
    if x ≤ edge j + 0.001 then min (affine p x) (affine q x) else affine q x
  else 0

theorem payable_low (h : j.val < 1000 → x ≤ edge j + 0.001) :
    payable j p q x ≤ affine p x := by
  rw [payable]
  split
  · exact le_rfl
  split
  · next hj => rw [if_pos (h hj)]; exact min_le_left .. 
  exact le_max_left ..

theorem payable_high (h : edge j ≤ x) : payable j p q x ≤ affine q x := by
  rw [payable,if_neg (not_lt.mpr h)]
  split
  · split
    · exact min_le_right ..
    exact le_rfl
  exact le_max_left ..

theorem price_low (hp : ∀ n ≤ 240, LowGrid i shareLo (knot n) (p n))
    (hx : x ∈ states true) (hv : v < 49.5) :
    affine p x ≤ testPrice true (lowWindow i) shareLo x v := by
  have he := effort (w:=lowWindow i) measurableSet_Icc (fun _ _ => low_pos i _)
    shareLo_nonnegative x v
  apply interpolate_source hx ((mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans he)
  intro k hk
  have hu : 49.4 ≤ knot k := le_add_of_nonneg_right (by positivity)
  exact low_grid shareLo_nonnegative hu (hp k hk) hv

theorem price_high (hq : ∀ n ≤ 240, HighGrid i (shareHi j) (knot n) (q n))
    (hx : x ∈ states true) (hv : 49.5 ≤ v) :
    affine q x ≤ testPrice true (highWindow i) (shareHi j) x v := by
  have he := effort (w:=highWindow i) measurableSet_Icc
    (fun _ _ => mul_nonneg (rates_ok i).1.le (phi_pos _ _).le) (shareHi_nonnegative j) x v
  apply interpolate_source hx ((mul_nonneg (sq_nonneg _) (sq_nonneg _)).trans he)
  intro k hk
  have hu : knot k ≤ 55.4 := by
    have hk' : (k:ℝ) ≤ 240 := by exact_mod_cast hk
    unfold knot
    linarith only [hk']
  exact high_grid (shareHi_nonnegative j) hu (hq k hk) hv

/-- Every signal inequality here has a finite index. The Gaussian
    integrations over observations and over the source remain exact. -/
def Grid (i : Bool) (b : ℝ) :=
  ∃ p : Scores, (∀ n ≤ 240, LowGrid i shareLo (knot n) (p n)) ∧
    ∀ j : Bin, ∃ q : Scores, (∀ n ≤ 240, HighGrid i (shareHi j) (knot n) (q n)) ∧
      b ≤ ∫ x in states true, payable j p q x ∂classical.source

theorem grid_covers {b : ℝ} (hb : 0 < b) (hg : Grid i b) :
    covers true (lowWindow i) (highWindow i) b := by
  obtain ⟨p,hp,hh⟩ := hg
  intro j
  obtain ⟨q,hq,he⟩ := hh j
  have hi : IntegrableOn (payable j p q) (states true) classical.source := by
    by_contra hn
    rw [integral_undef hn] at he
    exact (not_le.mpr hb) he
  refine ⟨payable j p q,hi,he,?_,?_⟩
  · intro x hx h v hv
    exact (payable_low h).trans (price_low hp hx hv)
  intro x hx h v hv
  exact (payable_high h).trans (price_high hq hx hv)
end Signal
end Wits.Gaussian.V14.RayProof

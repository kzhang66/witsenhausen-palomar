/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14SavingOuterTieBinary

@[expose] public section

open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Geo.OuterTrial
open Parameters Local Local.Low TableBound Saving.Near
set_option maxHeartbeats 2200000
variable {T f : ℝ → ℝ} {a q u : ℝ} {s i j k : ℕ}

/-- v14, lines 4408–4421 and 4443–4447. The signed displacement has
    endpoints (i-j)/40 and (i-j+1)/40. For i < j the endpoint closer
    to zero is the right one. Neither test assumes a right trace. -/
def priceGate (i j k : ℕ) : Prop :=
  let z := (i:ℤ) - j
  let lo := if 0 ≤ z then z^2 else (z+1)^2
  let hi := if 0 ≤ z then (z+1)^2 else z^2
  i < 480 ∧ 400*(k:ℤ) + lo < 8800 + ((j:ℤ)+1)^2 ∧
    4*(j:ℤ)^2 < 2000*((k:ℤ)+1) + 5*hi

instance (i j k : ℕ) : Decidable (priceGate i j k) := by
  unfold priceGate
  infer_instance

theorem price_gate (hc : Candidate T (R f) a q u)
    (hr : R f a < 0.22) (hq : 1.2 < q) (hu : q < goal a (R f a))
    (h : TieBox i j k q (u-(a+q)) (R f u)) : priceGate i j k := by
  obtain ⟨_,hs,_⟩ := signed_bounds hc hr hq hu
  have hi : i < 480 := by
    have hd := (gap_valid h hq (show u-a=u-(a+q)+q by ring) hc.gap).2.1.1
    unfold node at hd
    exact_mod_cast (show (i:ℝ) < 480 by linarith only [hs,hd])
  have hp := price_test hc h le_rfl
  have hl := hp.2.2.2.trans_lt (add_lt_add_left hr _)
  have hh := hp.2.2.1.trans_lt h.vCell.2
  unfold minEffort floorD floorV node at hl
  unfold maxEffort floorD floorV node at hh
  unfold priceGate
  dsimp only
  refine ⟨hi,?_⟩
  by_cases he : 0 ≤ (i:ℤ)-j
  · rw [if_pos he,if_pos he]
    have he' : 0 ≤ (i:ℝ)-j := by exact_mod_cast he
    rw [max_eq_left (show -(↑i / 40 - ↑j / 40) - 0.025 ≤ ↑i / 40 - (j:ℝ) / 40 by linarith only [he']),max_eq_left (by linarith only [he'])] at hl
    rw [max_eq_right (by nlinarith only [he'])] at hh
    constructor
    · exact_mod_cast (show 400*(k:ℝ)+((i:ℝ)-j)^2 < 8800+((j:ℝ)+1)^2 by linarith only [hl])
    · exact_mod_cast (show 4*(j:ℝ)^2 < 2000*((k:ℝ)+1)+5*((i:ℝ)-j+1)^2 by linarith only [hh])
  · rw [if_neg he,if_neg he]
    have he' : (i:ℝ)+1 ≤ j := by exact_mod_cast (show i+1 ≤ j by omega)
    rw [max_eq_right (show (i:ℝ) / 40 - ↑j / 40 ≤ -(↑i / 40 - ↑j / 40) - 0.025 by linarith only [he']),max_eq_left (by linarith only [he'])] at hl
    rw [max_eq_left (by nlinarith only [he'])] at hh
    constructor
    · exact_mod_cast (show 400*(k:ℝ)+((i:ℝ)-j+1)^2 < 8800+((j:ℝ)+1)^2 by linarith only [hl])
    · exact_mod_cast (show 4*(j:ℝ)^2 < 2000*((k:ℝ)+1)+5*((i:ℝ)-j)^2 by linarith only [hh])

/-- Both comparisons are strict, including cells that only touch a price boundary. -/
theorem discard_price (hr : R f a < 0.22) (hq : 1.2 < q) (hu : q < goal a (R f a))
    (hg : ¬ priceGate i j k) (h : TieBox i j k q (u-(a+q)) (R f u)) :
    ¬ Candidate T (R f) a q u := fun hc => hg (price_gate hc hr hq hu h)

/-- Integer comparison on the two sides of zero and at an exact equality. -/
theorem gate_examples : ¬ priceGate 101 229 0 ∧ ¬ priceGate 479 48 0 ∧
    ¬ priceGate 480 229 0 ∧ ¬ priceGate 101 50 22 ∧ priceGate 101 102 21 := by
  decide

end Wits.Gaussian.V14.Geo.OuterTrial

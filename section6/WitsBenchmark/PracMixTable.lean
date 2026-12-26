/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracMixedDiscount

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Charge
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Packet TableBound
variable {u c s : ℝ} {p : Parameters}

theorem ladder_order (h1 : 0 ≤ x) (h2 : x ≤ y) : ladder x ≤ ladder y := by
  rw [ladder,ladder,abs_of_nonneg h1,abs_of_nonneg (h1.trans h2)]
  split_ifs <;> norm_num <;> linarith

def mixTerm (a b k n l r : ℝ) :=
  ratioMin a b k (distanceCap l r)*ordinate k (ladder (a*l)) n l r

theorem mix_lower (ha : 0 < a) (hk : k ∈ Icc a b) (hg : g ∈ Icc a b) (hn : 0 < n)
    (hc : Continuous h) (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ) :
    (∑ i ∈ Finset.range 512, mixTerm a b k n (point 512 i) (point 512 (i+1))) -
      n*(bin (R h (z+g))+0.01) ≤ rightPart h z := by
  obtain ⟨hi,hf⟩ := restricted hc hD hh (ha.trans_le hg.1) zero_le_one hn.le z true
  have hA (i : ℕ) (h1 : i < 512)
      (h2 : IntervalIntegrable (bill true g 1 n) volume (point 512 i) (point 512 (i+1))) :
      mixTerm a b k n (point 512 i) (point 512 (i+1)) ≤
      ∫ t in point 512 i..point 512 (i+1), bill true g 1 n t := by
    obtain ⟨hl,hx,hr⟩ := cell_bounds h1
    refine mix_cell (ladder_pos _).1 hn ha hk hg hl hr hx ?_ h2
    intro t ht
    exact ladder_order (mul_nonneg ha.le hl) (mul_le_mul hg.1 ht.1 hl (ha.le.trans hg.1))
  have ht := mesh_sum (by decide : 0 < 512) hi
    (fun i => mixTerm a b k n (point 512 i) (point 512 (i+1))) hA
  have h3 : R h (z+g) ≤ bin (R h (z+g))+0.01 := by
    rw [bin];linarith only [Int.lt_floor_add_one (100*R h (z+g))]
  simp only [if_true,one_mul] at hf
  linarith only [ht,hf,mul_le_mul_of_nonneg_left h3 hn.le]

def trial (k g z : ℝ) (h : ℝ → ℝ) (j : ℕ) :=
  let n := ((j:ℝ)/64)^2
  (∑ i ∈ Finset.range 512,
    mixTerm (k-0.04) (k+0.04) k n (point 512 i) (point 512 (i+1))) -
      n*(bin (R h (z+g))+0.01)

theorem mixed_best (hk : 0.04 < k) (hg : |g-k| ≤ 0.04) (hc : Continuous h)
    (hD : 0 ≤ D) (hh : ∀ y, |h y| ≤ 2*|y|+D) (z : ℝ) :
    max 0 ((Finset.Icc 1 128).sup' (by exact ⟨1,by simp⟩) (trial k g z h)) ≤ rightPart h z := by
  refine max_le (integral_nonneg (fun _ => mul_nonneg (ladder_pos _).1.le (sq_nonneg _)))
    (Finset.sup'_le _ _ ?_)
  intro j hj
  have hj' : 0 < j := (Finset.mem_Icc.mp hj).1
  exact mix_lower (sub_pos.mpr hk) (show k ∈ Icc (k-0.04) (k+0.04) from
    ⟨by linarith,by linarith⟩)
    ⟨by linarith only [(abs_le.mp hg).1],by linarith only [(abs_le.mp hg).2]⟩
    (show 0 < ((j:ℝ)/64)^2 by positivity) hc hD hh z

end Wits.Gaussian.Local.Charge

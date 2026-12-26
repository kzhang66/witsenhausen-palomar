/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracRoundedIndex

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

def Counts (P : ℝ → Prop) (i l r : ℤ) : Prop :=
  38 ≤ l ∧ l ≤ 88 ∧ 38 ≤ r ∧ r ≤ 88 ∧ ∀ j, P (site j) ↔ i-l ≤ j ∧ j ≤ i+r

theorem Block.counts {P : ℝ → Prop} {i : ℤ} (hp : Block a P) (hi : |site i-a| < 0.04) :
    ∃ l r, Counts P i l r ∧ 39 ≤ l ∧ l ≤ 87 ∧ 39 ≤ r ∧ r ≤ 87 := by
  classical
  let S := (Finset.Icc (i-87) (i+87)).filter (fun j => P (site j))
  have hs (j : ℤ) : j ∈ S ↔ P (site j) := by
    simp only [S,Finset.mem_filter,Finset.mem_Icc]
    exact ⟨And.right,fun h => ⟨hp.outside hi h,h⟩⟩
  have hl := (hs (i-39)).mpr (hp.inside hi (by omega) (by omega))
  have hr := (hs (i+39)).mpr (hp.inside hi (by omega) (by omega))
  have hn : S.Nonempty := ⟨_,hl⟩
  let m := S.min' hn
  let n := S.max' hn
  have hm : P (site m) := (hs m).mp (Finset.min'_mem S hn)
  have hn' : P (site n) := (hs n).mp (Finset.max'_mem S hn)
  have h0 : m ≤ i-39 := Finset.min'_le _ _ hl
  have h1 : i+39 ≤ n := Finset.le_max' _ _ hr
  have h2 := hp.outside hi hm
  have h3 := hp.outside hi hn'
  refine ⟨i-m,n-i,⟨by omega,by omega,by omega,by omega,?_⟩,by omega,by omega,by omega,by omega⟩
  intro j
  rw [show i-(i-m) = m by omega,show i+(n-i) = n by omega]
  exact ⟨fun h => ⟨Finset.min'_le _ _ ((hs j).mpr h),Finset.le_max' _ _ ((hs j).mpr h)⟩,
    fun h => hp.middle hm hn' h.1 h.2⟩

theorem actual_counts (hc : Continuous h) (hm : Monotone h) (hb : 0 ≤ b)
    (hg : ∀ y, |h y| ≤ 2*|y|+b) (ha : Center (R h) a) {L U : Option ℝ}
    (st : Street h a L U) (hG : R h a < 0.16) (ht : t ∈ Ico (0:ℝ) 1) :
    ∃ l r, Counts (territory h a L U) (index a t) l r := by
  obtain ⟨l,r,hu,_⟩ := (g_block hc hm hb hg ha st hG).counts (index_dist a ht)
  exact ⟨l,r,hu⟩

end Wits.Gaussian.Local.Sites

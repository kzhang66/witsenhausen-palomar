/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.PracCapRule
public import WitsBenchmark.PracPriceLink

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.Local.Table
set_option maxHeartbeats 4600000
open Real (exp sqrt)
variable {μ ν σ τ : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  [IsProbabilityMeasure σ] [IsProbabilityMeasure τ]
variable {w b t v j d z x y a m n D e r k l g : ℝ}
variable {f h : ℝ → ℝ}
open Low Parameters Charge Numbers
variable {u c s : ℝ} {p : Parameters}

set_option maxRecDepth 4200
open Route
variable {s i : ℕ} {p q : ℕ}

def tableList (s : ℕ) := List.ofFn fun i : Fin 256 => prepared s (i.val+1)

theorem index_eq {l : List ℕ} (hi : i < l.length) : entry l i = l[i] := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [entry,List.getElem_cons_succ]
      exact ih _

theorem from_prepared (s : ℕ) (hi : i ≤ 256) :
    entry (0::tableList s) i = prepared s i := by
  cases i with
  | zero => rfl
  | succ i =>
    have hv : i < (tableList s).length := by rw [tableList,List.length_ofFn];exact hi
    rw [entry,index_eq hv]
    exact List.getElem_ofFn (f := fun j : Fin 256 => prepared s (j.val+1)) hv

theorem accurate_all (hs : 88 ≤ s) (hS : s ≤ 200) : Accurate s (tableList s) := by
  intro i hi
  rw [ordinateRow,from_prepared _ hi]
  exact Nat.cast_le.mpr (guaranteed hs hS i)

theorem prepared_good (s : ℕ) : Grid (ordinateRow (tableList s)) := by
  have h := clipped_good (intGrid_rises s)
  refine ⟨fun _ => Nat.cast_nonneg _,?_,?_⟩
  · intro i hi
    rw [ordinateRow,ordinateRow,from_prepared _ hi.le,from_prepared _ hi]
    exact h.up _ hi
  intro i hi
  rw [ordinateRow,ordinateRow,from_prepared _ hi,from_prepared _ hi.le]
  exact h.down _ hi

theorem bill_formula (s : ℕ) (hp : q ≤ p) :
    (payment (tableList s) p q : ℤ) = Price (ordinateRow (tableList s)) (band p q) p q := by
  rw [payment]
  split
  next hz =>
    subst q
    by_cases he : 0=p
    · subst p
      simp [Price,fee]
    have ht : band p 0 = 0 := by simp [band,he,address]
    have hy : ordinateRow (tableList s) 0 = 0 := by rw [ordinateRow,entry];norm_num
    rw [Price,ht,fee_lower,hy,axis,min_eq_right (show ((0:ℕ):ℝ) ≤ p by exact_mod_cast hp)]
    norm_num
  split
  next he =>
    rw [band,if_pos he]
    exact same_end _ _ _ he rfl
  next he =>
    rw [band,if_neg he]
    have hu := (prepared_good s).up _ (exact_band (lt_of_le_of_ne hp he)).1
    unfold ordinateRow at hu
    exact exact_charge _ _ _ _ _ hp (Nat.cast_le.mp hu)
      (exact_band (lt_of_le_of_ne hp he)).2.1 rfl rfl

end Wits.Gaussian.Local.Table

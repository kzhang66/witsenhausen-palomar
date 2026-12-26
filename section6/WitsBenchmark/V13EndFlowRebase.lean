/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndFlowJump

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V13.Flow
set_option maxRecDepth 12000
set_option maxHeartbeats 2400000
open Parameters V11
variable {n : ℕ} {C : Fin (n+1) → Cell} {f : ℝ → ℝ} {t : ℝ}

abbrev Direction (n : ℕ) := (Fin (n+1) → ℝ) × (Fin n → ℝ)

def rebase (C : Fin (n+1) → Cell) (t : ℝ) (w : Direction n) (i : Fin (n+1)) : Cell :=
  ⟨left (C i) t,right (C i) t,Fin.cases 0 w.2 i,Fin.lastCases 0 w.2 i,
    val (C i) t,(C i).hu.add continuous_const,w.1 i⟩

theorem linked (h : Joined C) (t : ℝ) (w : Direction n) : Joined (rebase C t w) := by
  exact ⟨by simp [rebase],by simp [rebase],fun k => common_cut h k t,
    fun k => by simp [rebase]⟩

theorem rebase_order (hs : ∀ i, left (C i) t < right (C i) t)
    (w : Direction n) (i : Fin (n+1)) : left (rebase C t w i) 0 < right (rebase C t w i) 0 := by
  simpa only [rebase,left,right,cut,zero_mul,add_zero] using hs i

theorem rebase_smooth (hc : ∀ i, ContDiff ℝ 1 (C i).u)
    (t : ℝ) (w : Direction n) (i : Fin (n+1)) : ContDiff ℝ 1 (rebase C t w i).u :=
  (hc i).add contDiff_const

theorem same_state (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (w : Direction n)
    (y : ℝ) :
    postAt (rebase C t w) f 0 y = postAt C f t y ∧
    total (rebase C t w) f y 0 0 = total C f y 0 t := by
  simp only [postAt,receiver,linear,total,slab,inside,density,zed,val,rebase,
    left,right,cut,zero_mul,mul_zero,add_zero,and_self]

def speed (C : Fin (n+1) → Cell) : Direction n :=
  (fun i => (C i).q,fun k => (C k.succ).vl)

def rel (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (w : Direction n)
    (i : Fin (n+1)) (y : ℝ) :=
  Hrow (rebase C t w) f y (w.1 i) 0

theorem rel_eq (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ) (w : Direction n)
    (i : Fin (n+1)) (y : ℝ) :
    rel C f t w i y =
      ((∑ j, (w.1 j-w.1 i)*(∫ x in left (C j) t..right (C j) t,
          D (postAt C f t y) y (val (C j) t x)*f x)) +
      ∑ k : Fin n, w.2 k*f (left (C k.succ) t)*jumpE C y (postAt C f t y) t k) /
        total C f y 0 t := by
  simp only [rel,Hrow,(same_state C f t w y).1,(same_state C f t w y).2]
  simp only [jumpE,rebase,Fin.cases_succ,val,left,right,cut,zero_mul,add_zero]

theorem actual_rel (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ)
    (i : Fin (n+1)) (y : ℝ) :
    rel C f t (speed C) i y = Hrow C f y (C i).q t := rel_eq C f t (speed C) i y

theorem linear_rel (C : Fin (n+1) → Cell) (f : ℝ → ℝ) (t : ℝ)
    (w u : Direction n) (a b : ℝ) (i : Fin (n+1)) (y : ℝ) :
    rel C f t (a • w + b • u) i y = a*rel C f t w i y + b*rel C f t u i y := by
  simp only [rel_eq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,←Finset.mul_sum]
  ring

end Wits.Gaussian.V13.Flow

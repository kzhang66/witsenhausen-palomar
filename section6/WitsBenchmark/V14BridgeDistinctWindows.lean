/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeWindowSum
public import WitsBenchmark.V14BridgeSixCutAlign

@[expose] public section

open Set Filter Topology MeasureTheory ProbabilityTheory
noncomputable section
namespace Wits.Gaussian.V14.Inward
open Parameters Reference ClassicalBounds ClassicalBounds.Strips Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 4800
variable {T : ℝ → ℝ} {x : ℝ} {d : Fin 12 → ℝ} {i : Fin 12}

def code : Fin 6 → ℕ := ![32,99,168,241,319,403]
private theorem grid : ∀ i j, i=j ∨ code i+63 ≤ code j ∨ code j+63 ≤ code i := by
  decide +kernel
theorem quant (i : Fin 6) :
    3.2 ≤ cut i ∧ (code i:ℝ) ≤ 10*cut i ∧ 10*cut i ≤ (code i:ℝ)+1 := by
  fin_cases i <;> norm_num [code,cut,pc1,pc2,pc3,pc4,pc5,pc6,Matrix.cons_val]
theorem lowest (i : Fin 6) : 3.2 ≤ cut i := (quant i).1

theorem gaps (i j : Fin 6) : i = j ∨ cut i+6.1 < cut j ∨ cut j+6.1 < cut i := by
  rcases grid i j with h|h|h
  · exact Or.inl h
  · have hh : (code i:ℝ)+63 ≤ code j := by exact_mod_cast h
    exact Or.inr (Or.inl (by linarith only [hh,(quant i).2.2,(quant j).2.1]))
  have hh : (code j:ℝ)+63 ≤ code i := by exact_mod_cast h
  exact Or.inr (Or.inr (by linarith only [hh,(quant j).2.2,(quant i).2.1]))

theorem distinct (i j : Fin 12) (x : ℝ) (hi : x ∈ window (center i))
    (hj : x ∈ window (center j)) : i = j := by
  have h : |center i-center j| ≤ 6.02 := by
    rw [window,mem_Icc] at hi hj
    exact abs_le.mpr ⟨by linarith [hi.2,hj.1],by linarith [hi.1,hj.2]⟩
  rw [Strips.center,Strips.center,abs_le] at h
  have hs : side i = side j := by
    by_contra hn
    cases hi' : side i <;> cases hj' : side j <;> simp [hi',hj'] at hn h <;>
      linarith [lowest (level i),lowest (level j)]
  have hl : level i = level j := by
    rw [hs] at h
    rcases gaps (level i) (level j) with hh|hh|hh
    · exact hh
    all_goals cases h' : side j <;> simp [h'] at h <;> linarith
  exact (key_round i).symm.trans ((congrArg₂ key hs hl).trans (key_round j))

def chargeRate (k : Fin 6) : ℝ := if k.val < 3 then 1.52/3 else 0
def cap (k : Fin 6) : ℝ := if k.val < 3 then 0.351 else 105
def fee (k : Fin 6) : ℝ := cap k * highD k * width k

theorem fees : (∑ i : Fin 12, fee (level i)) + 1.52/3*1.27e-9*0.167754 < 1.65e-10 := by
  norm_num [Fin.sum_univ_succ,fee,cap,highD,width,level,Matrix.cons_val]

theorem rate (k : Fin 6) : chargeRate k * width k ≤ 1.52/3 * 1.27e-9 := by
  fin_cases k <;> norm_num [chargeRate,width,Matrix.cons_val]

theorem at_band (ht : T ∈ classical.canonical) (hd : narrow d) (hx : x ∈ band d i) :
    F T x ≤ chargeRate (level i)*spent T (center i) + cap (level i)*highD (level i) := by
  have hn := (nearby hd hx).1
  obtain ⟨_,hr,hm⟩ := near i hn
  have hf : dens classical x ≤ highD (level i) := by
    apply high_on
    apply (covers hd).location (side i) (level i) x
    rwa [patch,key_round]
  unfold chargeRate cap
  split
  · have h₁ : |x-center i| ≤ 0.001 := by
      rw [zone,mem_Icc] at hn
      exact abs_le.mpr ⟨by linarith [hn.1],by linarith [hn.2]⟩
    have h₂ : 3 ≤ |x| := by linarith only [hr.1,lowest (level i)]
    linarith only [from_window ht h₁ h₂,hf]
  rw [zero_mul,zero_add,mul_comm (105:ℝ)]
  exact mul_le_mul hf (mid_energy ht (le_of_not_gt hm)) (pos T _) (signs _).2.2.le

end Wits.Gaussian.V14.Inward

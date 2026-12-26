/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14BridgeSixChebTrace

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.ClassicalBounds
open Parameters Search Reference TableBound Transfer Central
set_option maxHeartbeats 3800000
set_option maxRecDepth 4800
variable {p : Parameters} {T S P F : ℝ → ℝ}
variable {a b c d e t u v w x y z r l q U V B C W : ℝ} {m n i j : ℕ}

namespace Strips
def side (i : Fin 12) : Bool := decide (i.val < 6)
def level (i : Fin 12) : Fin 6 := ⟨i.val%6,Nat.mod_lt _ (by decide)⟩
def key (s : Bool) (i : Fin 6) : Fin 12 :=
  ⟨if s then i.val else i.val+6,by split <;> omega⟩
theorem key_round (i : Fin 12) : key (side i) (level i) = i := by
  fin_cases i <;> rfl
theorem level_key (s : Bool) (i : Fin 6) : level (key s i) = i := by
  cases s <;> fin_cases i <;> rfl
def center (i : Fin 12) := if side i then cut (level i) else -cut (level i)
def narrow (d : Fin 12 → ℝ) := ∀ i, |d i| ≤ width (level i)
def zone (i : Fin 12) := Icc (center i-0.001) (center i+0.001)
def band (d : Fin 12 → ℝ) (i : Fin 12) :=
  Ioo (min (center i) (center i+d i)) (max (center i) (center i+d i))
def patch (d : Fin 12 → ℝ) (s : Bool) (i : Fin 6) := band d (key s i)
def align (d : Fin 12 → ℝ) (x : ℝ) :=
  x + ∑ i, (band d i).indicator (fun _ => d i) x

theorem cut_range (i : Fin 6) : 3 < cut i ∧ cut i < 41 ∧ width i ≤ 1.19e-4 := by
  fin_cases i <;> norm_num [cut,width,pc1,pc2,pc3,pc4,pc5,pc6,Matrix.cons_val]

theorem cut_dist (i j : Fin 6) : i = j ∨ cut i+1 < cut j ∨ cut j+1 < cut i := by
  fin_cases i <;> fin_cases j <;> norm_num [cut,pc1,pc2,pc3,pc4,pc5,pc6,Matrix.cons_val]

theorem near (i : Fin 12) (hx : x ∈ zone i) :
    (side i = true ∧ 0 < x ∨ side i = false ∧ x < 0) ∧
    |x| ∈ Icc (cut (level i)-0.001) (cut (level i)+0.001) ∧ x ∈ mid := by
  have h := (cut_range (level i))
  rw [zone,mem_Icc,center] at hx
  change _ ∧ _ ∧ ¬ 49.4 < |x|
  cases hs : side i
  · simp only [hs,Bool.false_eq_true,if_false] at hx
    have h₀ : x < 0 := by linarith [hx.2,h.1]
    rw [abs_of_neg h₀]
    exact ⟨Or.inr ⟨rfl,h₀⟩,⟨by linarith [hx.2],by linarith [hx.1]⟩,by linarith [hx.1,h.2.1]⟩
  · simp only [hs,if_true] at hx
    have h₀ : 0 < x := by linarith [hx.1,h.1]
    rw [abs_of_pos h₀]
    exact ⟨Or.inl ⟨rfl,h₀⟩,hx,by linarith [hx.2,h.2.1]⟩

theorem separate (i j : Fin 12) (x : ℝ) (hx : x ∈ zone i) (hy : x ∈ zone j) : i = j := by
  obtain ⟨ha,⟨hb,hc⟩,_⟩ := near i hx
  obtain ⟨hd,⟨he,hf⟩,_⟩ := near j hy
  have hs : side i = side j := by
    rcases ha with ⟨hi,hx⟩|⟨hi,hx⟩ <;> rcases hd with ⟨hj,hy⟩|⟨hj,hy⟩ <;>
      first | exact hi.trans hj.symm | linarith only [hx,hy]
  have hl : level i = level j := by
    rcases cut_dist (level i) (level j) with heq|h|h
    · exact heq
    · linarith
    · linarith
  exact (key_round i).symm.trans ((congrArg₂ key hs hl).trans (key_round j))

variable {d : Fin 12 → ℝ} {k : Fin 12}
theorem band_cases (hx : x ∈ band d k) :
    center k < x ∧ x < center k+d k ∨ center k+d k < x ∧ x < center k := by
  rw [band,mem_Ioo] at hx
  rcases le_total (center k) (center k+d k) with h|h
  · rw [min_eq_left h,max_eq_right h] at hx
    exact Or.inl hx
  rw [min_eq_right h,max_eq_left h] at hx
  exact Or.inr hx

theorem nearby (hd : narrow d) (hx : x ∈ band d k) :
    x ∈ zone k ∧ x+d k ∈ zone k ∧ x+d k ∉ band d k ∧
    (x < center k ∧ x+d k < center k ∨ center k < x ∧ center k < x+d k) := by
  obtain ⟨ha,hb⟩ := abs_le.mp ((hd k).trans (cut_range _).2.2)
  have hn : x+d k ∉ band d k := by
    intro hy
    rcases band_cases hx with ⟨hc,he⟩|⟨hc,he⟩ <;>
      rcases band_cases hy with ⟨hf,hg⟩|⟨hf,hg⟩ <;> linarith
  rcases band_cases hx with ⟨hc,he⟩|⟨hc,he⟩
  · exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,hn,Or.inr ⟨hc,by linarith⟩⟩
  · exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩,hn,Or.inl ⟨he,by linarith⟩⟩

end Strips

end Wits.Gaussian.V14.ClassicalBounds

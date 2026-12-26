/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V13EndNodeRoundTerms_M

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology
noncomputable section
namespace Wits.Gaussian.V14.Outer
set_option maxRecDepth 12000
set_option maxHeartbeats 4200000
open V13
namespace Rows
def scaleH : ℕ := 10^30
def gridH : ℕ := 10^3
def valH (r : ℕ) := (r:ℝ)/gridH

def coefDen (k : ℕ) :=
  gridH^(2*k+1)*((2*k+1)*50^k*k.factorial)
def lowerTerm (r k : ℕ) :=
  (scaleH*r^(2*k+1))/coefDen k

theorem div_floor (x : ℕ) {d : ℕ} (hd : 0 < d) :
    ((x/d:ℕ):ℝ) ≤ (x:ℝ)/d ∧ (x:ℝ)/d ≤ ((x/d:ℕ):ℝ)+1 := by
  have hp : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [le_div_iff₀ hp,div_le_iff₀ hp]
  have he : x ≤ (x/d+1)*d := by
    rw [add_mul,one_mul]
    have h := Nat.mod_lt x hd
    have hh := Nat.mod_add_div x d
    rw [Nat.mul_comm d] at hh
    omega
  exact ⟨by exact_mod_cast Nat.div_mul_le_self x d,by exact_mod_cast he⟩

theorem term_enclosure (r k : ℕ) :
    (lowerTerm r k:ℝ) ≤ (scaleH:ℝ)*termG (valH r) k ∧
    (scaleH:ℝ)*termG (valH r) k ≤ (lowerTerm r k:ℝ)+1 := by
  have hd : 0 < coefDen k := by unfold coefDen gridH;positivity
  have he : (scaleH:ℝ)*termG (valH r) k = ((scaleH*r^(2*k+1):ℕ):ℝ)/coefDen k := by
    unfold termG valH coefDen
    push_cast
    rw [div_pow]
    simp only [div_eq_mul_inv,mul_inv_rev];ring
  rw [he];exact div_floor _ hd

def plusH (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if n%2=0 then plusH r n+lowerTerm r n else plusH r n

def minusH (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => if n%2=0 then minusH r n else minusH r n+lowerTerm r n

theorem sum_enclosure (r n : ℕ) :
    |(scaleH:ℝ)*areaPoly (valH r) n-((plusH r n:ℝ)-(minusH r n:ℝ))| ≤ n := by
  induction n with
  | zero => simp [areaPoly,plusH,minusH]
  | succ k ih =>
    rw [areaPoly] at ih ⊢
    rw [abs_le] at ih ⊢
    rw [Finset.sum_range_succ,plusH,minusH,Nat.cast_succ]
    have ⟨hl,hr⟩ := term_enclosure r k
    by_cases hh : k%2=0
    · rw [if_pos hh,if_pos hh,(Nat.even_iff.mpr hh).neg_one_pow,Nat.cast_add]
      constructor <;> linarith
    · rw [if_neg hh,if_neg hh,(Nat.odd_iff.mpr (by omega : k%2=1)).neg_one_pow,Nat.cast_add]
      constructor <;> linarith


end Rows

end Wits.Gaussian.V14.Outer

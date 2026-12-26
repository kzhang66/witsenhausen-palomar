/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.E17RiskAbsRun
public import WitsBenchmark.E17RiskCol_T
public import WitsBenchmark.CP85TallyTrialBins_M

@[expose] public section

/-! E.17, risk above 21, step 3: from the quarter cells to the statement of `OT.OK`. Row index `i = k+110`,
`k = -110..-34`; constant below, no value above. -/
open MeasureTheory ProbabilityTheory Set
noncomputable section
namespace Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
open Adjacent
set_option maxHeartbeats 1000000
set_option maxRecDepth 100000
set_option autoImplicit false
set_option exponentiation.threshold 200000

def outN (i : ℕ) : ℕ := dHi (leafLo 0 76 OUTP i)

/-- Quarter `j` of the node `-K/10`. -/
def quart (K j N A B : ℕ) : Bool :=
  also (also (Nat.ble 35 K) (also (Nat.ble K 110) (Nat.ble j 3))) (also (also
    (Nat.ble (Nat.mul 4 A) (Nat.add (Nat.mul (Nat.sub 4 j) (outN (Nat.sub 110 K))) (Nat.mul j (outN (Nat.sub 111 K)))))
    (Nat.ble (Nat.mul 4 B) (Nat.add (Nat.mul (Nat.sub 3 j) (outN (Nat.sub 110 K))) (Nat.mul (Nat.succ j) (outN (Nat.sub 111 K))))))
    (also (absVal (Nat.succ (Nat.sub (Nat.mul 4 K) (Nat.succ j))) N A) (absVal (Nat.sub (Nat.mul 4 K) (Nat.succ j)) N B)))

def Quart (K j : ℕ) : Prop := ∀ (Φ : Measure ℝ) (r u : ℝ), absentPacket Φ r → (j:ℝ) ≤ 4*u → 4*u ≤ j+1 →
  r ≤ Real.exp (-(K:ℝ)/10+u/10) → halfPaid Φ ≤ (1-u)*((outN (110-K):ℝ)/2097152000)+u*((outN (111-K):ℝ)/2097152000)

theorem quart_ok {K j N A B : ℕ} (h : quart K j N A B = true) : Quart K j := by
  intro Φ r u hp h₀ h₁ hr
  obtain ⟨h₂,h⟩ := also_true h
  obtain ⟨h₃,h₄⟩ := also_true h
  obtain ⟨a₁,h₂⟩ := also_true h₂
  obtain ⟨a₂,a₃⟩ := also_true h₂
  obtain ⟨b₁,b₂⟩ := also_true h₃
  obtain ⟨hA,hB⟩ := also_true h₄
  replace a₁ := le_of_ble a₁
  replace a₃ := le_of_ble a₃
  replace b₁ := leR b₁
  replace b₂ := leR b₂
  have key := abs_cell (u:=4*u-j) hA hB hp (by linarith only [h₀]) (by linarith only [h₁]) (by
    refine hr.trans (le_of_eq ?_)
    congr 1
    have : ((Nat.sub (Nat.mul 4 K) (Nat.succ j):ℕ):ℝ) = 4*K-(j+1) := by
      rw [Nat.sub_eq,Nat.cast_sub (by simp only [Nat.mul_eq];omega)]
      simp only [Nat.mul_eq]
      push_cast
      ring
    rw [this]
    ring)
  refine key.trans ?_
  have e₁ : ((4-j:ℕ):ℝ) = 4-(j:ℝ) := by rw [Nat.cast_sub (by omega)];norm_num
  have e₂ : ((3-j:ℕ):ℝ) = 3-(j:ℝ) := by rw [Nat.cast_sub a₃];norm_num
  simp only [Nat.add_eq,Nat.mul_eq,Nat.sub_eq,Nat.cast_add,Nat.cast_mul,e₁,e₂,Nat.succ_eq_add_one,Nat.cast_one,Nat.cast_ofNat] at b₁ b₂
  generalize ((outN (110-K):ℕ):ℝ) = x at *
  generalize ((outN (111-K):ℕ):ℝ) = y at *
  have h₅ := mul_le_mul_of_nonneg_left b₁ (sub_nonneg.mpr h₁)
  have h₆ := mul_le_mul_of_nonneg_left b₂ (sub_nonneg.mpr h₀)
  have h₇ : 4*((1-(4*u-j))*(A:ℝ)+(4*u-j)*B) ≤ 4*((1-u)*x+u*y) := by nlinarith only [h₅,h₆]
  have h₈ : (1-(4*u-j))*(A:ℝ)+(4*u-j)*B ≤ (1-u)*x+u*y := by linarith only [h₇]
  have h₉ := div_le_div_of_nonneg_right h₈ (by norm_num : (0:ℝ) ≤ 2097152000)
  refine le_trans (le_of_eq ?_) (h₉.trans (le_of_eq ?_)) <;> ring

def Node (K : ℕ) : Prop := ∀ (Φ : Measure ℝ) (r u : ℝ), absentPacket Φ r → 0 ≤ u → u ≤ 1 →
  r ≤ Real.exp (-(K:ℝ)/10+u/10) → halfPaid Φ ≤ (1-u)*((outN (110-K):ℝ)/2097152000)+u*((outN (111-K):ℝ)/2097152000)
theorem node_ok {K : ℕ} (h₀ : Quart K 0) (h₁ : Quart K 1) (h₂ : Quart K 2) (h₃ : Quart K 3) : Node K := by
  intro Φ r u hp u₀ u₁ hr
  rcases le_total (4*u) 1 with a|a
  · exact h₀ Φ r u hp (by push_cast;linarith only [u₀]) (by push_cast;linarith only [a]) hr
  rcases le_total (4*u) 2 with b|b
  · exact h₁ Φ r u hp (by push_cast;exact a) (by push_cast;linarith only [b]) hr
  rcases le_total (4*u) 3 with c|c
  · exact h₂ Φ r u hp (by push_cast;exact b) (by push_cast;linarith only [c]) hr
  exact h₃ Φ r u hp (by push_cast;exact c) (by push_cast;linarith only [u₁]) hr

theorem top_test : absVal 0 0 168192000000 = true := by decide +kernel
/-- Without any ratio. -/
theorem absent_top {Φ : Measure ℝ} {r : ℝ} (h : absentPacket Φ r) : halfPaid Φ ≤ 80.2002 := by
  have h₁ := absVal_ok top_test
  have h₂ := part_tr h (le_max_left r 0) (le_max_right r 0) 0 3200
  have e : tr (max r 0) 0 3200 = tr (Real.exp (-((0:ℕ):ℝ)/40)) 0 3200 := by
    unfold tr pr
    simp only [Nat.not_lt_zero,if_false]
  rw [e] at h₂
  have h₆ := layer_end (F:=0) (absent_tame h) (x:=((3200:ℕ):ℝ)/400) (by norm_num) le_rfl
  norm_num at h₁ h₂ h₆ ⊢
  linarith only [h₁,h₂,h₆]

/-- The risk above 21 without a next gap, node `k/10`. -/
def absents (k : ℤ) : ℤ := Int.ofNat (outN (Int.toNat (k+110)))

theorem outN_zero : ∀ i : ℕ, 77 ≤ i → outN i = 281474976710656 := by
  intro i hi
  unfold outN leafLo
  rw [cond_false]
  · rfl
  rcases h : Nat.ble i 76 with _|_
  · rfl
  exact absurd (le_of_ble h) (by omega)

theorem out_of_nodes (h : ∀ K, 35 ≤ K → K ≤ 110 → Node K) (k : ℤ) (w : ℕ) (hw : w ≤ 512) (Φ : Measure ℝ) (r : ℝ)
    (hp : absentPacket Φ r) (hr : r ≤ Real.exp (xr k w)) : halfPaid Φ ≤ rd (chordUp w (absents k) (absents (k+1))) := by
  refine le_trans ?_ (chord_real_up _ _)
  have hw' : (w:ℝ) ≤ 512 := by exact_mod_cast hw
  have w₀ : (0:ℝ) ≤ w := Nat.cast_nonneg w
  have e (k : ℤ) : ((absents k:ℤ):ℝ) = (outN (Int.toNat (k+110)):ℕ) := by unfold absents;simp
  rw [e,e]
  rcases lt_or_ge k (-110) with h₁|h₁
  · have i₁ : Int.toNat (k+110) = 0 := by omega
    have i₂ : Int.toNat (k+1+110) = 0 := by omega
    rw [i₁,i₂]
    have := h 110 (by norm_num) le_rfl Φ r 0 hp le_rfl zero_le_one (hr.trans (Real.exp_le_exp.mpr (by
      have : (k:ℝ) ≤ -111 := by exact_mod_cast Int.le_sub_one_of_lt h₁
      unfold xr
      push_cast
      linarith only [this,hw'])))
    refine this.trans (le_of_eq ?_)
    norm_num
    ring
  rcases lt_or_ge k (-34) with h₂|h₂
  · obtain ⟨K,rfl⟩ : ∃ K : ℕ, k = -(K:ℤ) := ⟨Int.toNat (-k),by omega⟩
    have i₁ : Int.toNat (-(K:ℤ)+110) = 110-K := by omega
    have i₂ : Int.toNat (-(K:ℤ)+1+110) = 111-K := by omega
    rw [i₁,i₂]
    refine h K (by omega) (by omega) Φ r (w/512) hp (by positivity) (by linarith only [hw']) (hr.trans (le_of_eq ?_))
    unfold xr
    congr 1
    push_cast
    ring
  have i₂ : outN (Int.toNat (k+1+110)) = 281474976710656 := outN_zero _ (by omega)
  rw [i₂]
  have top := absent_top hp
  rcases Nat.eq_zero_or_pos w with rfl|h₃
  · rcases eq_or_lt_of_le h₂ with h₄|h₄
    · obtain rfl : k = -34 := h₄.symm
      have := h 35 le_rfl (by norm_num) Φ r 1 hp zero_le_one le_rfl (hr.trans (le_of_eq (by
        unfold xr
        congr 1
        norm_num)))
      refine this.trans (le_of_eq ?_)
      rw [show Int.toNat (-34+110) = 111-35 by decide]
      push_cast
      ring
    rw [outN_zero _ (by omega)]
    refine top.trans ?_
    norm_num
  refine top.trans ?_
  have h₅ : (1:ℝ) ≤ w := by exact_mod_cast h₃
  have h₆ : (0:ℝ) ≤ (1-(w:ℝ)/512)*((outN (Int.toNat (k+110)):ℕ)/2097152000) :=
    mul_nonneg (by linarith only [hw']) (by positivity)
  push_cast at h₆ ⊢
  linarith only [h₅,h₆]

end Wits.Gaussian.V14.Inward.Reach.Joint.CutData.Sweep.Light.Risk
end

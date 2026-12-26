/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.EZa

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 50000
/-! Endpoint matrix, part 23: the certificate inputs read back from the reference data. -/
open Finset
noncomputable section
namespace Wits.Gaussian.V14.Red.EP
open V13.FixedPath V11 V13.Flow Phase Phase.Ellipse Phase.Hessian Phase.Hessian.Tight Inward.Reach.NodeBudget
section fit
variable {θ : ℝ} {v w : Fin 14 → ℝ}
def mR (θ : ℝ) (w : Fin 14 → ℝ) (c : Fin 13) (j : Fin 48) : ℝ := moveM θ w (c,j)
def uR (θ : ℝ) (w : Fin 14 → ℝ) (c : Fin 13) (j : Fin 48) : ℝ := moveU θ w (c,j)
def UL (θ : ℝ) (w : Fin 14 → ℝ) (c : Fin 13) : ℝ := raised θ w c (pointW (displaced θ w) c (-1))
def UR (θ : ℝ) (w : Fin 14 → ℝ) (c : Fin 13) : ℝ := raised θ w c (pointW (displaced θ w) c 1)
/-- the allowed motion, in units of 1/S -/
def sigN (c : ℕ) : ℕ := Nat.add (Nat.mul 1000 (sgt c)) 0
theorem sig_chk : ∀ c : Fin 13, (if c = 0 ∨ c = 12 then 870418 else if c.val < 2 ∨ 10 < c.val then 131418 else 9098)*S+1000000000 ≤ 1000000000*sgt c ∧ 1000000*sgt c ≤ 880*S ∧
    runN (fun j => Nat.add (Nat.sub (Nat.add (adN (du (Nat.add (Nat.mul 48 c) j)) H39) (sgt c)) 151182848819) 0) 48 = 0 ∧ eLp c+eLn c+sgt c ≤ 151182848819 ∧ eRp c+eRn c+sgt c ≤ 151182848819 ∧ 1532 ≤ Pn c ∧ Pn c ≤ 12718 := by decide +kernel
theorem cap_le (c : Fin 13) : signalCap c+1/S ≤ σr c := by
  have h := (sig_chk c).1
  have hS := S_pos
  have h : ((if c = 0 ∨ c = 12 then 870418 else if c.val < 2 ∨ 10 < c.val then 131418 else 9098:ℕ):ℝ)*S+1000000000 ≤ 1000000000*sgt c := by exact_mod_cast h
  have hc : signalCap c ≤ ((if c = 0 ∨ c = 12 then 870418 else if c.val < 2 ∨ 10 < c.val then 131418 else 9098:ℕ):ℝ)/1000000000 := by
    unfold signalCap reachCap liftCap
    by_cases h₀ : c = 0 ∨ c = 12
    · have h₁ : c.val < 2 ∨ 10 < c.val := by rcases h₀ with rfl|rfl <;> decide
      rw [if_pos h₀,if_pos h₁,if_pos h₀]; norm_num
    · by_cases h₁ : c.val < 2 ∨ 10 < c.val
      · rw [if_neg h₀,if_pos h₁,if_neg h₀,if_pos h₁]; norm_num
      · rw [if_neg h₀,if_neg h₁,if_neg h₀,if_neg h₁]; norm_num
  unfold σr
  rw [le_div_iff₀ hS,add_mul,div_mul_cancel₀ _ hS.ne']
  have := mul_le_mul_of_nonneg_right hc hS.le
  linarith
theorem σ_pos (c : Fin 13) : 0 ≤ σr c := div_nonneg (Nat.cast_nonneg _) S_pos.le
theorem σ_small (c : Fin 13) : σr c ≤ 0.00088 := by
  have h : (1000000*sgt c:ℝ) ≤ 880*S := by exact_mod_cast (sig_chk c).2.1
  unfold σr; rw [div_le_iff₀ S_pos]; linarith
theorem sub_aux {x y z : ℕ} (h : Nat.add (Nat.sub (Nat.add x y) z) 0 = 0) : x+y ≤ z := Nat.sub_eq_zero_iff_le.mp h
theorem d_ok (c : Fin 13) (j : Fin 48) : |dr c j|+σr c ≤ 0.1375 := by
  have h := runN_zero (sig_chk c).2.2.1 j j.2
  have h : adN (du (48*c+j)) H39+sgt c ≤ 151182848819 := sub_aux h
  have h : ((adN (du (48*c+j)) H39:ℕ):ℝ)+sgt c ≤ 151182848819 := by exact_mod_cast h
  rw [adN_real] at h
  have hS := S_pos
  unfold dr σr dP2 P2.v; rw [abs_div,abs_of_pos hS,← add_div,div_le_iff₀ hS]
  refine h.trans ?_; norm_num [S]
theorem e_ok (c : Fin 13) : |eLr c|+σr c ≤ 0.1375 ∧ |eRr c|+σr c ≤ 0.1375 := by
  have hS := S_pos
  have aux (a : P2) (h : a.p+a.n+sgt c ≤ 151182848819) : |a.v/S|+σr c ≤ 0.1375 := by
    have h : (a.p:ℝ)+a.n+sgt c ≤ 151182848819 := by exact_mod_cast h
    have := abs_v a
    unfold σr; rw [abs_div,abs_of_pos hS,← add_div,div_le_iff₀ hS]; norm_num [S]; linarith
  exact ⟨aux (eLt c) (sig_chk c).2.2.2.1,aux (eRt c) (sig_chk c).2.2.2.2.1⟩
theorem near_tri {x a b c s e : ℝ} (h₁ : |x-a| < s) (h₂ : |a-b-c| ≤ e) (h : s+e ≤ σr 0 ∨ True) : |x-b-c| ≤ s+e := by
  rw [show x-b-c = (x-a)+(a-b-c) by ring]; exact (abs_add_le _ _).trans (add_le_add h₁.le h₂)
theorem test_ok (fit : Inputs θ v w) (c : Fin 13) (j : Fin 48) : |raised θ w c (moveX θ v c j)-Cr c-dr c j| ≤ σr c :=
  (near_tri (fit.point c _ (.inr (.inr ⟨j,rfl⟩))).2 (u_ok c j) (.inr trivial)).trans (cap_le c)
theorem UL_ok (fit : Inputs θ w w) (c : Fin 13) : |UL θ w c-Cr c-eLr c| ≤ σr c :=
  (near_tri (fit.point c _ (.inl rfl)).2 (eL_ok c) (.inr trivial)).trans (cap_le c)
theorem UR_ok (fit : Inputs θ w w) (c : Fin 13) : |UR θ w c-Cr c-eRr c| ≤ σr c :=
  (near_tri (fit.point c _ (.inr (.inl rfl))).2 (eR_ok c) (.inr trivial)).trans (cap_le c)
theorem env_ok (fit : Inputs θ w w) (sμ : ∀ c, |∑ j, μr c j-1| ≤ 1/10^6) : EnvR (mR θ w) (uR θ w) (UL θ w) (UR θ w) := by
  refine ⟨⟨fun c j => ?_,fun c j => (m_ok c j).1,fun c => (m_ok c 0).2.1,fun c j => test_ok fit c j,fun c j => ?_,d_ok,σ_pos,σ_small,fun c => ?_⟩,sμ,fun _ => rfl,fun _ => rfl,fun c => ?_,fun c => ?_⟩
  · have := (fit.mass c j).1; obtain ⟨h₁,h₂,h₃⟩ := m_ok c j
    have hp := mul_pos h₂ h₁
    unfold mR; linarith [(abs_le.mp h₃).1]
  · obtain ⟨h₁,h₂⟩ := fit.mass c j; obtain ⟨h₃,h₄,h₅⟩ := m_ok c j
    have hp := mul_pos h₄ h₃
    unfold mR; rw [abs_le]; constructor <;> linarith [(abs_le.mp h₅).1,(abs_le.mp h₅).2]
  · have h := (sig_chk c).2.2.2.2.2
    have h₁ : (1532:ℝ) ≤ Pn c := by exact_mod_cast h.1
    have h₂ : (Pn c:ℝ) ≤ 12718 := by exact_mod_cast h.2
    unfold Cr yN; rw [abs_le]; constructor <;> linarith
  · have h₁ := UL_ok fit c; have h₂ := (e_ok c).1
    calc _ = |(UL θ w c-Cr c-eLr c)+eLr c| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
  · have h₁ := UR_ok fit c; have h₂ := (e_ok c).2
    calc _ = |(UR θ w c-Cr c-eRr c)+eRr c| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
      _ ≤ _ := by linarith
def musN (c : ℕ) : ℕ := nearN ⟨Nat.mul 1000000 (runN (fun j => mu (Nat.add (Nat.mul 48 c) j)) 48),0⟩ ⟨Nat.mul 1000000 1180591620717411303424,0⟩ 1180591620717411303424
theorem mus_chk : ∀ c : Fin 13, musN c = 0 := by decide +kernel
theorem mus_ok (c : Fin 13) : |∑ j, μr c j-1| ≤ 1/10^6 := by
  have h := nearN_ok (mus_chk c)
  unfold P2.v at h
  rw [runN_sum] at h
  have e : ∑ j, μr c j = ((∑ i ∈ range 48, mu (Nat.add (Nat.mul 48 c) i):ℕ):ℝ)/2^70 := by
    unfold μr
    rw [← sum_div,Nat.cast_sum,← Fin.sum_univ_eq_sum_range (fun i => ((mu (Nat.add (Nat.mul 48 c) i):ℕ):ℝ)) 48]; rfl
  rw [e]
  generalize (∑ i ∈ range 48, mu (Nat.add (Nat.mul 48 c) i)) = x at h ⊢
  rw [abs_le] at h ⊢
  push_cast [Nat.mul_eq] at h
  constructor <;> norm_num <;> linarith [h.1,h.2]
theorem envR (fit : Inputs θ w w) : EnvR (mR θ w) (uR θ w) (UL θ w) (UR θ w) := env_ok fit mus_ok
end fit
end Wits.Gaussian.V14.Red.EP

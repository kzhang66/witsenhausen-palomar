/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V22Mem

@[expose] public section

/-! Rounding, linear combinations, constants, and the scalar shape. -/
namespace W22
open W19 Finset
set_option autoImplicit false
variable {L₀ : ℕ} {ι : Type} {h : Sh} {M : Marks L₀} {σ x y : ι → ℝ}

theorem z_of {v : ℤ} (h : v ≠ 0 → False) : v = 0 := Classical.byContradiction h
theorem ble_true {a b : ℕ} (h : Nat.ble a b = true) : a ≤ b := Nat.le_of_ble_eq_true h
theorem chk_ok {X u w z r : ℕ} (H : u+w+z < h.lim → InX h M σ x X u w z r) : In h M σ x (chk h X u w z r) := by
  unfold chk cd
  cases hb : Nat.ble (Nat.succ (Nat.add (Nat.add u w) z)) h.lim
  · trivial
  · exact H (ble_true hb)

theorem round_facts {t : ℤ} {s : ℕ} (hs : 1 ≤ s) :
    |(t+2^(s-1))/2^s| ≤ |t| ∧ |(t:ℝ)/2^s-(((t+2^(s-1))/2^s:ℤ):ℝ)| ≤ 1 := by
  obtain ⟨q,rfl⟩ : ∃ q, s = q+1 := ⟨s-1,by omega⟩
  rw [Nat.add_sub_cancel]
  have hp : (1:ℤ) ≤ 2^q := one_le_pow₀ (by norm_num)
  have hs : (2:ℤ)^(q+1) = 2*2^q := by rw [pow_succ]; ring
  have h₀ : (0:ℤ) < 2^(q+1) := by positivity
  have h₁ := Int.mul_ediv_add_emod (t+2^q) (2^(q+1))
  have h₂ := Int.emod_nonneg (t+2^q) h₀.ne'
  have h₃ := Int.emod_lt_of_pos (t+2^q) h₀
  set d := (t+2^q)/2^(q+1) with hd
  set e := (t+2^q)%2^(q+1)
  rw [hs] at h₁ h₃
  constructor
  · rcases lt_trichotomy d 0 with hd | hd | hd
    · rw [abs_of_neg hd]
      refine le_trans ?_ (neg_le_abs t)
      nlinarith
    · rw [hd,abs_zero]; exact abs_nonneg _
    · rw [abs_of_pos hd]
      refine le_trans ?_ (le_abs_self t)
      nlinarith
  · have hp' : (0:ℝ) < 2^(q+1) := by positivity
    have e₁ : (t:ℝ)+2^q = 2^(q+1)*d+e := by
      have : t+2^q = 2^(q+1)*d+e := by rw [hs]; linarith
      exact_mod_cast this
    have e₂ : (0:ℝ) ≤ e := by exact_mod_cast h₂
    have e₃ : (e:ℝ) < 2*2^q := by exact_mod_cast h₃
    have e₄ : (2:ℝ)^(q+1) = 2*2^q := by rw [pow_succ]; ring
    have e₅ : (0:ℝ) < 2^q := by positivity
    have e₆ : (t:ℝ)/2^(q+1)-d = (e-2^q)/2^(q+1) := by
      rw [div_sub' hp'.ne']
      congr 1
      linarith
    rw [e₆,abs_div,abs_of_pos hp',div_le_one hp',e₄,abs_le]
    constructor <;> linarith

theorem close_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {e : ℕ} {A : W} (hA : Raw h M σ x A)
    (hy : ∀ i, |y i-x i| *2^h.s ≤ e) : In h M σ y (close h e A) := by
  cases A with
  | bad => trivial
  | mk p n m r =>
  show In h M σ y (cd (Nat.ble (Nat.succ m) h.lim2)
    (rnd2 h (((h.O2+p-n) >>> h.s) &&& h.msk) (e+Nat.succ (r >>> h.s))) T.bad)
  cases hb : Nat.ble (Nat.succ m) h.lim2
  · trivial
  have hm : m < 2^(h.k-1) := by rw [←hf.lim2]; exact ble_true hb
  obtain ⟨t,s₀,s₁,s₂,s₃⟩ := hA.ex
  have hs := hf.s
  have hk := hf.k
  have hkk := hf.kk
  have hK := hf.K
  set κ := h.kk with hκ
  have hks : h.k = κ+h.s := by omega
  have ht : ∀ l < h.L, |t l| < 2^(h.k-1) := fun l hl => by
    have h₁ := (norm1_digit (f:=t) hl).trans s₂
    have h₂ : (m:ℤ) < 2^(h.k-1) := by exact_mod_cast hm
    linarith
  have p1 : (2:ℤ)^h.k = 2*2^(h.k-1) := by rw [←pow_succ']; congr 1; omega
  have p2 : (2:ℤ)^h.k = 2^κ*2^h.s := by rw [←pow_add,hks]
  have p3 : (2:ℤ)^h.s = 2*2^(h.s-1) := by rw [←pow_succ']; congr 1; omega
  have p4 : (4:ℤ)*2^h.s ≤ 2^h.k := by
    rw [show (4:ℤ) = 2^2 by norm_num,←pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have p5 : (0:ℤ) < 2^h.s := by positivity
  have p6 : (0:ℤ) < 2^κ := by positivity
  set d : ℕ → ℤ := fun l => (t l+2^(h.s-1))/2^h.s with hd
  have hdt : ∀ l, |d l| ≤ |t l| := fun l => (round_facts (by omega)).1
  have hd0 : ∀ l, d l ≠ 0 → t l ≠ 0 := fun l hl h0 => hl (by
    have := hdt l
    rw [h0,abs_zero] at this
    exact abs_nonpos_iff.mp this)
  have hdb : ∀ l < h.L, |d l| < 2^κ := by
    intro l hl
    have h₁ := abs_lt.mp (ht l hl)
    have h₂ : d l < 2^κ := by
      refine Int.ediv_lt_of_lt_mul p5 ?_
      rw [←p2]; linarith
    have h₃ : -2^κ+1 ≤ d l := by
      refine (Int.le_ediv_iff_mul_le p5).mpr ?_
      have : (-2^κ+1)*2^h.s = -(2^κ*2^h.s)+2^h.s := by ring
      rw [this,←p2]; linarith
    exact abs_lt.mpr ⟨by linarith,h₂⟩
  -- the rounded lanes
  have hY : ((h.O2+p-n) >>> h.s) &&& h.msk = encN h.K h.L (fun l => (d l+2^κ).toNat) := by
    have h₁ : ∀ l < h.L, 0 ≤ t l+2^(h.s-1)+2^h.k := fun l hl => by
      have := (abs_lt.mp (ht l hl)).1
      have : (0:ℤ) < 2^(h.s-1) := by positivity
      linarith
    have h₂ : ((h.O2:ℤ)+p)-n = ((encN h.K h.L (fun l => (t l+2^(h.s-1)+2^h.k).toNat):ℕ):ℤ) := by
      rw [add_sub_assoc,s₁,hf.O2,enc_cast,enc_cast,enc_add]
      refine enc_congr fun l hl => ?_
      rw [Int.toNat_of_nonneg (h₁ l hl)]
      push_cast
      ring
    have h₃ : h.O2+p-n = encN h.K h.L (fun l => (t l+2^(h.s-1)+2^h.k).toNat) := by omega
    rw [h₃,hf.msk,←ones_mul,shift_mask (by omega)]
    · refine encN_congr fun l hl => ?_
      have h₄ : (((t l+2^(h.s-1)+2^h.k).toNat/2^h.s:ℕ):ℤ) = d l+2^κ := by
        push_cast
        rw [Int.toNat_of_nonneg (h₁ l hl),p2,Int.add_mul_ediv_right _ _ p5.ne']
      have := (abs_lt.mp (hdb l hl)).1
      omega
    · intro l hl
      have h₄ := (abs_lt.mp (ht l hl)).2
      have h₅ : (((t l+2^(h.s-1)+2^h.k).toNat:ℕ):ℤ) < ((2^h.K:ℕ):ℤ) := by
        rw [Int.toNat_of_nonneg (h₁ l hl),hK]
        push_cast
        rw [pow_succ]
        linarith
      exact_mod_cast h₅
  rw [hY]
  have hκK : κ < h.K := by omega
  have hA' := abs_lanes hκK hdb
  rw [←hf.low,←hf.one,←hf.lw] at hA'
  show In h M σ y (rnd3 h (encN h.K h.L (fun l => (d l+2^κ).toNat)) ((encN h.K h.L (fun l => (d l+2^κ).toNat) &&& h.low) ^^^
    (h.low-((encN h.K h.L (fun l => (d l+2^κ).toNat) >>> h.kk) &&& h.one)*h.lw)) (e+Nat.succ (r >>> h.s)))
  rw [hA']
  -- digit sums
  have hu : ∀ l < h.L, nabs (d l) < 2^h.K := fun l hl => by
    have h₁ : (nabs (d l):ℤ) < ((2^h.K:ℕ):ℤ) := by
      refine lt_of_le_of_lt (nabs_le _) ((hdb l hl).trans_le ?_)
      push_cast
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    exact_mod_cast h₁
  have hsum : ∑ l ∈ range h.L, nabs (d l) < 2^h.K-1 := by
    have h₁ : ((∑ l ∈ range h.L, nabs (d l):ℕ):ℤ) ≤ m := by
      push_cast
      exact (sum_le_sum fun l _ => (nabs_le _).trans (hdt l)).trans s₂
    have h₂ : ∑ l ∈ range h.L, nabs (d l) ≤ m := by exact_mod_cast h₁
    have h₃ : 2^h.K = 4*2^(h.k-1) := by
      rw [show (4:ℕ) = 2^2 by norm_num,←pow_add]; congr 1; omega
    have h₄ : 0 < 2^(h.k-1) := by positivity
    omega
  have m₁ := mask_sum (p:=h.pa) hu hsum
  have m₂ := mask_sum (p:=h.pb) hu hsum
  have m₃ := mask_sum (p:=h.pc) hu hsum
  have m₄ := mask_sum (p:=fun l => ¬ l%h.E ≤ h.D) hu hsum
  rw [←hf.ka,←hf.top] at m₁
  rw [←hf.kb,←hf.top] at m₂
  rw [←hf.kc,←hf.top] at m₃
  rw [←hf.dr,←hf.top] at m₄
  show In h M σ y (chk h ((encN h.K h.L (fun l => (d l+2^κ).toNat) &&& h.keep)+h.fix)
    ((encN h.K h.L (fun l => nabs (d l)) &&& h.ka)%h.top+h.na) ((encN h.K h.L (fun l => nabs (d l)) &&& h.kb)%h.top+h.nw)
    ((encN h.K h.L (fun l => nabs (d l)) &&& h.kc)%h.top+h.nz)
    (e+Nat.succ (r >>> h.s)+(encN h.K h.L (fun l => nabs (d l)) &&& h.dr)%h.top+h.pad))
  rw [m₁,m₂,m₃,m₄]
  refine chk_ok fun hlim => ⟨hlim,?_⟩
  have hE := hf.E
  have hLE : h.E*(1+h.nb) ≤ h.L := by rw [hf.L]; exact Nat.mul_le_mul_left _ (by omega)
  have hEL : h.E ≤ h.E*(1+h.nb) := Nat.le_mul_of_pos_right _ (by omega)
  set a : ℕ → ℤ := fun l => if h.pa l then d l else 0 with ha
  set b : ℕ → ℤ := fun l => if h.pb l then d l else 0 with hb'
  set c : ℕ → ℤ := fun l => if l < h.L ∧ h.pc l then d l else 0 with hc
  have hsplit : ∀ l < h.L, a l+b l+c l = if l%h.E ≤ h.D then d l else 0 := by
    intro l hl
    simp only [ha,hb',hc,Sh.pa,Sh.pb,Sh.pc]
    by_cases h₁ : l%h.E ≤ h.D
    · rcases lt_or_ge l h.E with h₂ | h₂
      · simp [h₁,h₂,not_le.mpr h₂,not_le.mpr (lt_of_lt_of_le h₂ hEL)]
      · rcases lt_or_ge l (h.E*(1+h.nb)) with h₃ | h₃
        · simp [h₁,h₂,h₃,not_lt.mpr h₂,not_le.mpr h₃]
        · simp [h₁,h₂,h₃,not_lt.mpr h₂,not_lt.mpr h₃,hl]
    · simp [h₁]
  have norms : ∀ (p : ℕ → Prop) [DecidablePred p] (n : ℕ), (∑ l ∈ range h.L, if p l then 1 else 0) ≤ n →
      norm1 h.L (fun l => if p l then d l else 0) ≤ ((∑ l ∈ range h.L, if p l then nabs (d l) else 0)+n:ℕ) := by
    intro p _ n hn
    have h₁ : norm1 h.L (fun l => if p l then d l else 0) ≤
        ((∑ l ∈ range h.L, if p l then nabs (d l) else 0)+(∑ l ∈ range h.L, if p l then 1 else 0):ℕ) := by
      unfold norm1
      push_cast
      rw [←sum_add_distrib]
      refine sum_le_sum fun l _ => ?_
      split_ifs
      · refine (le_nabs _).trans ?_
        split_ifs <;> simp
      · simp
    refine h₁.trans ?_
    exact_mod_cast Nat.add_le_add_left hn _
  refine ⟨a,b,c,?_,?_,?_,?_,norms h.pa _ hf.na,norms h.pb _ hf.nw,?_,fun i => ?_⟩
  · intro l hl
    by_contra hn
    exact hl (if_neg hn)
  · intro l hl
    by_cases hn : h.pb l
    · refine ⟨hn,s₀ l (hd0 l fun h0 => hl ?_)⟩
      simp only [hb',if_pos hn,h0]
    · exact absurd (if_neg hn) hl
  · intro l hl
    by_contra hn
    exact hl (if_neg hn)
  · rw [hf.keep,encN_and h.L _ _ (fun l hl => toNat_lt (hdb l hl) hκK) (fun l _ => by
      have : 0 < 2^h.K := by positivity
      split_ifs <;> omega),hf.fix,encN_add',hf.O,enc_cast,enc_cast,enc_add]
    refine enc_congr fun l hl => ?_
    rw [hsplit l hl]
    have h₁ := (abs_lt.mp (hdb l hl)).1
    have h₂ : 2^κ ≤ 2^h.k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h₃ : (((d l+2^κ).toNat:ℕ):ℤ) = d l+2^κ := Int.toNat_of_nonneg (by linarith)
    by_cases h₄ : l%h.E ≤ h.D
    · simp only [if_pos h₄]
      rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (toNat_lt (hdb l hl) hκK),Nat.cast_add,h₃,Nat.cast_sub h₂]
      push_cast
      ring
    · simp only [if_neg h₄,Nat.and_zero]
      push_cast
      ring
  · have : norm1 h.L c = norm1 h.L (fun l => if h.pc l then d l else 0) := by
      unfold norm1
      refine sum_congr rfl fun l hl => ?_
      simp only [hc,mem_range.mp hl,true_and]
    rw [this]
    exact norms h.pc _ hf.nz
  · rw [←pair_add,←pair_add]
    have hp : (0:ℝ) < 2^h.s := by positivity
    have h₁ : |pair h.L (lane h M (σ i)) t/2^h.s-pair h.L (lane h M (σ i)) (fun l => a l+b l+c l)| ≤
        ((∑ l ∈ range h.L, if ¬ l%h.E ≤ h.D then nabs (d l) else 0)+h.pad:ℕ) := by
      have h₂ : |pair h.L (lane h M (σ i)) t/2^h.s-pair h.L (lane h M (σ i)) (fun l => a l+b l+c l)| ≤
          ((∑ l ∈ range h.L, if ¬ l%h.E ≤ h.D then nabs (d l) else 0)+(∑ l ∈ range h.L, if l%h.E ≤ h.D then 1 else 2):ℕ) := by
        unfold pair
        rw [sum_div,←sum_sub_distrib]
        refine (abs_sum_le_sum_abs _ _).trans ?_
        push_cast
        rw [←sum_add_distrib]
        refine sum_le_sum fun l hl => ?_
        have h₃ := (round_facts (t:=t l) (s:=h.s) (by omega)).2
        have h₄ := lane_le h M (hσ i) l
        beta_reduce
        have h₀ := hsplit l (mem_range.mp hl)
        have h₀ : (a l:ℝ)+b l+c l = ((if l%h.E ≤ h.D then d l else 0:ℤ):ℝ) := by rw [←h₀]; push_cast; ring
        rw [h₀]
        have e₁ : ∀ z : ℤ, (t l:ℝ)*lane h M (σ i) l/2^h.s-(z:ℝ)*lane h M (σ i) l =
          ((t l:ℝ)/2^h.s-z)*lane h M (σ i) l := fun z => by ring
        rw [e₁,abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) h₄).trans ?_
        by_cases h₅ : l%h.E ≤ h.D
        · rw [if_pos h₅,if_neg (not_not.mpr h₅),if_pos h₅]
          simpa using h₃
        · rw [if_neg h₅,if_pos h₅,if_neg h₅]
          have h₆ : (|d l|:ℤ) ≤ (nabs (d l):ℤ)+1 := (le_nabs _).trans (by split_ifs <;> simp)
          have h₇ : |((d l:ℤ):ℝ)| ≤ ((nabs (d l):ℕ):ℝ)+1 := by exact_mod_cast h₆
          have h₈ : (t l:ℝ)/2^h.s-((0:ℤ):ℝ) = ((t l:ℝ)/2^h.s-((d l:ℤ):ℝ))+((d l:ℤ):ℝ) := by push_cast; ring
          rw [h₈]
          refine (abs_add_le _ _).trans ?_
          have : |(t l:ℝ)/2^h.s-((d l:ℤ):ℝ)| ≤ 1 := h₃
          push_cast
          linarith
      refine h₂.trans ?_
      exact_mod_cast Nat.add_le_add_left hf.pad _
    have h₂ : |x i*2^h.s-pair h.L (lane h M (σ i)) t/2^h.s| ≤ ((r >>> h.s:ℕ):ℝ)+1 := by
      have e₁ : x i*2^h.s-pair h.L (lane h M (σ i)) t/2^h.s = (x i*2^(2*h.s)-pair h.L (lane h M (σ i)) t)/2^h.s := by
        rw [two_mul,pow_add]; field_simp; (try ring)
      rw [e₁,abs_div,abs_of_pos hp]
      exact ((div_le_div_iff_of_pos_right hp).mpr (s₃ i)).trans (shift_nat _ _)
    have h₃ := hy i
    have h₃ : |(y i-x i)*2^h.s| ≤ e := by rw [abs_mul,abs_of_pos hp]; exact h₃
    have e₂ : y i*2^h.s-pair h.L (lane h M (σ i)) (fun l => a l+b l+c l) = (y i-x i)*2^h.s+
      (x i*2^h.s-pair h.L (lane h M (σ i)) t/2^h.s)+
      (pair h.L (lane h M (σ i)) t/2^h.s-pair h.L (lane h M (σ i)) (fun l => a l+b l+c l)) := by ring
    rw [e₂]
    refine (abs_add_three _ _ _).trans ?_
    push_cast at h₁ ⊢
    linarith

theorem raw_ok (σ : ι → ℝ) {x : ι → ℝ} {r : ℕ} (hx : ∀ i, |x i| *2^(2*h.s) ≤ r) : Raw h M σ x (raw r) := by
  refine ⟨fun _ => 0,fun l hl => absurd rfl hl,by simp [enc],by simp [norm1],fun i => ?_⟩
  rw [pair_zero,sub_zero,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^(2*h.s))]
  exact hx i
theorem raw0 (σ : ι → ℝ) : Raw h M σ (fun _ => 0) (raw 0) := raw_ok σ fun i => by simp

theorem linT_ok (hσ : ∀ i, |σ i| ≤ 1) (neg : Bool) {c e : ℕ} {κ : ℝ} (hκ : |κ*2^h.s-c| ≤ e) {A : W} {P : T}
    {x₀ : ι → ℝ} (hA : Raw h M σ x₀ A) (hP : In h M σ x P) :
    Raw h M σ (fun i => x₀ i+sg neg*(κ*x i)) (linT h neg c e A P) := by
  cases A with
  | bad => trivial
  | mk p n mm rm =>
  cases P with
  | bad => trivial
  | mk X u w z r =>
  obtain ⟨t,s₀,s₁,s₂,s₃⟩ := hA.ex
  obtain ⟨a,b,d,sa,sb,sd,hX,na,nb,nd,hx⟩ := hP.ex
  have hmag := InX.mag hσ hP
  refine put_ok (t:=t) (t':=fun l => (c:ℤ)*(a l+b l+d l)) (v:=fun i => κ*x i) (P:=c*X) (N:=c*h.O) s₀ s₁ (fun l hl => ?_) ?_ ?_ fun i => ?_
  · have h₀ := right_ne_zero_of_mul hl
    intro h₁ h₂
    by_cases hb : b l = 0
    · by_cases ha : a l = 0
      · have := (sd l fun h₃ => h₀ (by rw [ha,hb,h₃]; rfl)).2.1
        omega
      · have := (sa l ha).1
        omega
    · exact (sb l hb).2 h₁ h₂
  · rw [enc_smul]
    push_cast
    rw [hX]
    ring
  · rw [norm1_smul,abs_of_nonneg (Int.natCast_nonneg c)]
    have : norm1 h.L (fun l => a l+b l+d l) ≤ (u:ℤ)+w+z :=
      (norm1_add.trans (add_le_add norm1_add le_rfl)).trans (by linarith)
    show _ ≤ ((mm+c*(u+w+z):ℕ):ℤ)
    push_cast
    exact add_le_add s₂ (mul_le_mul_of_nonneg_left this (Int.natCast_nonneg c))
  · show _ ≤ ((rm+(c*r+e*((u+w+z)+r)):ℕ):ℝ)
    push_cast
    refine add_le_add (s₃ i) ?_
    rw [pair_smul,pair_add,pair_add,Int.cast_natCast]
    have e₁ : κ*x i*2^(2*h.s)-c*(pair h.L (lane h M (σ i)) a+pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) d) =
        c*(x i*2^h.s-(pair h.L (lane h M (σ i)) a+pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) d))+
        (κ*2^h.s-c)*(x i*2^h.s) := by rw [two_mul,pow_add]; ring
    rw [e₁]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg c)]
      exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg c)
    · rw [abs_mul,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^h.s)]
      have := hmag i
      push_cast at this
      exact mul_le_mul hκ this (by positivity) (Nat.cast_nonneg e)

theorem lane_zero (h : Sh) (M : Marks L₀) (σ : ℝ) : lane h M σ 0 = 1 := by simp [lane,gam]
theorem Sh.Fits.E_pos (hf : h.Fits L₀) : 0 < h.E := by rw [hf.E]; omega
theorem Sh.Fits.E_le (hf : h.Fits L₀) : h.E ≤ h.L := by rw [hf.L]; exact Nat.le_mul_of_pos_right _ (by omega)
theorem conT_ok (hf : h.Fits L₀) (neg : Bool) {c e : ℕ} {κ : ℝ} (hκ : |κ*2^h.s-c| ≤ e) {A : W}
    {x₀ : ι → ℝ} (hA : Raw h M σ x₀ A) : Raw h M σ (fun i => x₀ i+sg neg*κ) (conT h neg c e A) := by
  cases A with
  | bad => trivial
  | mk p n mm rm =>
  obtain ⟨t,s₀,s₁,s₂,s₃⟩ := hA.ex
  have hL : 0 ∈ range h.L := mem_range.mpr (lt_of_lt_of_le hf.E_pos hf.E_le)
  refine put_ok (t:=t) (t':=fun l => if l = 0 then ((c <<< h.s:ℕ):ℤ) else 0) (v:=fun _ => κ) (P:=c <<< h.s) (N:=0) s₀ s₁
    (fun l hl => ?_) ?_ ?_ fun i => ?_
  · have hl0 : l = 0 := by by_contra hn; exact hl (if_neg hn)
    subst hl0
    intro h₁
    exact absurd h₁ (not_le.mpr hf.E_pos)
  · unfold enc
    rw [sum_eq_single 0 (fun l _ hl => by simp [hl]) fun hn => absurd hL hn]
    simp
  · have : norm1 h.L (fun l => if l = 0 then ((c <<< h.s:ℕ):ℤ) else 0) = ((c <<< h.s:ℕ):ℤ) := by
      unfold norm1
      rw [sum_eq_single 0 (fun l _ hl => by simp [hl]) fun hn => absurd hL hn]
      show |if (0:ℕ) = 0 then ((c <<< h.s:ℕ):ℤ) else 0| = _
      rw [if_pos rfl]; exact abs_of_nonneg (Int.natCast_nonneg _)
    rw [this]
    show _ ≤ ((mm+c <<< h.s:ℕ):ℤ)
    push_cast
    linarith
  · show _ ≤ ((rm+e <<< h.s:ℕ):ℝ)
    have : pair h.L (lane h M (σ i)) (fun l => if l = 0 then ((c <<< h.s:ℕ):ℤ) else 0) = c*2^h.s := by
      unfold pair
      rw [sum_eq_single 0 (fun l _ hl => by simp [hl]) fun hn => absurd hL hn,lane_zero,Nat.shiftLeft_eq]
      simp
    rw [this,Nat.shiftLeft_eq]
    push_cast
    refine add_le_add (s₃ i) ?_
    have e₁ : κ*2^(2*h.s)-c*2^h.s = (κ*2^h.s-c)*2^h.s := by rw [two_mul,pow_add]; ring
    rw [e₁,abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^h.s)]
    exact mul_le_mul_of_nonneg_right hκ (by positivity)

theorem padT_ok {e : ℕ} {P : T} (hP : In h M σ x P) (hy : ∀ i, |y i-x i| *2^h.s ≤ e) : In h M σ y (padT e P) := by
  cases P with
  | bad => trivial
  | mk X u w z r =>
  obtain ⟨a,b,d,sa,sb,sd,hX,na,nb,nd,hx⟩ := hP.ex
  refine ⟨hP.lim,a,b,d,sa,sb,sd,hX,na,nb,nd,fun i => ?_⟩
  have h₁ := hx i
  have h₂ := hy i
  have h₂ : |(y i-x i)*2^h.s| ≤ e := by rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^h.s)]; exact h₂
  show _ ≤ ((r+e:ℕ):ℝ)
  push_cast
  have e₁ : y i*2^h.s-(pair h.L (lane h M (σ i)) a+pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) d) =
    (x i*2^h.s-(pair h.L (lane h M (σ i)) a+pair h.L (lane h M (σ i)) b+pair h.L (lane h M (σ i)) d))+(y i-x i)*2^h.s := by ring
  rw [e₁]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)
theorem In.congr {P : T} (hP : In h M σ x P) (hxy : ∀ i, x i = y i) : In h M σ y P := by
  have : x = y := funext hxy
  rwa [this] at hP
theorem Raw.congr {A : W} (hP : Raw h M σ x A) (hxy : ∀ i, x i = y i) : Raw h M σ y A := by
  have : x = y := funext hxy
  rwa [this] at hP

theorem mul_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {P R : T} (hP : In h M σ x P) (hR : In h M σ y R) :
    In h M σ (fun i => x i*y i) (mul h P R) :=
  close_ok hf hσ (mulT_ok hf hσ false 1 (raw0 σ) hP hR) fun i => by simp [sg]
/-- Exact dyadic coefficient. -/
theorem coef_ok {c : ℕ} {κ : ℝ} (hκ : κ*2^h.s = c) : |κ*2^h.s-c| ≤ ((0:ℕ):ℝ) := by rw [hκ]; simp
theorem smul_ok (hf : h.Fits L₀) (hσ : ∀ i, |σ i| ≤ 1) {P : T} (hP : In h M σ x P) {c : ℕ} {κ : ℝ} (hκ : κ*2^h.s = c) :
    In h M σ (fun i => κ*x i) (smul h c P) :=
  close_ok hf hσ (linT_ok hσ false (coef_ok hκ) (raw0 σ) hP) fun i => by simp [sg]
theorem mag_ok (hσ : ∀ i, |σ i| ≤ 1) {P : T} (hP : In h M σ x P) (hb : P ≠ T.bad) (i : ι) : |x i| *2^h.s ≤ (magT P:ℝ) := by
  cases P with
  | bad => exact absurd rfl hb
  | mk X u w z r => exact InX.mag hσ hP i

/-! ### The scalar shape -/
structure Scal (h S : Sh) : Prop where
  K : S.K = h.K
  k : S.k = h.k
  D : S.D = h.D
  nb : S.nb = 0
  nc : S.nc = 0
theorem pair_ext {a b : ℕ} {y : ℕ → ℝ} {f : ℕ → ℤ} (hf : ∀ l, a ≤ l → f l = 0) : pair (a+b) y f = pair a y f := by
  unfold pair
  rw [sum_range_add]
  have : ∑ s ∈ range b, (f (a+s):ℝ)*y (a+s) = 0 := sum_eq_zero fun s _ => by
    rw [hf _ (Nat.le_add_right _ _)]; simp
  rw [this,add_zero]
theorem norm1_ext {a b : ℕ} {f : ℕ → ℤ} (hf : ∀ l, a ≤ l → f l = 0) : norm1 (a+b) f = norm1 a f := by
  unfold norm1
  rw [sum_range_add]
  have : ∑ s ∈ range b, |f (a+s)| = 0 := sum_eq_zero fun s _ => by rw [hf _ (Nat.le_add_right _ _),abs_zero]
  rw [this,add_zero]
theorem upT_ok {S : Sh} (hf : h.Fits L₀) (hS : S.Fits L₀) (hs : Scal h S) {P : T} (hP : In S M σ x P) :
    In h M σ x (upT h S P) := by
  cases P with
  | bad => trivial
  | mk X u w z r =>
  obtain ⟨a,b,d,sa,sb,sd,hX,na,nb,nd,hx⟩ := hP.ex
  have hE : S.E = h.E := by rw [hf.E,hS.E,hs.D]
  have hL : S.L = h.E := by rw [hS.L,hs.nb,hs.nc,hE]; ring
  have hLh : h.L = h.E+h.E*(h.nb+h.nc) := by rw [hf.L]; ring
  have hsc : S.s = h.s := by rw [hf.s,hS.s]
  have b0 : ∀ l, b l = 0 := fun l => by
    by_contra hn
    have := (sb l hn).1.1
    rw [hs.nb] at this
    simp only [add_zero,mul_one] at this
    omega
  have d0 : ∀ l, d l = 0 := fun l => by
    by_contra hn
    have h₁ := (sd l hn)
    have h₂ := h₁.2.1
    rw [hs.nb,hE] at h₂
    have := h₁.1
    rw [hL] at this
    simp only [add_zero,mul_one] at h₂
    omega
  have a0 : ∀ l, h.E ≤ l → a l = 0 := fun l hl => by
    by_contra hn
    have := (sa l hn).1
    omega
  have hO : S.O ≤ h.O ∧ ((h.O-S.O:ℕ):ℤ) = (h.O:ℤ)-S.O := by
    have : S.O ≤ h.O := by
      rw [hf.O,hS.O,hL,hLh,encN_split,hs.K,hs.k]
      exact Nat.le_add_right _ _
    exact ⟨this,Nat.cast_sub this⟩
  have hla : ∀ i l, l < h.E → lane S M (σ i) l = lane h M (σ i) l := fun i l hl => by
    unfold lane
    rw [hE,Nat.div_eq_of_lt hl]
    simp [gam]
  refine ⟨by rw [hf.lim,←hs.k,←hS.lim]; exact hP.lim,a,b,d,fun l hl => ?_,fun l hl => absurd (b0 l) hl,fun l hl => absurd (d0 l) hl,?_,?_,?_,?_,fun i => ?_⟩
  · have := sa l hl
    rw [Sh.pa,hE,hs.D] at this
    exact this
  · show ((X+(h.O-S.O):ℕ):ℤ) = _
    push_cast [hO.2]
    have : enc h.K h.L (fun l => a l+b l+d l) = enc S.K S.L (fun l => a l+b l+d l) := by
      rw [hLh,hL,hs.K]
      exact enc_ext fun l hl => by beta_reduce; rw [a0 l hl,b0 l,d0 l]; rfl
    rw [this,hX]
    ring
  · rw [hLh,norm1_ext a0,←hL]; exact na
  · have : b = fun _ => 0 := funext b0
    rw [this,norm1_zero]
    exact Int.natCast_nonneg _
  · have : d = fun _ => 0 := funext d0
    rw [this,norm1_zero]
    exact Int.natCast_nonneg _
  · have h₁ := hx i
    have hb : b = fun _ => 0 := funext b0
    have hd : d = fun _ => 0 := funext d0
    simp only [hb,hd,pair_zero] at h₁ ⊢
    have h₂ : pair h.L (lane h M (σ i)) a = pair S.L (lane S M (σ i)) a := by
      rw [hLh,pair_ext a0,hL]
      unfold pair
      exact sum_congr rfl fun l hl => by rw [hla i l (mem_range.mp hl)]
    rw [h₂,←hsc]
    exact h₁

/-! ### Dropping the quadratic part -/
theorem lowX_ok (hf : h.Fits L₀) {X u w z r : ℕ} (hP : InX h M σ x X u w z r) :
    ∃ a b c : ℕ → ℤ, (∀ l, a l ≠ 0 → h.pa l) ∧ (∀ l, b l ≠ 0 → h.pb l ∧ Rb h M l) ∧
    ((lowX h X:ℕ):ℤ) = (h.O:ℤ) + enc h.K h.L (fun l => a l+b l+(fun _ => 0) l) ∧
    norm1 h.L a ≤ u ∧ norm1 h.L b ≤ w ∧ norm1 h.L c ≤ z ∧
    ∀ i, |x i*2^h.s - (pair h.L (lane h M (σ i)) a + pair h.L (lane h M (σ i)) b + pair h.L (lane h M (σ i)) c)| ≤ r := by
  obtain ⟨a,b,d,sa,sb,sd,hX,na,nb,nd,hx⟩ := hP.ex
  refine ⟨a,b,d,sa,sb,?_,na,nb,nd,hx⟩
  obtain ⟨hd,hD⟩ := InX.digits hf hP.lim na nb nd hX
  set N := h.E*(1+h.nb) with hN
  have hL : h.L = N+h.E*h.nc := by rw [hf.L,hN]; ring
  have h₁ : (2:ℤ)^(h.k-2) ≤ 2^h.k := pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _)
  have hu : ∀ l < h.L, (a l+b l+d l+2^h.k).toNat < 2^h.K := fun l hl => toNat_lt ((hd l hl).trans_le h₁) (by rw [hf.K]; omega)
  have h₂ : X &&& h.Ml = encN h.K h.L (fun l => if l < N then (a l+b l+d l+2^h.k).toNat else 0) := by
    rw [hD,hf.Ml,hL,encN_low (fun s hs => hu s (by omega)),encN_split]
    have h₃ : encN h.K (h.E*h.nc) (fun s => if N+s < N then (a (N+s)+b (N+s)+d (N+s)+2^h.k).toNat else 0) = 0 :=
      sum_eq_zero fun l _ => by simp
    rw [h₃,mul_zero,add_zero]
    exact encN_congr fun l hl => by rw [if_pos hl]
  show (((X &&& h.Ml)+h.OH:ℕ):ℤ) = _
  rw [h₂,hf.OH,encN_add',hf.O,enc_cast,enc_cast,enc_add]
  refine enc_congr fun l hl => ?_
  beta_reduce
  split_ifs with h₃
  · have h₄ : d l = 0 := z_of fun hq => by
      have := (sd l hq).2.1
      omega
    have h₅ := (abs_lt.mp ((hd l hl).trans_le h₁)).1
    push_cast
    rw [Int.toNat_of_nonneg (by linarith),h₄]
    ring
  · have h₄ : a l = 0 := z_of fun hq => by
      have h₅ := (sa l hq).1
      have : h.E ≤ N := Nat.le_mul_of_pos_right _ (by omega)
      omega
    have h₅ : b l = 0 := z_of fun hq => h₃ (sb l hq).1.1.2
    rw [h₄,h₅]
    push_cast
    ring
theorem cutT_ok (_ : h.Fits L₀) (_ : ∀ i, |σ i| ≤ 1) {P : T} (hP : In h M σ x P) : In h M σ x (cutT h P) := hP
theorem straight_ok (hf : h.Fits L₀) {P : T} (hP : In h M σ x P) : ∃ y, In h M σ y (straight h P) := by
  cases P with
  | bad => exact ⟨x,trivial⟩
  | mk X u w z r =>
  obtain ⟨a,b,c,sa,sb,hX,na,nb,nc,hx⟩ := lowX_ok hf hP
  have hl := hP.lim
  refine ⟨fun i => (pair h.L (lane h M (σ i)) a+pair h.L (lane h M (σ i)) b)/2^h.s,by omega,a,b,fun _ => 0,sa,sb,
    fun l hl => absurd rfl hl,hX,na,nb,by simp [norm1],fun i => ?_⟩
  beta_reduce
  rw [pair_zero,div_mul_cancel₀ _ (by positivity : (2:ℝ)^h.s ≠ 0)]
  simp
end W22

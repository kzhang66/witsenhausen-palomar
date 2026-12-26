/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B8
public import WitsBenchmark.B3

@[expose] public section

/-! Lane B, part 9: the mesh points of a segment satisfy the hypotheses of the budget. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset
open Wits.Gaussian.V13.FixedPath (ruleNode)
open Wits.Gaussian.V13.Flow (gauss)

namespace B
variable {m : ℕ} {D : Desc m}
theorem c_eq (i : Fin (m+1)) : D.c i.val = D.C i := by unfold Desc.c; rw [dif_pos i.isLt]
theorem ex_eq (i : Fin (m+1)) : D.ex i.val = D.sh i := by unfold Desc.ex; rw [dif_pos i.isLt]
theorem K_zero : D.K 0 = D.c 0-1361 := by simp [Desc.K]
theorem K_mid {j : ℕ} (h : 1 ≤ j) (h' : j ≤ m+1) : D.K j = D.c (j-1) := by unfold Desc.K; rw [if_neg (by omega), if_pos h']
theorem K_end : D.K (m+1+1) = D.c m+1362 := by unfold Desc.K; rw [if_neg (by omega), if_neg (by omega)]
theorem mono (h : Tame D) {a : ℕ} : ∀ t, a+t ≤ m → D.c a+880*t ≤ D.c (a+t) := by
  intro t; induction t with
  | zero => intro _; simp
  | succ t ih => intro h'; have h1 := ih (by omega); have h2 := (h.gap (a+t) (by omega)).1; show D.c a+880*(t+1) ≤ D.c (a+t+1); linarith only [h1,h2]
theorem mono' (h : Tame D) {a b : ℕ} (h' : a ≤ b) (hb : b ≤ m) : D.c a+880*(b-a) ≤ D.c b := by
  have := mono h (a := a) (b-a) (by omega); rwa [Nat.add_sub_cancel' h'] at this

/-- whole distance of the cell `i` from the mesh point -/
def xx (D : Desc m) (k : ℕ) (i : Fin (m+1)) : ℕ := Pan.dis (D.C i) k
theorem dist (k : ℕ) (i : Fin (m+1)) : |mesh k-ctr D i| = xx D k i/135 := by
  have h : (xx D k i:ℝ) = |(k:ℝ)-D.C i| := by
    unfold xx Pan.dis
    rcases le_total k (D.C i) with h | h
    · rw [Nat.sub_eq_zero_of_le h,zero_add,Nat.cast_sub h,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
    · rw [Nat.sub_eq_zero_of_le h,add_zero,Nat.cast_sub h,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
  rw [h,mesh,ctr,←sub_div,abs_div,abs_of_pos (show (0:ℝ) < 135 by norm_num)]; congr 2; ring
/-- cells whose sums are part of the test in segment `j` -/
def Kept (D : Desc m) (j k : ℕ) (i : Fin (m+1)) : Prop := (j ≤ i.val+2 ∧ i.val ≤ j+1) ∧ xx D k i ≤ 1600
theorem le_cast {a b c : ℕ} (h : a+c ≤ b) : (a:ℝ)/135+c/135 ≤ b/135 := by
  rw [←add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by norm_num)

abbrev PtD (D : Desc m) (j k : ℕ) (β : Fin (m+1) → ℝ) (w d M : ℝ) : Prop :=
  Pt (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) β D.sh w d M
theorem far_cast {D : Desc m} {k : ℕ} {i : Fin (m+1)} (h : 1600 < xx D k i) : (11.85:ℝ) ≤ (xx D k i:ℝ)/135 := by
  rw [le_div_iff₀ (by norm_num)]
  have : (1601:ℝ) ≤ xx D k i := by exact_mod_cast h
  linarith

open scoped Classical in
theorem budget (h : Tame D) {j k : ℕ} (hj : j ≤ m+1) (h₀ : D.K j ≤ k) (h₁ : k < D.K (j+1)) {β : Fin (m+1) → ℝ} {w d M : ℝ} (hP : PtD D j k β w d M)
    (hd : ∃ i, (xx D k i:ℝ)/135 ≤ d+0.2701) :
    w*∑ i, β i*er (fun i => End i) (Kept D j k) (fun i => (xx D k i:ℝ)/135) i ≤ 1.5e-15*M := by
  have g₁ := h.low
  have g₂ := h.two
  have ga := h.gap
  have xe : ∀ i : Fin (m+1), xx D k i = k-D.c i.val+(D.c i.val-k) := fun i => by rw [c_eq]; rfl
  have ee : ∀ i : Fin (m+1), D.sh i = D.ex i.val := fun i => (ex_eq i).symm
  have kn : ∀ i : Fin (m+1), (j ≤ i.val+2 ∧ i.val ≤ j+1) → ¬Kept D j k i → 1600 < xx D k i := fun i a b => by
    by_contra c; exact b ⟨a,not_lt.mp c⟩
  have mn : ∀ a b, a ≤ b → b ≤ m → D.c a+880*(b-a) ≤ D.c b := fun a b => mono' h
  have hd' : ∀ p : Fin (m+1), (∀ i, xx D k p ≤ xx D k i) → (xx D k p:ℝ)/135 ≤ d+0.2701 := fun p hp => by
    obtain ⟨i,hi⟩ := hd
    exact (div_le_div_of_nonneg_right (by exact_mod_cast hp i) (by norm_num)).trans hi
  rcases Nat.eq_zero_or_pos j with j₀ | j₀
  · -- in front of the first centre
    subst j₀
    rw [K_zero] at h₀
    rw [zero_add,K_mid le_rfl (by omega)] at h₁
    simp only [Nat.sub_self] at h₁
    set p : Fin (m+1) := ⟨0,by omega⟩ with hp
    have hx : xx D k p = D.c 0-k := by rw [xe]; show k-D.c 0+(D.c 0-k) = _; omega
    refine hP.out (p:=p) (a:=1) ⟨⟨by omega,by show 0 ≤ 1; omega⟩,by omega⟩ (hd' p fun i => by have := xe i; have := mn 0 i.val (by omega) (by omega); omega) ?_ (by omega) (by show 1 ≠ 0; omega) (fun i hi => ?_) (fun i hi hi' => ?_)
    · rw [div_le_iff₀ (by norm_num)]
      have : (xx D k p:ℝ) ≤ 1361 := by exact_mod_cast (by omega : xx D k p ≤ 1361)
      linarith
    · have hi₂ := xe i; rw [hi] at hi₂
      have := h.first; have := (h.step 0 (by omega)).1
      refine ⟨?_,?_,fun hk => far_cast (kn i (by omega) hk)⟩
      · exact_mod_cast le_cast (a:=xx D k p) (b:=xx D k i) (c:=1100) (by omega)
      · rw [ee i,ee p,hi]; exact this
    · have hi₁ : 2 ≤ i.val := by
        have : i.val ≠ 0 := fun e => hi (Fin.ext e)
        omega
      have hi₂ := xe i
      have := mn 0 i.val (by omega) (by omega)
      refine ⟨?_,fun hk => by have := hk.1.2; omega⟩
      exact_mod_cast le_cast (a:=xx D k p) (b:=xx D k i) (c:=1760) (by omega)
  rcases Nat.lt_or_ge m j with j₁ | j₁
  · -- behind the last centre
    have j₂ : j = m+1 := by omega
    subst j₂
    rw [K_end] at h₁
    rw [K_mid (by omega) (by omega),Nat.add_sub_cancel] at h₀
    set p : Fin (m+1) := ⟨m,by omega⟩ with hp
    have hx : xx D k p = k-D.c m := by rw [xe]; show k-D.c m+(D.c m-k) = _; omega
    refine hP.out (p:=p) (a:=m-1) ⟨⟨by show m+1 ≤ m+2; omega,by show m ≤ m+1+1; omega⟩,by omega⟩ (hd' p fun i => by have := xe i; have := mn i.val m (by omega) (by omega); omega) ?_ (by omega) (by show m-1 ≠ m; omega) (fun i hi => ?_)
      (fun i hi hi' => ?_)
    · rw [div_le_iff₀ (by norm_num)]
      have : (xx D k p:ℝ) ≤ 1361 := by exact_mod_cast (by omega : xx D k p ≤ 1361)
      linarith
    · have hi₂ := xe i; rw [hi] at hi₂
      have := h.last; have q := (h.step (m-1) (by omega)).2
      rw [Nat.sub_add_cancel (by omega)] at q
      refine ⟨?_,?_,fun hk => far_cast (kn i (by omega) hk)⟩
      · exact_mod_cast le_cast (a:=xx D k p) (b:=xx D k i) (c:=1100) (by omega)
      · rw [ee i,ee p,hi]; exact q
    · have hi₁ : i.val+2 ≤ m := by
        have : i.val ≠ m := fun e => hi (Fin.ext e)
        have := i.isLt
        omega
      have hi₂ := xe i
      have := mn i.val m (by omega) (by omega)
      refine ⟨?_,fun hk => by have := hk.1.1; omega⟩
      exact_mod_cast le_cast (a:=xx D k p) (b:=xx D k i) (c:=1760) (by omega)
  · -- between two centres
    rw [K_mid j₀ (by omega)] at h₀
    rw [K_mid (by omega) (by omega),Nat.add_sub_cancel] at h₁
    set l : Fin (m+1) := ⟨j-1,by omega⟩ with hl
    set r : Fin (m+1) := ⟨j,by omega⟩ with hr
    have lv : l.val = j-1 := rfl
    have rv : r.val = j := rfl
    have xl : xx D k l = k-D.c (j-1) := by rw [xe,lv]; omega
    have xr : xx D k r = D.c j-k := by rw [xe,rv]; omega
    have g := ga (j-1) (by omega)
    rw [Nat.sub_add_cancel j₀] at g
    have G : xx D k l+xx D k r = D.c j-D.c (j-1) := by omega
    have kl : Kept D j k l := ⟨⟨by omega,by omega⟩,by omega⟩
    have kr : Kept D j k r := ⟨⟨by omega,by omega⟩,by omega⟩
    have cs : ((xx D k l+xx D k r:ℕ):ℝ)/135 = (xx D k l:ℝ)/135+(xx D k r:ℝ)/135 := by push_cast; ring
    have s₁ : (xx D k l:ℝ)/135+(xx D k r:ℝ)/135 ≤ 1200/135 := by
      rw [←cs]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : xx D k l+xx D k r ≤ 1200)) (by norm_num)
    have s₂ : 880/135 ≤ (xx D k l:ℝ)/135+(xx D k r:ℝ)/135 := by
      rw [←cs]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 880 ≤ xx D k l+xx D k r)) (by norm_num)
    have nr : ∀ i, xx D k l ≤ xx D k i ∨ xx D k r ≤ xx D k i := fun i => by
      have := xe i
      have := i.isLt
      rcases Nat.lt_or_ge i.val j with c | c
      · have := mn i.val (j-1) (by omega) (by omega); omega
      · have := mn j i.val (by omega) (by omega); omega
    have El : End l ↔ j = 1 := by unfold End; rw [lv]; omega
    have Er : End r ↔ j = m := by unfold End; rw [rv]; omega
    have G' : j = 1 ∨ j = m → D.c (j-1)+1100 ≤ D.c j := by
      rintro (e | e)
      · subst e; exact h.first
      · subst e; exact h.last
    have s₃ : End l ∨ End r → 1100/135 ≤ (xx D k l:ℝ)/135+(xx D k r:ℝ)/135 := fun e => by
      rw [El,Er] at e
      have := G' e
      rw [←cs]; exact div_le_div_of_nonneg_right (by exact_mod_cast (by omega : 1100 ≤ xx D k l+xx D k r)) (by norm_num)
    have s₄ : ¬(End l ∧ End r) := by rw [El,Er]; omega
    have t := h.step (j-1) (by omega)
    rw [Nat.sub_add_cancel j₀] at t
    have t' : 1 < j → j < m → D.ex (j-1) ≤ D.ex j+12 ∧ D.ex j ≤ D.ex (j-1)+12 := fun a b => by
      have := h.inner (j-1) (by omega) (by omega)
      rwa [Nat.sub_add_cancel j₀] at this
    have t₁ : j = 1 → D.ex j ≤ D.ex (j-1) := fun e => by subst e; exact h.firstE
    have t₂ : j = m → D.ex (j-1) ≤ D.ex j := fun e => by subst e; exact h.lastE
    have lr : l ≠ r := fun e => by have := congrArg Fin.val e; omega
    have la : ∀ a, a+1 = m → D.ex a ≤ D.ex (a+1) := fun a e => by
      have := h.lastE
      rw [show m-1 = a by omega] at this; rwa [e]
    have sa : ∀ a, a+2 = m → D.c a+2110 ≤ D.c (a+2) := fun a e => by
      have := h.span'
      rw [show m-2 = a by omega] at this; rwa [e]
    -- the cell behind `l`
    have bl : ∀ i : Fin (m+1), 2 ≤ j → i.val = j-2 → ¬End l ∧ xx D k l+880 ≤ xx D k i ∧ D.sh l ≤ D.sh i+12 ∧ (End i → D.sh l ≤ D.sh i) ∧ (End r → 2110 ≤ xx D k i+xx D k r) ∧
        (¬Kept D j k i → 1600 < xx D k i) := fun i h₂ hi => by
      have gi := ga (j-2) (by omega)
      rw [show j-2+1 = j-1 by omega] at gi
      have hx := xe i; rw [hi] at hx
      refine ⟨by rw [El]; omega,by omega,?_,fun e => ?_,fun e => ?_,kn i (by omega)⟩
      · rw [ee l,ee i,hi,lv]
        by_cases e : j = 2
        · subst e; exact h.firstE.trans (Nat.le_add_right _ _)
        · have := (h.inner (j-2) (by omega) (by omega)).2
          rwa [show j-2+1 = j-1 by omega] at this
      · have e' : j = 2 := by unfold End at e; omega
        rw [ee l,ee i,hi,lv,e']; exact h.firstE
      · rw [Er] at e
        have := sa (j-2) (by omega)
        rw [show j-2+2 = j by omega] at this
        omega
    -- the cell behind `r`
    have br : ∀ i : Fin (m+1), i.val = j+1 → ¬End r ∧ xx D k r+880 ≤ xx D k i ∧ D.sh r ≤ D.sh i+12 ∧ (End i → D.sh r ≤ D.sh i) ∧ (End l → 2110 ≤ xx D k i+xx D k l) ∧
        (¬Kept D j k i → 1600 < xx D k i) := fun i hi => by
      have hm : j+1 ≤ m := by have := i.isLt; omega
      have gi := ga j (by omega)
      have hx := xe i; rw [hi] at hx
      refine ⟨by rw [Er]; omega,by omega,?_,fun e => ?_,fun e => ?_,kn i (by omega)⟩
      · rw [ee r,ee i,hi,rv]
        by_cases e : j+1 = m
        · exact (la j e).trans (Nat.le_add_right _ _)
        · exact (h.inner j j₀ (by omega)).1
      · have e' : j+1 = m := by unfold End at e; omega
        rw [ee r,ee i,hi,rv]; exact la j e'
      · rw [El] at e; subst e
        have : D.c (1-1)+2110 ≤ D.c (1+1) := h.span
        omega
    -- all others
    have bf : ∀ i : Fin (m+1), i.val ≠ j-1 → i.val ≠ j → (2 ≤ j → i.val ≠ j-2) → i.val ≠ j+1 →
        (xx D k l+1760 ≤ xx D k i ∨ xx D k r+1760 ≤ xx D k i) ∧ ¬Kept D j k i := fun i a₁ a₂ a₃ a₄ => by
      have hx := xe i
      have := i.isLt
      rcases Nat.lt_or_ge i.val j with c | c
      · have := mn i.val (j-1) (by omega) (by omega)
        exact ⟨Or.inl (by omega),fun hk => by have := hk.1.1; omega⟩
      · have := mn j i.val (by omega) (by omega)
        exact ⟨Or.inr (by omega),fun hk => by have := hk.1.2; omega⟩
    have up : ∀ {a b c : ℕ}, a+c ≤ b → (a:ℝ)/135+(c:ℝ)/135 ≤ (b:ℝ)/135 := fun h => le_cast h
    set a : ℕ := if 2 ≤ j then j-2 else m+2 with ha
    have a₁ : ∀ i : Fin (m+1), i.val = a → 2 ≤ j ∧ i.val = j-2 := fun i hi => by
      have := i.isLt
      by_cases c : 2 ≤ j
      · rw [ha,if_pos c] at hi; exact ⟨c,hi⟩
      · rw [ha,if_neg c] at hi; omega
    have a₂ : a = j-2 ∧ 2 ≤ j ∨ a = m+2 := by by_cases c : 2 ≤ j; exacts [.inl ⟨if_pos c,c⟩,.inr (if_neg c)]
    have a₃ : ∀ i : Fin (m+1), i.val ≠ a → (2 ≤ j → i.val ≠ j-2) := fun i hi c => by rwa [ha,if_pos c] at hi
    rcases le_total (xx D k l) (xx D k r) with o | o
    · refine hP.between (p:=l) (q:=r) (a:=a) (b:=j+1) kl kr (hd' l fun i => by have := nr i; omega) (by omega) lr (by omega) (by omega) (by omega) (by omega) (by omega)
        (div_le_div_of_nonneg_right (by exact_mod_cast o) (by norm_num)) s₁ s₂ s₃ s₄ ?_ (fun e => ?_) (fun e => ?_) (fun i hi => ?_) (fun i hi => ?_) (fun i i₁ i₂ i₃ i₄ => ?_)
      · rw [ee l,ee r]; exact t.1
      · rw [ee l,ee r]; rw [El] at e
        by_cases e' : j = m
        · exact (t₂ e').trans (Nat.le_add_right _ _)
        · exact (t' (by omega) (by omega)).1
      · rw [ee l,ee r]; exact t₂ (Er.mp e)
      · obtain ⟨c,hi⟩ := a₁ i hi
        obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := bl i c hi
        exact ⟨b₁,by exact_mod_cast up b₂,b₃,fun e => far_cast (b₆ e)⟩
      · obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := br i hi
        refine ⟨b₁,by exact_mod_cast up b₂,b₃,b₄,fun e => ?_,fun e => far_cast (b₆ e)⟩
        rw [←add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast b₅ e) (by norm_num)
      · obtain ⟨f₁,f₂⟩ := bf i (fun e => i₁ (Fin.ext e)) (fun e => i₂ (Fin.ext e)) (a₃ i i₃) i₄
        exact ⟨f₁.imp (fun f => by exact_mod_cast up f) (fun f => by exact_mod_cast up f),f₂⟩
    · have sw : ∀ {x y z : ℝ}, x+y ≤ z → y+x ≤ z := fun h => by linarith
      have sw' : ∀ {x y z : ℝ}, z ≤ x+y → z ≤ y+x := fun h => by linarith
      refine hP.between (p:=r) (q:=l) (a:=j+1) (b:=a) kr kl (hd' r fun i => by have := nr i; omega) (by omega) lr.symm (by omega) (by omega) (by omega) (by omega) (by omega)
        (div_le_div_of_nonneg_right (by exact_mod_cast o) (by norm_num)) (sw s₁) (sw' s₂) (fun e => sw' (s₃ e.symm)) (fun e => s₄ e.symm) ?_ (fun e => ?_) (fun e => ?_) (fun i hi => ?_)
        (fun i hi => ?_) (fun i i₁ i₂ i₃ i₄ => ?_)
      · rw [ee l,ee r]; exact t.2
      · rw [ee l,ee r]; rw [Er] at e
        by_cases e' : j = 1
        · exact (t₁ e').trans (Nat.le_add_right _ _)
        · exact (t' (by omega) (by omega)).2
      · rw [ee l,ee r]; exact t₁ (El.mp e)
      · obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := br i hi
        exact ⟨b₁,by exact_mod_cast up b₂,b₃,fun e => far_cast (b₆ e)⟩
      · obtain ⟨c,hi⟩ := a₁ i hi
        obtain ⟨b₁,b₂,b₃,b₄,b₅,b₆⟩ := bl i c hi
        refine ⟨b₁,by exact_mod_cast up b₂,b₃,b₄,fun e => ?_,fun e => far_cast (b₆ e)⟩
        rw [←add_div]; exact div_le_div_of_nonneg_right (by exact_mod_cast b₅ e) (by norm_num)
      · obtain ⟨f₁,f₂⟩ := bf i (fun e => i₂ (Fin.ext e)) (fun e => i₁ (Fin.ext e)) (a₃ i i₄) i₃
        exact ⟨f₁.symm.imp (fun f => by exact_mod_cast up f) (fun f => by exact_mod_cast up f),f₂⟩

/-- the nearest cell -/
theorem nearest (h : Tame D) {j k : ℕ} (hj : j ≤ m+1) (h₀ : D.K j ≤ k) (h₁ : k < D.K (j+1)) : ∃ p : Fin (m+1), Kept D j k p ∧ xx D k p ≤ 1361 ∧
    (∀ i, xx D k p ≤ xx D k i ∧ (i ≠ p → xx D k p+880 ≤ xx D k i ∨ xx D k i ≤ 1200)) ∧
    (xx D k p ≤ 600 ∨ ∀ i, i ≠ p → (xx D k p+1100 ≤ xx D k i ∧ D.sh p ≤ D.sh i+20) ∨ xx D k p+1760 ≤ xx D k i) := by
  have g₁ := h.low
  have g₂ := h.two
  have ga := h.gap
  have xe : ∀ i : Fin (m+1), xx D k i = k-D.c i.val+(D.c i.val-k) := fun i => by rw [c_eq]; rfl
  have ee : ∀ i : Fin (m+1), D.sh i = D.ex i.val := fun i => (ex_eq i).symm
  have mn : ∀ a b, a ≤ b → b ≤ m → D.c a+880*(b-a) ≤ D.c b := fun a b => mono' h
  rcases Nat.eq_zero_or_pos j with j₀ | j₀
  · subst j₀
    rw [K_zero] at h₀
    rw [zero_add,K_mid le_rfl (by omega)] at h₁
    simp only [Nat.sub_self] at h₁
    set p : Fin (m+1) := ⟨0,by omega⟩ with hp
    have hx : xx D k p = D.c 0-k := by rw [xe]; show k-D.c 0+(D.c 0-k) = _; omega
    have far : ∀ i, i ≠ p → (xx D k p+1100 ≤ xx D k i ∧ D.sh p ≤ D.sh i+20) ∨ xx D k p+1760 ≤ xx D k i := fun i hi => by
      have hi₂ := xe i
      have i₀ : i.val ≠ 0 := fun e => hi (Fin.ext e)
      by_cases i₁ : i.val = 1
      · rw [i₁] at hi₂
        have := h.first; have := (h.step 0 (by omega)).1
        refine Or.inl ⟨by omega,?_⟩
        rw [ee i,ee p,i₁]; exact this
      · have := mn 0 i.val (by omega) (by omega)
        exact Or.inr (by omega)
    refine ⟨p,⟨⟨by omega,by show 0 ≤ 1; omega⟩,by omega⟩,by omega,fun i => ?_,Or.inr far⟩
    by_cases e : i = p
    · subst e; exact ⟨le_rfl,fun e => absurd rfl e⟩
    · have := far i e; omega
  rcases Nat.lt_or_ge m j with j₁ | j₁
  · have j₂ : j = m+1 := by omega
    subst j₂
    rw [K_end] at h₁
    rw [K_mid (by omega) (by omega),Nat.add_sub_cancel] at h₀
    set p : Fin (m+1) := ⟨m,by omega⟩ with hp
    have hx : xx D k p = k-D.c m := by rw [xe]; show k-D.c m+(D.c m-k) = _; omega
    have far : ∀ i, i ≠ p → (xx D k p+1100 ≤ xx D k i ∧ D.sh p ≤ D.sh i+20) ∨ xx D k p+1760 ≤ xx D k i := fun i hi => by
      have hi₂ := xe i
      have := i.isLt
      have i₀ : i.val ≠ m := fun e => hi (Fin.ext e)
      by_cases i₁ : i.val = m-1
      · rw [i₁] at hi₂
        have := h.last; have q := (h.step (m-1) (by omega)).2
        rw [Nat.sub_add_cancel (by omega)] at q
        refine Or.inl ⟨by omega,?_⟩
        rw [ee i,ee p,i₁]; exact q
      · have := mn i.val m (by omega) (by omega)
        exact Or.inr (by omega)
    refine ⟨p,⟨⟨by show m+1 ≤ m+2; omega,by show m ≤ m+1+1; omega⟩,by omega⟩,by omega,fun i => ?_,Or.inr far⟩
    by_cases e : i = p
    · subst e; exact ⟨le_rfl,fun e => absurd rfl e⟩
    · have := far i e; omega
  · rw [K_mid j₀ (by omega)] at h₀
    rw [K_mid (by omega) (by omega),Nat.add_sub_cancel] at h₁
    set l : Fin (m+1) := ⟨j-1,by omega⟩ with hl
    set r : Fin (m+1) := ⟨j,by omega⟩ with hr
    have lv : l.val = j-1 := rfl
    have rv : r.val = j := rfl
    have xl : xx D k l = k-D.c (j-1) := by rw [xe,lv]; omega
    have xr : xx D k r = D.c j-k := by rw [xe,rv]; omega
    have g := ga (j-1) (by omega)
    rw [Nat.sub_add_cancel j₀] at g
    have nr : ∀ i, i ≠ l → i ≠ r → xx D k l+880 ≤ xx D k i ∨ xx D k r+880 ≤ xx D k i := fun i a b => by
      have a : i.val ≠ j-1 := fun e => a (Fin.ext e)
      have b : i.val ≠ j := fun e => b (Fin.ext e)
      have := xe i
      have := i.isLt
      rcases Nat.lt_or_ge i.val j with c | c
      · have := mn i.val (j-1) (by omega) (by omega); omega
      · have := mn j i.val (by omega) (by omega); omega
    rcases le_total (xx D k l) (xx D k r) with o | o
    · refine ⟨l,⟨⟨by omega,by omega⟩,by omega⟩,by omega,fun i => ?_,Or.inl (by omega)⟩
      by_cases e : i = l
      · subst e; exact ⟨le_rfl,fun e => absurd rfl e⟩
      by_cases e' : i = r
      · subst e'; exact ⟨o,fun _ => Or.inr (by omega)⟩
      · have := nr i e e'; omega
    · refine ⟨r,⟨⟨by omega,by omega⟩,by omega⟩,by omega,fun i => ?_,Or.inl (by omega)⟩
      by_cases e : i = r
      · subst e; exact ⟨le_rfl,fun e => absurd rfl e⟩
      by_cases e' : i = l
      · subst e'; exact ⟨o,fun _ => Or.inr (by omega)⟩
      · have := nr i e' e; omega
end B
end PanPlan
end

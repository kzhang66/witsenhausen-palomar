/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.B7

@[expose] public section

/-! Lane B, part 8: the budget of all cells at a mesh point, in terms of distances and exponents only. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace PanPlan
open Real Finset
open scoped Classical

/-- what is known at a mesh point: `En` marks the two end cells, `Δ` the distances of the centres, `ex` the exponents, `β` the scales, `kept` the cells in the test -/
structure Pt {n : ℕ} (En kept : Fin n → Prop) (Δ β : Fin n → ℝ) (ex : Fin n → ℕ) (w d M : ℝ) : Prop where
  w₀ : 0 ≤ w
  w : w ≤ 0.39895*exp (0.5-(d-1)^2/2)
  β₀ : ∀ i, 0 ≤ β i
  ratio : ∀ i k l, ex k ≤ ex i+l → β i ≤ β k*2^l
  Δ₀ : ∀ i, 0 ≤ Δ i
  mass : ∀ i, 0.187*(β i*exp (-(Δ i^2/2+(if En i then 0.2701 else 0.2001)*Δ i))) ≤ M
  near : ∀ i, kept i → Δ i ≤ 11.8519
  exl : ∀ i, ex i ≤ 48
/-- the bound for the error of a cell -/
def er {n : ℕ} (En kept : Fin n → Prop) (Δ : Fin n → ℝ) (i : Fin n) : ℝ :=
  if kept i then (if En i then Kk (1.001/24) 0.2701 4.7 (Δ i) else Kk (1.001/4096) 0.2001 1.001 (Δ i)) else To (if En i then 0.2701 else 0.2001) (Δ i)

theorem To_mono {S S' D : ℝ} (hD : 0 ≤ D) (h : S ≤ S') : To S D ≤ To S' D := by
  have : S*D ≤ S'*D := mul_le_mul_of_nonneg_right h hD
  unfold To; gcongr

variable {n : ℕ} {En kept : Fin n → Prop} {Δ β : Fin n → ℝ} {ex : Fin n → ℕ} {w d M : ℝ}
theorem Pt.M₀ (h : Pt En kept Δ β ex w d M) (i : Fin n) : 0 ≤ M := le_trans (by have := h.β₀ i; positivity) (h.mass i)
/-- the mass from the point of view of another cell -/
theorem Pt.via (h : Pt En kept Δ β ex w d M) (i k : Fin n) {l : ℕ} {L S : ℝ} (hl : ex k ≤ ex i+l) (hL : l*0.6931471808 ≤ L) (hS : (if En k then (0.2701:ℝ) else 0.2001) ≤ S) :
    0.187*(β i*exp (-(Δ k^2/2+S*Δ k+L))) ≤ M := by
  refine le_trans ?_ (h.mass k)
  have h₁ : (2:ℝ)^l ≤ exp L := by
    rw [show (2:ℝ)^l = exp (l*Real.log 2) by rw [exp_nat_mul,exp_log (by norm_num)]]
    refine exp_le_exp.mpr (le_trans (mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le (Nat.cast_nonneg l)) hL)
  have h₂ := h.Δ₀ k
  have h₃ := h.β₀ k
  have h₄ : exp (-(Δ k^2/2+S*Δ k+L)) ≤ exp (-(Δ k^2/2+(if En k then (0.2701:ℝ) else 0.2001)*Δ k))*exp (-L) := by
    rw [←exp_add]; refine exp_le_exp.mpr ?_
    have := mul_le_mul_of_nonneg_right hS h₂
    linarith
  have h₅ : β i*exp (-L) ≤ β k := by
    calc β i*exp (-L) ≤ β k*2^l*exp (-L) := mul_le_mul_of_nonneg_right (h.ratio i k l hl) (exp_pos _).le
      _ ≤ β k*exp L*exp (-L) := by gcongr
      _ = β k := by rw [mul_assoc,←exp_add,add_neg_cancel,exp_zero,mul_one]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc β i*exp (-(Δ k^2/2+S*Δ k+L)) ≤ β i*(exp (-(Δ k^2/2+(if En k then (0.2701:ℝ) else 0.2001)*Δ k))*exp (-L)) := mul_le_mul_of_nonneg_left h₄ (h.β₀ i)
    _ = β i*exp (-L)*exp (-(Δ k^2/2+(if En k then (0.2701:ℝ) else 0.2001)*Δ k)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₅ (exp_pos _).le
theorem S_le (k : Fin n) : (if En k then (0.2701:ℝ) else 0.2001) ≤ 0.2701 := by split_ifs <;> norm_num
theorem S_in {k : Fin n} (h : ¬En k) : (if En k then (0.2701:ℝ) else 0.2001) ≤ 0.2001 := by rw [if_neg h]

/-- `er` of a cell against the bigger constants -/
theorem er_kept (hD : ∀ i, 0 ≤ Δ i) {i : Fin n} (hk : kept i) : er En kept Δ i ≤ Kk (1.001/24) 0.2701 4.7 (Δ i) := by
  rw [er,if_pos hk]; split_ifs
  · exact le_rfl
  · exact Kk_mono (hD i) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
theorem er_kept_in (hD : ∀ i, 0 ≤ Δ i) {i : Fin n} (hk : kept i) (h : ¬En i) : er En kept Δ i ≤ Kk (1.001/24) 0.2701 1.001 (Δ i) := by
  rw [er,if_pos hk,if_neg h]; exact Kk_mono (hD i) (by norm_num) (by norm_num) (by norm_num) le_rfl
theorem er_omit (hD : ∀ i, 0 ≤ Δ i) {i : Fin n} (hk : ¬kept i) : er En kept Δ i ≤ To 0.2701 (Δ i) := by
  rw [er,if_neg hk]; exact To_mono (hD i) (S_le i)
theorem scale {a b x : ℝ} {i : Fin n} (h : Pt En kept Δ β ex w d M) (hab : a ≤ b) (hb : w*(β i*b) ≤ x) : w*(β i*a) ≤ x :=
  le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab (h.β₀ i)) h.w₀) hb

theorem Pt.own_p (h : Pt En kept Δ β ex w d M) {p : Fin n} (hk : kept p) (h₁ : Δ p ≤ d+0.2701) (h₂ : Δ p ≤ 10.1) : w*(β p*er En kept Δ p) ≤ 6.6e-17*M := by
  refine scale h (er_kept h.Δ₀ hk) (cell_p h.w₀ (h.β₀ p) (h.Δ₀ p) h₁ h₂ h.w ?_)
  have := h.via p p (l:=0) (L:=0) (S:=0.2701) (by omega) (by norm_num) (S_le p)
  rwa [add_zero] at this
/-- directly behind the nearest cell -/
theorem Pt.back_p (h : Pt En kept Δ β ex w d M) {p i : Fin n} (h₁ : Δ p ≤ d+0.2701)
    (hs : (Δ p+880/135 ≤ Δ i ∧ ex p ≤ ex i+12 ∧ Δ p ≤ 4.46) ∨ (Δ p+1100/135 ≤ Δ i ∧ ex p ≤ ex i+20))
    (ho : ¬kept i → 11.85 ≤ Δ i) : w*(β i*er En kept Δ i) ≤ 2.5e-16*M := by
  obtain ⟨l,L,hl,hL,hS,hs'⟩ : ∃ (l : ℕ) (L : ℝ), ex p ≤ ex i+l ∧ l*0.6931471808 ≤ L ∧ Step (Δ p) (Δ i) L ∧
      (Δ i ≤ 11.8519 → (Δ p ≤ 4.46 ∧ L ≤ 8.3177663) ∨ (Δ p ≤ 3.72 ∧ L ≤ 13.8629438)) := by
    rcases hs with ⟨a,b,c⟩ | ⟨a,b⟩
    · exact ⟨12,8.3177663,b,by norm_num,Or.inl ⟨a,le_rfl⟩,fun _ => Or.inl ⟨c,le_rfl⟩⟩
    · exact ⟨20,13.8629438,b,by norm_num,Or.inr ⟨a,le_rfl⟩,fun e => Or.inr ⟨by linarith,le_rfl⟩⟩
  have hv := h.via i p hl hL (S_le p)
  by_cases hk : kept i
  · have hn := h.near i hk
    refine scale h (er_kept h.Δ₀ hk) ((cell_far h.w₀ (h.β₀ i) (h.Δ₀ p) hS h.w hv
      (PanPlan.back_p h.w₀ (h.β₀ i) (h.Δ₀ p) h₁ (by linarith) h.w (hs' hn) hv)).trans (mul_le_mul_of_nonneg_right (by norm_num) (h.M₀ i)))
  · exact scale h (er_omit h.Δ₀ hk) (omit_next h.w₀ (h.β₀ i) (h.Δ₀ p) hS (ho hk) h.w hv)
theorem Pt.behind (h : Pt En kept Δ β ex w d M) {k i : Fin n} (hs : Δ k+1760/135 ≤ Δ i) (ho : ¬kept i) : w*(β i*er En kept Δ i) ≤ 1.8e-18*M :=
  scale h (er_omit h.Δ₀ ho) (omit_far (L:=33.28) h.w₀ (h.β₀ i) (h.Δ₀ k) hs le_rfl h.w (h.via i k (l:=48) (by have := h.exl k; omega) (by norm_num) (S_le k)))

theorem Pt.add (h : Pt En kept Δ β ex w d M) (hn : n ≤ 13) {g : Fin n → ℝ} {b : ℝ} (hg : ∀ i, w*(β i*er En kept Δ i) ≤ (g i+1.8e-18)*M) (hb : ∑ i, g i ≤ b) (i₀ : Fin n) :
    w*∑ i, β i*er En kept Δ i ≤ (b+2.4e-17)*M := by
  rw [mul_sum]
  refine (sum_le_sum fun i _ => hg i).trans ?_
  rw [←sum_mul,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have : (n:ℝ) ≤ 13 := by exact_mod_cast hn
  exact mul_le_mul_of_nonneg_right (by linarith) (h.M₀ i₀)
theorem sum_one {c : ℝ} (hc : 0 ≤ c) (a : ℕ) : ∑ i : Fin n, (if i.val = a then c else 0) ≤ c := by
  by_cases h : a < n
  · rw [sum_eq_single (⟨a,h⟩ : Fin n) (fun i _ hi => if_neg fun e => hi (Fin.ext e)) (fun h' => absurd (mem_univ _) h')]
    simp
  · rw [sum_eq_zero fun i _ => if_neg (by have := i.isLt; omega)]; exact hc

/-- **outside of all centres** -/
theorem Pt.out (h : Pt En kept Δ β ex w d M) {p : Fin n} {a : ℕ} (hk : kept p) (h₁ : Δ p ≤ d+0.2701) (h₂ : Δ p ≤ 10.1) (hn : n ≤ 13) (ha : a ≠ p.val)
    (hq : ∀ i, i.val = a → Δ p+1100/135 ≤ Δ i ∧ ex p ≤ ex i+20 ∧ (¬kept i → 11.85 ≤ Δ i))
    (hf : ∀ i, i ≠ p → i.val ≠ a → Δ p+1760/135 ≤ Δ i ∧ ¬kept i) : w*∑ i, β i*er En kept Δ i ≤ 1.5e-15*M := by
  have hM := h.M₀ p
  refine (h.add hn (g:=fun i => (if i.val = p.val then 6.6e-17 else 0)+(if i.val = a then 2.5e-16 else 0)) (b:=6.6e-17+2.5e-16) (fun i => ?_) ?_ p).trans
    (mul_le_mul_of_nonneg_right (by norm_num) hM)
  · (try dsimp only)
    by_cases hp : i = p
    · subst hp; rw [if_pos rfl,if_neg (Ne.symm ha)]
      exact (h.own_p hk h₁ h₂).trans (mul_le_mul_of_nonneg_right (by norm_num) hM)
    · rw [if_neg fun e => hp (Fin.ext e)]
      by_cases hi : i.val = a
      · rw [if_pos hi]
        obtain ⟨q₁,q₂,q₃⟩ := hq i hi
        exact (h.back_p h₁ (Or.inr ⟨q₁,q₂⟩) q₃).trans (mul_le_mul_of_nonneg_right (by norm_num) hM)
      · rw [if_neg hi]
        obtain ⟨q₁,q₂⟩ := hf i hp hi
        exact (h.behind q₁ q₂).trans (mul_le_mul_of_nonneg_right (by norm_num) hM)
  · rw [sum_add_distrib]; exact add_le_add (sum_one (by norm_num) _) (sum_one (by norm_num) _)

/-- **between two centres**: `p` is the nearer one, `q` the other one, `a` is behind `p`, `b` behind `q` -/
theorem Pt.between (h : Pt En kept Δ β ex w d M) {p q : Fin n} {a b : ℕ} (hk : kept p) (hk' : kept q) (h₁ : Δ p ≤ d+0.2701) (hn : n ≤ 13) (hpq : p ≠ q)
    (hpa : p.val ≠ a) (hpb : p.val ≠ b) (hqa : q.val ≠ a) (hqb : q.val ≠ b) (hab : a ≠ b)
    (hle : Δ p ≤ Δ q) (hs : Δ p+Δ q ≤ 1200/135) (hg : 880/135 ≤ Δ p+Δ q) (hge : En p ∨ En q → 1100/135 ≤ Δ p+Δ q) (hne : ¬(En p ∧ En q))
    (x₁ : ex p ≤ ex q+20) (x₂ : ¬En p → ex p ≤ ex q+12) (x₃ : En q → ex p ≤ ex q)
    (ha : ∀ i, i.val = a → ¬En p ∧ Δ p+880/135 ≤ Δ i ∧ ex p ≤ ex i+12 ∧ (¬kept i → 11.85 ≤ Δ i))
    (hb : ∀ i, i.val = b → ¬En q ∧ Δ q+880/135 ≤ Δ i ∧ ex q ≤ ex i+12 ∧ (En i → ex q ≤ ex i) ∧ (En p → 2110/135 ≤ Δ i+Δ p) ∧ (¬kept i → 11.85 ≤ Δ i))
    (hf : ∀ i, i ≠ p → i ≠ q → i.val ≠ a → i.val ≠ b → (Δ p+1760/135 ≤ Δ i ∨ Δ q+1760/135 ≤ Δ i) ∧ ¬kept i) :
    w*∑ i, β i*er En kept Δ i ≤ 1.5e-15*M := by
  have hM := h.M₀ p
  have hp₀ := h.Δ₀ p
  have hq₀ := h.Δ₀ q
  have up : ∀ {x y z : ℝ}, x ≤ y*M → y ≤ z → x ≤ z*M := fun a b => a.trans (mul_le_mul_of_nonneg_right b hM)
  have c₁ : w*(β p*er En kept Δ p) ≤ 6.6e-17*M := h.own_p hk h₁ (by linarith)
  have l₀ : ((0:ℕ):ℝ)*0.6931471808 ≤ 0 := by norm_num
  have l₁ : ((12:ℕ):ℝ)*0.6931471808 ≤ 8.3177663 := by norm_num
  have l₂ : ((20:ℕ):ℝ)*0.6931471808 ≤ 13.8629438 := by norm_num
  have l₃ : ((24:ℕ):ℝ)*0.6931471808 ≤ 16.6355326 := by norm_num
  have oq : ∀ {S}, (if En q then (0.2701:ℝ) else 0.2001) ≤ S → 0.187*(β q*exp (-(Δ q^2/2+S*Δ q))) ≤ M := fun {S} e => by
    have := h.via q q (l:=0) (L:=0) (by omega) l₀ e
    rwa [add_zero] at this
  by_cases e : En p
  · have e' : ¬En q := fun e' => hne ⟨e,e'⟩
    have c₂ : w*(β q*er En kept Δ q) ≤ 1.2775e-15*M := by
      rw [er,if_pos hk',if_neg e']
      exact cell_qE h.w₀ (h.β₀ q) hq₀ hp₀ h₁ (by linarith) (by linarith) h.w (by linarith [hge (Or.inl e)]) (oq (S_in e')) (h.via q p x₁ l₂ (S_le p))
    have c₃ : ∀ i, i.val = b → w*(β i*er En kept Δ i) ≤ 9.2e-17*M := fun i hi => by
      obtain ⟨-,q₂,q₃,q₄,q₅,q₆⟩ := hb i hi
      have q₅ := q₅ e
      by_cases k : kept i
      · have hD := h.near i k
        have hst : Step (Δ q) (Δ i) 8.3177663 := Or.inl ⟨q₂,le_rfl⟩
        by_cases ei : En i
        · rw [er,if_pos k,if_pos ei]
          exact up (cell_far h.w₀ (h.β₀ i) hq₀ hst h.w (h.via i q q₃ l₁ (S_le q)) (back_qE h.w₀ (h.β₀ i) (by linarith) h₁ (by linarith) h.w hq₀ (by linarith)
            (Or.inr ⟨rfl,le_rfl⟩) (h.via i q (l:=0) (q₄ ei) l₀ (S_in e')))) (by norm_num)
        · exact up (scale h (er_kept_in h.Δ₀ k ei) (cell_far h.w₀ (h.β₀ i) hq₀ hst h.w (h.via i q q₃ l₁ (S_le q))
            (back_qE h.w₀ (h.β₀ i) (by linarith) h₁ (by linarith) h.w hq₀ (by linarith) (Or.inl ⟨rfl,le_rfl⟩) (h.via i q q₃ l₁ (S_in e'))))) (by norm_num)
      · rw [er,if_neg k]; split_ifs with ei
        · exact omit_end h.w₀ (h.β₀ i) hq₀ q₂ (q₆ k) h.w (h.via i q (l:=0) (q₄ ei) l₀ (S_le q))
        · exact omit_in h.w₀ (h.β₀ i) hq₀ q₂ (q₆ k) h.w (h.via i q q₃ l₁ (S_in e'))
    refine (h.add hn (g:=fun i => (if i.val = p.val then 6.6e-17 else 0)+(if i.val = q.val then 1.2775e-15 else 0)+(if i.val = b then 9.2e-17 else 0))
      (b:=6.6e-17+1.2775e-15+9.2e-17) (fun i => ?_) ?_ p).trans (mul_le_mul_of_nonneg_right (by norm_num) hM)
    · (try dsimp only)
      by_cases i₁ : i = p
      · subst i₁; rw [if_pos rfl,if_neg fun e => hpq (Fin.ext e),if_neg hpb]; exact up c₁ (by norm_num)
      by_cases i₂ : i = q
      · subst i₂; rw [if_neg fun e => i₁ (Fin.ext e),if_pos rfl,if_neg hqb]; exact up c₂ (by norm_num)
      rw [if_neg fun e => i₁ (Fin.ext e),if_neg fun e => i₂ (Fin.ext e)]
      by_cases i₃ : i.val = b
      · rw [if_pos i₃]; exact up (c₃ i i₃) (by norm_num)
      rw [if_neg i₃]
      have i₄ : i.val ≠ a := fun hi => (ha i hi).1 e
      obtain ⟨f₁ | f₁,f₂⟩ := hf i i₁ i₂ i₄ i₃
      · exact up (h.behind f₁ f₂) (by norm_num)
      · exact up (h.behind f₁ f₂) (by norm_num)
    · rw [sum_add_distrib,sum_add_distrib]; exact add_le_add (add_le_add (sum_one (by norm_num) _) (sum_one (by norm_num) _)) (sum_one (by norm_num) _)
  · have x₂ := x₂ e
    have c₂ : w*(β q*er En kept Δ q) ≤ 3.5e-16*M := by
      rw [er,if_pos hk']; split_ifs with e'
      · exact cell_qe h.w₀ (h.β₀ q) hq₀ hp₀ h₁ (by linarith) (by linarith) h.w (by linarith [hge (Or.inr e')]) (oq (S_le q)) (h.via q p (l:=0) (x₃ e') l₀ (S_le p))
      · exact cell_qI h.w₀ (h.β₀ q) hq₀ hp₀ h₁ (by linarith) (by linarith) h.w (by linarith) (oq (S_in e')) (h.via q p x₂ l₁ (S_le p))
    have c₄ : ∀ i, i.val = a → w*(β i*er En kept Δ i) ≤ 2.5e-16*M := fun i hi => by
      obtain ⟨-,q₂,q₃,q₄⟩ := ha i hi
      exact h.back_p h₁ (Or.inl ⟨q₂,q₃,by linarith⟩) q₄
    have c₃ : ∀ i, i.val = b → w*(β i*er En kept Δ i) ≤ 3.9e-16*M := fun i hi => by
      obtain ⟨e',q₂,q₃,q₄,-,q₆⟩ := hb i hi
      have hst : Step (Δ q) (Δ i) 8.3177663 := Or.inl ⟨q₂,le_rfl⟩
      by_cases k : kept i
      · have hD := h.near i k
        by_cases ei : En i
        · rw [er,if_pos k,if_pos ei]
          exact up (cell_far h.w₀ (h.β₀ i) hq₀ hst h.w (h.via i q q₃ l₁ (S_le q)) (PanPlan.back_p h.w₀ (h.β₀ i) hp₀ h₁ (by linarith) h.w (Or.inl ⟨by linarith,le_rfl⟩)
            (h.via i p (l:=12) (x₂.trans (by have := q₄ ei; omega)) l₁ (S_le p)))) (by norm_num)
        · exact up (scale h (er_kept_in h.Δ₀ k ei) (cell_far h.w₀ (h.β₀ i) hq₀ hst h.w (h.via i q q₃ l₁ (S_le q))
            (back_qI h.w₀ (h.β₀ i) hp₀ h₁ (by linarith) h.w hq₀ (by linarith) (h.via i p (l:=24) (by omega) l₃ (S_le p)) (h.via i q q₃ l₁ (S_in e'))))) (by norm_num)
      · exact up (scale h (er_omit h.Δ₀ k) (omit_next h.w₀ (h.β₀ i) hq₀ hst (q₆ k) h.w (h.via i q q₃ l₁ (S_le q)))) (by norm_num)
    refine (h.add hn (g:=fun i => (if i.val = p.val then 6.6e-17 else 0)+(if i.val = q.val then 3.5e-16 else 0)+(if i.val = a then 2.5e-16 else 0)+(if i.val = b then 3.9e-16 else 0))
      (b:=6.6e-17+3.5e-16+2.5e-16+3.9e-16) (fun i => ?_) ?_ p).trans (mul_le_mul_of_nonneg_right (by norm_num) hM)
    · (try dsimp only)
      by_cases i₁ : i = p
      · subst i₁; rw [if_pos rfl,if_neg fun e => hpq (Fin.ext e),if_neg hpa,if_neg hpb]; exact up c₁ (by norm_num)
      by_cases i₂ : i = q
      · subst i₂; rw [if_neg fun e => i₁ (Fin.ext e),if_pos rfl,if_neg hqa,if_neg hqb]; exact up c₂ (by norm_num)
      rw [if_neg fun e => i₁ (Fin.ext e),if_neg fun e => i₂ (Fin.ext e)]
      by_cases i₃ : i.val = a
      · rw [if_pos i₃,if_neg (by rw [i₃]; exact hab)]; exact up (c₄ i i₃) (by norm_num)
      rw [if_neg i₃]
      by_cases i₄ : i.val = b
      · rw [if_pos i₄]; exact up (c₃ i i₄) (by norm_num)
      rw [if_neg i₄]
      obtain ⟨f₁ | f₁,f₂⟩ := hf i i₁ i₂ i₃ i₄
      · exact up (h.behind f₁ f₂) (by norm_num)
      · exact up (h.behind f₁ f₂) (by norm_num)
    · rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
      exact add_le_add (add_le_add (add_le_add (sum_one (by norm_num) _) (sum_one (by norm_num) _)) (sum_one (by norm_num) _)) (sum_one (by norm_num) _)
end PanPlan
end

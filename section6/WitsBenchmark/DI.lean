/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.DH

@[expose] public section

/-! Lane D, part I: all cells of a panel. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq gd gd_eq Has T4 M4 B4 Nd norm1 p1 p2 Rs Y1 Cr)

theorem nthD_getD {α : Type} (z : α) : ∀ (n : ℕ) (l : List α), Pan.nthD z l n = l.getD n z
  | 0, [] => rfl
  | 0, _::_ => rfl
  | _+1, [] => rfl
  | n+1, a::l => by rw [List.getD_cons_succ]; exact nthD_getD z n l
theorem nthL_getD : ∀ (n : ℕ) (l : List ℕ), Pan.nthL l n = l.getD n 0
  | 0, [] => rfl
  | 0, _::_ => rfl
  | _+1, [] => rfl
  | n+1, a::l => by rw [List.getD_cons_succ]; exact nthL_getD n l
/-- the test of a jump -/
noncomputable def jt (free : ℕ → Bool) (eJ J : ℕ) : Bool := gd (Nat.beq eJ 0) (norm1 eJ J) (free J)

variable {r : Rs} {nds : List Nd} {Ts : List ℕ} {shift : ℕ} {free : ℕ → Bool} {C : ℕ → Prop} {P Q : ℕ → ℕ → Prop}
/-- one cell, for every continuation -/
def StepOk (r : Rs) (nds : List Nd) (Ts : List ℕ) (shift : ℕ) (C : ℕ → Prop) (P Q : ℕ → ℕ → Prop) (i : ℕ) (h : Cr) (ce : List (List ℤ)) (p0 p1 : ℕ)
    (T' T S S' : List (List ℕ)) : Prop := ∀ k : ℕ → ℕ → Bool,
  (Pan.vals Ts shift h.c ce fun V => Pan.rowD r nds shift h.c h.eN h.eS h.st V p0 p1 S S' T T' k) = true → C i ∧ ∃ u v, k u v = true ∧ P i u ∧ Q i v
theorem rowsAllD_ok (hQ : ∀ i u, Q i u → u ≠ 0) (d : Cr) : ∀ (cr : List Cr) (cs : List (List (List ℤ))) (ps : List ℕ) (Ss : List (List (List ℕ))) (u i : ℕ),
    (∀ j < cr.length, StepOk r nds Ts shift C P Q (i+j) (cr.getD j d) (cs.getD j []) (ps.getD j 0) (ps.getD (j+1) 0) (Ss.getD j []) (Ss.getD (j+1) [])
      (Ss.getD (j+2) []) (Ss.getD (j+3) [])) →
    Pan.rowsAllD r nds Ts shift free cr cs ps Ss u = true →
    (∀ j < cr.length, C (i+j)) ∧ (u ≠ 0 → 0 < cr.length → ∃ u', P i u' ∧ jt free (cr.getD 0 d).eJ (Nat.sub (Nat.add u N0) u') = true) ∧
      ∀ j, j+1 < cr.length → ∃ a b, Q (i+j) a ∧ P (i+j+1) b ∧ jt free (cr.getD (j+1) d).eJ (Nat.sub (Nat.add a N0) b) = true
  | [], _, _, _, _, _, _, _ => ⟨fun j hj => absurd hj (Nat.not_lt_zero j),fun _ h => absurd h (Nat.lt_irrefl 0),fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | h::cr, [], _, _, _, _, _, hh => absurd hh Bool.false_ne_true
  | h::cr, _::_, [], _, _, _, _, hh => absurd hh Bool.false_ne_true
  | h::cr, _::_, _::_, [], _, _, _, hh => absurd hh Bool.false_ne_true
  | h::cr, ce::cs, p0::ps, T'::Ss, u, i, H, hh => by
    have E : Pan.rowsAllD r nds Ts shift free (h::cr) (ce::cs) (p0::ps) (T'::Ss) u = Pan.vals Ts shift h.c ce fun V =>
      Pan.rowD r nds shift h.c h.eN h.eS h.st V p0 (Pan.nthL ps 0) (Pan.nthD [] Ss 1) (Pan.nthD [] Ss 2) (Pan.nthD [] Ss 0) T' fun u' v =>
          fc (Nat.sub (Nat.add u N0) u') fun J =>
          gd (gd (Nat.beq u 0) (jt free h.eJ J) true) false (Pan.rowsAllD r nds Ts shift free cr cs ps Ss v) := by cases h; rfl
    rw [E,nthL_getD,nthD_getD,nthD_getD,nthD_getD] at hh
    have H₀ := H 0 (Nat.succ_pos _)
    simp only [List.getD_cons_zero,add_zero,zero_add,List.getD_cons_succ] at H₀
    obtain ⟨hC,u',v,h₁,hP,hQ'⟩ := H₀ _ hh
    rw [fc_eq,gd_eq] at h₁
    have h₂ : (gd (Nat.beq u 0) (jt free h.eJ (Nat.sub (Nat.add u N0) u')) true) = true := by
      by_contra hc; rw [if_neg hc] at h₁; exact Bool.false_ne_true h₁
    rw [if_pos h₂] at h₁
    obtain ⟨a₁,a₂,a₃⟩ := rowsAllD_ok hQ d cr cs ps Ss v (i+1) (fun j hj => by
      have := H (j+1) (Nat.succ_lt_succ hj)
      simp only [List.getD_cons_succ] at this
      rw [show i+(j+1) = i+1+j by ring] at this; exact this) h₁
    refine ⟨fun j hj => ?_,fun hu _ => ⟨u',hP,?_⟩,fun j hj => ?_⟩
    · cases j with
      | zero => exact hC
      | succ j => rw [show i+(j+1) = i+1+j by ring]; exact a₁ j (Nat.lt_of_succ_lt_succ hj)
    · rw [gd_eq,if_neg (by intro hc; exact hu (Nat.eq_of_beq_eq_true hc))] at h₂; exact h₂
    · cases j with
      | zero =>
        obtain ⟨b,hb,hb'⟩ := a₂ (hQ _ _ hQ') (Nat.lt_of_succ_lt_succ hj)
        exact ⟨v,b,hQ',hb,hb'⟩
      | succ j =>
        obtain ⟨a,b,g₁,g₂,g₃⟩ := a₃ j (Nat.lt_of_succ_lt_succ hj)
        exact ⟨a,b,by rw [show i+(j+1) = i+1+j by ring]; exact g₁,by rw [show i+(j+1)+1 = i+1+j+1 by ring]; exact g₂,g₃⟩
/-- a price is never the number 0 -/
theorem price_ne {u : ℕ} (hu : PN u) (h : |val u 0| < 2^19) : u ≠ 0 := by
  rintro rfl
  have : val 0 0 = -2^20 := by
    unfold val
    rw [sum_eq_single 0 (fun b _ hb => by rw [zero_pow hb,mul_zero]) (fun h => absurd (mem_range.mpr (by norm_num)) h)]
    unfold dig; norm_num
  rw [this] at h; norm_num at h
/-- the test of a difference of two prices -/
theorem jump_norm {a b e : ℕ} (ha : PN a) (hb : PN b) {v : ℝ} (hv : |v| ≤ 1) (hd : |val a v-val b v| ≤ 2^20) (h : norm1 e (Nat.sub (Nat.add a N0) b) = true) :
    |val a v-val b v| ≤ e/2^104 := by
  have l := (Lin.of ha).add ((Lin.of hb).smul (-1))
  have key := norm1_lin (a:=a+N0) (b:=b) (f:=fun v => 2^104*(val a v-val b v)) h ((l.mono (by norm_num)).cast (by push_cast; ring : (a:ℤ)-b = _) |>.of_eq fun v => by push_cast; ring) (by push_cast; ring) hv
    (by rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^104)]; exact (mul_le_mul_of_nonneg_left hd (by positivity)).trans (by norm_num))
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2^104)] at key
  rw [le_div_iff₀ (by positivity)]; linarith
end PanD

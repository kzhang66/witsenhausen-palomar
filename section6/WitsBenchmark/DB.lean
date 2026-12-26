/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.DA

@[expose] public section

/-! Lane D, part B: the packed row sums `dots`, the columns `colF`, the moments `momsD`. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq)

theorem dg_eq (a s : ℕ) : dg a s = a/2^s%2^256 := by
  show Nat.land (Nat.shiftRight a s) Pan.X1 = _
  rw [show Pan.X1 = 2^256-1 by decide +kernel]
  exact (Nat.and_two_pow_sub_one_eq_mod _ _).trans (by rw [show Nat.shiftRight a s = a/2^s from Nat.shiftRight_eq_div_pow a s])

theorem revL_eq {α : Type} : ∀ (l a : List α), Pan.revL l a = l.reverse++a
  | [], _ => rfl
  | h::l, a => by
    show Pan.revL l (h::a) = _
    rw [revL_eq l,List.reverse_cons,List.append_assoc]; rfl
theorem fL_eq {β : Sort*} (z : β) (l : List ℕ) (k : List ℕ → β) : Pan.fL z l k = k l := by
  have h₁ : ∀ (l acc : List ℕ) (k : List ℕ → β), (List.rec (motive := fun _ => List ℕ → (List ℕ → β) → β) (fun acc k => k acc)
      (fun a _ ih acc k => ih (a::acc) k) l acc k : β) = k (l.reverse++acc) := by
    intro l; induction l with
    | nil => intro acc k; rfl
    | cons a l ih => intro acc k; refine (ih (a::acc) k).trans ?_; rw [List.reverse_cons,List.append_assoc]; rfl
  have h₂ : ∀ (l acc : List ℕ) (k : List ℕ → β), (List.rec (motive := fun _ => List ℕ → (List ℕ → β) → β) (fun acc k => k acc)
      (fun a _ ih acc k => fc a fun a => ih (a::acc) k) l acc k : β) = k (l.reverse++acc) := by
    intro l; induction l with
    | nil => intro acc k; rfl
    | cons a l ih => intro acc k; refine (fc_eq _ _).trans ((ih (a::acc) k).trans ?_); rw [List.reverse_cons,List.append_assoc]; rfl
  unfold Pan.fL
  rw [h₁,h₂,List.append_nil,List.append_nil,List.reverse_reverse]

/-! ### The lists of 24 numbers -/
abbrev Prs := List (ℕ × (ℕ × ℕ))
/-- number `k`: whole row times digit `k` of the value -/
noncomputable def DL (f : ℕ × ℕ → ℕ) (Z : Prs) : List ℕ := (List.range 24).map fun k => (Z.map fun x => x.1*dg (f x.2) (256*k)).sum
theorem dotN_eq (f : ℕ × ℕ → ℕ) : ∀ (rs : List ℕ) (ps : List (ℕ × ℕ)) (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 : ℕ) (k : List ℕ),
    Pan.dotN 0 f rs ps a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 k = (a0+((List.zip rs ps).map fun x => x.1*dg (f x.2) 0).sum)::(a1+((List.zip rs ps).map fun x => x.1*dg (f x.2) 256).sum)::(a2+((List.zip rs ps).map fun x => x.1*dg (f x.2) 512).sum)::(a3+((List.zip rs ps).map fun x => x.1*dg (f x.2) 768).sum)::(a4+((List.zip rs ps).map fun x => x.1*dg (f x.2) 1024).sum)::(a5+((List.zip rs ps).map fun x => x.1*dg (f x.2) 1280).sum)::(a6+((List.zip rs ps).map fun x => x.1*dg (f x.2) 1536).sum)::(a7+((List.zip rs ps).map fun x => x.1*dg (f x.2) 1792).sum)::(a8+((List.zip rs ps).map fun x => x.1*dg (f x.2) 2048).sum)::(a9+((List.zip rs ps).map fun x => x.1*dg (f x.2) 2304).sum)::(a10+((List.zip rs ps).map fun x => x.1*dg (f x.2) 2560).sum)::(a11+((List.zip rs ps).map fun x => x.1*dg (f x.2) 2816).sum)::(a12+((List.zip rs ps).map fun x => x.1*dg (f x.2) 3072).sum)::(a13+((List.zip rs ps).map fun x => x.1*dg (f x.2) 3328).sum)::(a14+((List.zip rs ps).map fun x => x.1*dg (f x.2) 3584).sum)::(a15+((List.zip rs ps).map fun x => x.1*dg (f x.2) 3840).sum)::(a16+((List.zip rs ps).map fun x => x.1*dg (f x.2) 4096).sum)::(a17+((List.zip rs ps).map fun x => x.1*dg (f x.2) 4352).sum)::(a18+((List.zip rs ps).map fun x => x.1*dg (f x.2) 4608).sum)::(a19+((List.zip rs ps).map fun x => x.1*dg (f x.2) 4864).sum)::(a20+((List.zip rs ps).map fun x => x.1*dg (f x.2) 5120).sum)::(a21+((List.zip rs ps).map fun x => x.1*dg (f x.2) 5376).sum)::(a22+((List.zip rs ps).map fun x => x.1*dg (f x.2) 5632).sum)::(a23+((List.zip rs ps).map fun x => x.1*dg (f x.2) 5888).sum)::k
  | [], ps, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, k => by simp [show ∀ ps, List.zip ([]:List ℕ) (ps : List (ℕ × ℕ)) = [] from fun _ => rfl]; rfl
  | r::rs, [], a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, k => by simp only [List.zip_nil_right,List.map_nil,List.sum_nil,add_zero]; rfl
  | r::rs, p::ps, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, a16, a17, a18, a19, a20, a21, a22, a23, k => by
    refine (dotN_eq f rs ps (a0+r*dg (f p) 0) (a1+r*dg (f p) 256) (a2+r*dg (f p) 512) (a3+r*dg (f p) 768) (a4+r*dg (f p) 1024) (a5+r*dg (f p) 1280) (a6+r*dg (f p) 1536) (a7+r*dg (f p) 1792) (a8+r*dg (f p) 2048) (a9+r*dg (f p) 2304) (a10+r*dg (f p) 2560) (a11+r*dg (f p) 2816) (a12+r*dg (f p) 3072) (a13+r*dg (f p) 3328) (a14+r*dg (f p) 3584) (a15+r*dg (f p) 3840) (a16+r*dg (f p) 4096) (a17+r*dg (f p) 4352) (a18+r*dg (f p) 4608) (a19+r*dg (f p) 4864) (a20+r*dg (f p) 5120) (a21+r*dg (f p) 5376) (a22+r*dg (f p) 5632) (a23+r*dg (f p) 5888) k).trans ?_
    simp only [List.zip_cons_cons,List.map_cons,List.sum_cons,add_assoc]
theorem dots_eq (f : ℕ × ℕ → ℕ) (rs : List ℕ) (ps : List (ℕ × ℕ)) : Pan.dots f rs ps = DL f (List.zip rs ps) := by
  refine (dotN_eq f rs ps 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 []).trans ?_
  simp only [zero_add]
  rfl

theorem addZ_nil : ∀ l : List ℕ, Pan.addZ l [] = l
  | [] => rfl
  | _::_ => rfl
theorem addZ_map {α : Type} (g h : α → ℕ) : ∀ l : List α, Pan.addZ (l.map g) (l.map h) = l.map fun k => g k+h k
  | [] => rfl
  | a::l => by
    show Nat.add (g a) (h a)::Pan.addZ (l.map g) (l.map h) = _
    rw [addZ_map g h l]; rfl
theorem addZ_DL (f : ℕ × ℕ → ℕ) (Z Z' : Prs) : Pan.addZ (DL f Z) (DL f Z') = DL f (Z++Z') := by
  unfold DL; rw [addZ_map]; simp only [List.map_append,List.sum_append]
theorem addZ_DL' (f : ℕ × ℕ → ℕ) (Z : Prs) : Pan.addZ (DL f Z) [] = DL f Z := addZ_nil _

theorem colF_cons (s a : ℕ) (l : List ℕ) : Pan.colF s (a::l) = dg a s+Pan.colF s l*2^256 :=
  congrArg (dg a s+·) (Nat.shiftLeft_eq (Pan.colF s l) 256)
theorem colF_eq (s : ℕ) (g : ℕ → ℕ) (n : ℕ) : Pan.colF s ((List.range n).map g) = ∑ k ∈ range n, dg (g k) s*2^(256*k) := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map]
    rw [colF_cons,ih,sum_range_succ',mul_zero,pow_zero,mul_one,sum_mul,add_comm]
    refine congrArg₂ (·+·) (sum_congr rfl fun k _ => ?_) rfl
    show dg (g (k+1)) s*2^(256*k)*2^256 = dg (g (k+1)) s*2^(256*(k+1))
    rw [mul_add,pow_add,mul_one,mul_assoc]

/-- a table row, orders below 20 -/
def RowP (r : ℕ) : Prop := ∃ e : ℕ → ℕ, r = ∑ i ∈ range 20, e i*2^(256*i) ∧ ∀ i, e i ≤ 2^105

theorem list_sum_lt {α : Type} (g : α → ℕ) (B : ℕ) : ∀ Z : List α, (∀ x ∈ Z, g x ≤ B) → (Z.map g).sum ≤ Z.length*B
  | [], _ => by simp
  | a::Z, h => by
    rw [List.map_cons,List.sum_cons,List.length_cons,add_mul,one_mul,add_comm]
    exact Nat.add_le_add (list_sum_lt g B Z fun x hx => h x (List.mem_cons_of_mem _ hx)) (h a List.mem_cons_self)
theorem list_sum_exch {α : Type} (g : α → ℕ → ℕ) (n : ℕ) : ∀ Z : List α,
    (Z.map fun x => ∑ i ∈ range n, g x i).sum = ∑ i ∈ range n, (Z.map fun x => g x i).sum
  | [] => by simp
  | a::Z => by simp only [List.map_cons,List.sum_cons]; rw [list_sum_exch g n Z,sum_add_distrib]
/-- a digit of a sum of products -/
theorem dg_sum {α : Type} (Z : List α) (r d : α → ℕ) (hr : ∀ x ∈ Z, RowP (r x)) (hd : ∀ x ∈ Z, d x ≤ 2^125) (hl : Z.length ≤ 3000) {n : ℕ} (hn : n < 20) :
    dg ((Z.map fun x => r x*d x).sum) (256*n) = (Z.map fun x => dg (r x) (256*n)*d x).sum := by
  classical
  choose! e he using hr
  have k₁ : ∀ x ∈ Z, dg (r x) (256*n) = e x n := fun x hx => by
    rw [dg_eq,(he x hx).1]; exact digit_sum hn fun i _ => lt_of_le_of_lt ((he x hx).2 i) (by norm_num)
  have k₂ : (Z.map fun x => r x*d x).sum = ∑ i ∈ range 20, (Z.map fun x => e x i*d x).sum*2^(256*i) := by
    rw [show (Z.map fun x => r x*d x) = Z.map fun x => ∑ i ∈ range 20, e x i*d x*2^(256*i) from
      List.map_congr_left fun x hx => by rw [(he x hx).1,sum_mul]; exact sum_congr rfl fun i _ => by ring,list_sum_exch]
    exact sum_congr rfl fun i _ => by rw [←List.sum_map_mul_right]
  rw [dg_eq,k₂,digit_sum hn fun i _ => ?_]
  · exact congrArg List.sum (List.map_congr_left fun x hx => by rw [k₁ x hx])
  · refine lt_of_le_of_lt (list_sum_lt _ (2^105*2^125) Z fun x hx => Nat.mul_le_mul ((he x hx).2 i) (hd x hx)) ?_
    exact lt_of_le_of_lt (Nat.mul_le_mul_right _ hl) (by norm_num)

theorem pn_dg {U : ℕ} (h : PN U) {n : ℕ} (hn : n < 24) : dg U (256*n) ≤ 2^125 := by
  obtain ⟨p,hp⟩ := h; rw [dg_eq]; exact (hp.ltD n hn).le
theorem pn_sum {U : ℕ} (h : PN U) : ∑ k ∈ range 24, dg U (256*k)*2^(256*k) = U := by
  obtain ⟨p,hp⟩ := h
  conv_rhs => rw [hp.sumD]
  exact sum_congr rfl fun k hk => by rw [dg_eq,hp.digitD (mem_range.mp hk)]

/-- what is needed of the pairs (row, value) -/
structure PrsOk (f : ℕ × ℕ → ℕ) (Z : Prs) : Prop where
  row : ∀ x ∈ Z, RowP x.1
  val : ∀ x ∈ Z, PN (f x.2)
  len : Z.length ≤ 3000
/-- **a column of the lists of digits is the packed moment** -/
theorem colF_DL {f : ℕ × ℕ → ℕ} {Z : Prs} (h : PrsOk f Z) {n : ℕ} (hn : n < 20) :
    Pan.colF (256*n) (DL f Z) = (Z.map fun x => dg x.1 (256*n)*f x.2).sum := by
  unfold DL
  rw [colF_eq,show (Z.map fun x => dg x.1 (256*n)*f x.2) = Z.map fun x => ∑ k ∈ range 24, dg x.1 (256*n)*dg (f x.2) (256*k)*2^(256*k) from
    List.map_congr_left fun x hx => by conv_lhs => rw [←pn_sum (h.val x hx)]
                                       rw [mul_sum]; exact sum_congr rfl fun k _ => by ring,list_sum_exch]
  refine sum_congr rfl fun k hk => ?_
  rw [dg_sum Z (fun x => x.1) (fun x => dg (f x.2) (256*k)) h.row (fun x hx => pn_dg (h.val x hx) (mem_range.mp hk)) h.len hn,←List.sum_map_mul_right]

/-- the real moment of order `n` over pairs -/
noncomputable def mo (f : ℕ × ℕ → ℕ) (Z : Prs) (n : ℕ) (v : ℝ) : ℝ := (Z.map fun x => (dg x.1 (256*n):ℝ)/2^104*val (f x.2) v).sum
/-- sum of the weights -/
noncomputable def wt (Z : Prs) (n : ℕ) : ℕ := (Z.map fun x => dg x.1 (256*n)).sum

theorem rowP_dg {r : ℕ} (h : RowP r) {n : ℕ} (hn : n < 20) : dg r (256*n) ≤ 2^105 := by
  obtain ⟨e,h₁,h₂⟩ := h
  rw [dg_eq,h₁,digit_sum hn fun i _ => lt_of_le_of_lt (h₂ i) (by norm_num)]; exact h₂ n
theorem lin_sum {f : ℕ × ℕ → ℕ} {n : ℕ} (hn : n < 20) : ∀ {Z : Prs}, (∀ x ∈ Z, RowP x.1) → (∀ x ∈ Z, PN (f x.2)) →
    Lin 24 (((Z.map fun x => dg x.1 (256*n)*f x.2).sum:ℕ)-N0*(wt Z n:ℕ)) (Z.length*(2^105*2^124)) (fun v => 2^208*mo f Z n v)
  | [], _, _ => by
    refine ((Lin.zero (D:=24)).mono (by simp)).cast (by simp [wt]) |>.of_eq fun v => ?_
    simp [mo]
  | a::Z, h₁, h₂ => by
    have ih := lin_sum hn (fun x hx => h₁ x (List.mem_cons_of_mem _ hx)) (fun x hx => h₂ x (List.mem_cons_of_mem _ hx))
    have hr := rowP_dg (h₁ a List.mem_cons_self) hn
    have hp := ((Lin.of (h₂ a List.mem_cons_self)).smul (dg a.1 (256*n):ℤ))
    refine (((hp.add ih).mono ?_).cast ?_).of_eq fun v => ?_
    · rw [List.length_cons,abs_of_nonneg (Int.natCast_nonneg _)]
      have : ((dg a.1 (256*n):ℕ):ℤ) ≤ 2^105 := by exact_mod_cast hr
      push_cast; nlinarith
    · simp only [wt,List.map_cons,List.sum_cons]; push_cast; ring
    · simp only [mo,List.map_cons,List.sum_cons]; push_cast; ring
end PanD

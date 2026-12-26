/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.DC

@[expose] public section

/-! Lane D, part P: what `prep` hands over; the first row of the table; the rows used in the sums. -/
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxRecDepth 100000
namespace PanD
open Polynomial Finset
open Pan (Pol pkz RC red N0 ep dg fc fc_eq pf X1 Y1 SpE MY Rs Gd)

theorem pf_sum (w : ℕ) : ∀ (n : ℕ) (f : ℕ → ℕ), pf w n f = ∑ i ∈ range n, f i*2^(w*i)
  | 0, _ => rfl
  | n+1, f => by
    show f 0+2^w*pf w n (fun k => f (k+1)) = _
    rw [pf_sum w n,sum_range_succ',mul_zero,pow_zero,mul_one,add_comm,mul_sum]
    refine congrArg₂ (·+·) (sum_congr rfl fun i _ => ?_) rfl
    rw [mul_add,pow_add,mul_one]; ring

/-! ### Even digits with stride 24 -/
def Dv (d : ℕ → ℕ) (i : ℕ) : ℕ := ∑ m ∈ range 10, if 22*m ≤ i ∧ i < 22*m+24 then d (i-22*m) else 0
theorem spread (B : ℕ) (d : ℕ → ℕ) : (∑ m ∈ range 10, B^(22*m))*(∑ n ∈ range 24, d n*B^n) = ∑ i ∈ range 240, Dv d i*B^i := by
  have h : ∀ m < 10, ∑ i ∈ range 240, (if 22*m ≤ i ∧ i < 22*m+24 then d (i-22*m) else 0)*B^i = B^(22*m)*∑ n ∈ range 24, d n*B^n := by
    intro m hm
    rw [mul_sum]
    have e : ∑ i ∈ range 240, (if 22*m ≤ i ∧ i < 22*m+24 then d (i-22*m) else 0)*B^i = ∑ i ∈ Ico (22*m) (22*m+24), d (i-22*m)*B^i := by
      rw [←sum_subset (s₁:=Ico (22*m) (22*m+24)) (fun i hi => by rw [mem_Ico] at hi; rw [mem_range]; omega) fun i _ hi => by
        rw [mem_Ico] at hi; rw [if_neg hi,zero_mul]]
      exact sum_congr rfl fun i hi => by rw [mem_Ico] at hi; rw [if_pos hi]
    rw [e,sum_Ico_eq_sum_range,Nat.add_sub_cancel_left]
    refine sum_congr rfl fun n _ => ?_
    rw [Nat.add_sub_cancel_left,pow_add]; ring
  rw [sum_mul]
  simp only [Dv,sum_mul]
  rw [sum_comm]
  exact (sum_congr rfl fun m hm => h m (mem_range.mp hm)).symm
theorem Dv_even (d : ℕ → ℕ) {m : ℕ} (hm : m < 10) : Dv d (24*m) = d (2*m) := by
  unfold Dv
  rw [sum_eq_single m]
  · rw [if_pos (by omega)]; congr 1; omega
  · intro b hb hne
    rw [mem_range] at hb
    rw [if_neg]; omega
  · intro h; exact absurd (mem_range.mpr hm) h
theorem Dv_le {d : ℕ → ℕ} (hd : ∀ n, d n ≤ 2^105) (i : ℕ) : Dv d i < 2^256 := by
  refine lt_of_le_of_lt (sum_le_sum (g:=fun _ => 2^105) fun m _ => ?_) (by rw [sum_const,card_range]; norm_num)
  split_ifs
  · exact hd _
  · exact Nat.zero_le _
theorem stride (g : ℕ → ℕ) (h : ∀ i, i%24 ≠ 0 → g i = 0) : ∀ M, ∑ i ∈ range (24*M), g i = ∑ m ∈ range M, g (24*m)
  | 0 => rfl
  | M+1 => by
    have h₀ : ∑ j ∈ range 23, g (24*M+(j+1)) = 0 := sum_eq_zero fun j hj => h _ (by rw [mem_range] at hj; omega)
    rw [mul_add,mul_one,sum_range_add,stride g h M,sum_range_succ (fun m => g (24*m)) M,sum_range_succ' _ 23,h₀,zero_add,add_zero]
theorem even_part {d : ℕ → ℕ} (hd : ∀ n, d n ≤ 2^105) :
    Nat.land (Nat.mul SpE (∑ n ∈ range 24, d n*2^(256*n))) MY = ∑ m ∈ range 10, d (2*m)*2^(6144*m) := by
  have e₁ : SpE = ∑ m ∈ range 10, (2^256)^(22*m) := by decide +kernel
  have e₂ : MY = pf 256 240 (fun i => if i%24 = 0 then 2^256-1 else 0) := by decide +kernel
  have e₃ : Nat.mul SpE (∑ n ∈ range 24, d n*2^(256*n)) = pf 256 240 (Dv d) := by
    rw [pf_sum,show Nat.mul SpE (∑ n ∈ range 24, d n*2^(256*n)) = SpE*(∑ n ∈ range 24, d n*2^(256*n)) from rfl,e₁]
    simp only [pow_mul 2 256]
    exact spread (2^256) d
  rw [e₂,e₃]
  refine (Pan.pf_land (fun i _ => Dv_le hd i) (fun i _ => by split_ifs <;> norm_num)).trans ?_
  rw [pf_sum,show 240 = 24*10 by norm_num,stride]
  · refine sum_congr rfl fun m hm => ?_
    rw [mem_range] at hm
    rw [if_pos (by omega),Dv_even d hm,Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (lt_of_le_of_lt (hd _) (by norm_num)),show 256*(24*m) = 6144*m by ring]
  · intro i hi
    (try dsimp only)
    rw [if_neg hi]; simp

/-! ### Rows -/
def RowF (r : ℕ) : Prop := ∃ d : ℕ → ℕ, r = ∑ n ∈ range 24, d n*2^(256*n) ∧ ∀ n, d n ≤ 2^105
theorem rowF_dg {r : ℕ} {d : ℕ → ℕ} (h : r = ∑ n ∈ range 24, d n*2^(256*n)) (hd : ∀ n, d n ≤ 2^105) {n : ℕ} (hn : n < 24) : dg r (256*n) = d n := by
  rw [dg_eq,h]; exact digit_sum hn fun i _ => lt_of_le_of_lt (hd i) (by norm_num)
noncomputable def Ov (r : ℕ) : ℕ := Nat.land (Nat.mul SpE (Nat.shiftRight r 256)) MY
noncomputable def Ev (r : ℕ) : ℕ := Nat.land (Nat.mul SpE r) MY
theorem Ev_eq {r : ℕ} (h : RowF r) : Ev r = ∑ m ∈ range 10, dg r (256*(2*m))*2^(6144*m) := by
  obtain ⟨d,h₁,h₂⟩ := h
  have := even_part h₂
  rw [←h₁] at this
  exact this.trans (sum_congr rfl fun m hm => by rw [mem_range] at hm; rw [rowF_dg h₁ h₂ (by omega)])
theorem split_eq {β : Type} (r : ℕ) (k : ℕ → ℕ → β) : Pan.split r k = k (Ev r) (Ov r) := by unfold Pan.split; rw [fc_eq,fc_eq]; rfl
theorem rowsOf_eq : ∀ (n : ℕ) (l : List ℕ) (acc : List (ℕ × ℕ)) (e o : ℕ), n ≤ l.length →
    ∃ L o', Pan.rowsOf n l acc e o = .mk L (e+((l.take n).map Ev).sum) o'
  | 0, l, acc, e, o, _ => ⟨Pan.revL acc [],o,by simp; rfl⟩
  | n+1, [], _, _, _, h => absurd h (Nat.not_succ_le_zero n)
  | n+1, r::l, acc, e, o, h => by
    obtain ⟨L,o',h'⟩ := rowsOf_eq n l ((Ev r,Ov r)::acc) (e+Ev r)
      (o+Ov r) (Nat.le_of_succ_le_succ h)
    refine ⟨L,o',?_⟩
    have e₁ : Pan.rowsOf (n+1) (r::l) acc e o = Pan.split r fun E O => fc (Nat.add e E) fun e => fc (Nat.add o O) fun o => Pan.rowsOf n l ((E,O)::acc) e o := rfl
    rw [e₁,split_eq]
    refine (fc_eq _ _).trans ((fc_eq _ _).trans (h'.trans ?_))
    rw [List.take_succ_cons,List.map_cons,List.sum_cons,add_assoc]

/-- total weight of order `n` over the rows `1 ≤ l ≤ 1361`, both sides and the centre -/
noncomputable def zw (t : List ℕ) (n : ℕ) : ℕ := (if n = 0 then 2^104 else 0)+2*((t.take 1361).map fun r => dg r (256*n)).sum
noncomputable def zt (t : List ℕ) (n : ℕ) : ℕ := if n%2 = 0 then zw t n else 0
set_option maxRecDepth 20000 in
theorem zw_le {t : List ℕ} (h : ∀ r ∈ t, RowF r) {n : ℕ} (hn : n < 20) : zw t n ≤ 2^117 := by
  unfold zw
  have := list_sum_lt (fun r => dg r (256*n)) (2^105) (t.take 1361) fun r hr => by
    obtain ⟨d,h₁,h₂⟩ := h r (List.mem_of_mem_take hr)
    show dg r (256*n) ≤ _
    rw [rowF_dg h₁ h₂ (by omega)]; exact h₂ n
  have h' : (t.take 1361).length ≤ 1361 := by rw [List.length_take]; exact min_le_left _ _
  have h'' := Nat.mul_le_mul_right (2^105) h'
  generalize ((t.take 1361).map fun r => dg r (256*n)).sum = S at *
  generalize (t.take 1361).length = S' at *
  split_ifs <;> omega
theorem ze_eq {t : List ℕ} (h : ∀ r ∈ t, RowF r) : 2^104+2*((t.take 1361).map Ev).sum = ∑ m ∈ range 10, zw t (2*m)*2^(6144*m) := by
  have e₁ : ((t.take 1361).map Ev).sum = ∑ m ∈ range 10, ((t.take 1361).map fun r => dg r (256*(2*m))).sum*2^(6144*m) := by
    rw [show (t.take 1361).map Ev = (t.take 1361).map fun r => ∑ m ∈ range 10, dg r (256*(2*m))*2^(6144*m) from
      List.map_congr_left fun r hr => Ev_eq (h r (List.mem_of_mem_take hr)),list_sum_exch]
    exact sum_congr rfl fun m _ => by rw [←List.sum_map_mul_right]
  have e₂ : 2^104 = ∑ m ∈ range 10, (if 2*m = 0 then 2^104 else 0)*2^(6144*m) := by
    rw [sum_eq_single 0 (fun b _ hb => by rw [if_neg (by omega),zero_mul]) (fun h => absurd (mem_range.mpr (by norm_num)) h)]; simp
  rw [e₁,mul_sum]
  conv_lhs => rw [e₂]
  rw [←sum_add_distrib]
  exact sum_congr rfl fun m _ => by unfold zw; ring
/-- digit `i` in base `2^6144` -/
theorem big_digit {i : ℕ} (hi : i < 10) {d : ℕ → ℕ} (hd : ∀ m < 10, d m < 2^6144) : Nat.land ((∑ m ∈ range 10, d m*2^(6144*m)) >>> (6144*i)) Y1 = d i := by
  rw [show Y1 = 2^6144-1 by decide +kernel]
  refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans ?_
  rw [Nat.shiftRight_eq_div_pow]
  simp only [pow_mul]
  exact digit_pow (by positivity) i 10 d hi hd

theorem zeds_eq {d : ℕ → ℕ} (hd : ∀ m, d m < 2^256) : ∀ (N i : ℕ) (acc : List ℕ),
    Pan.zeds N (∑ m ∈ range N, d (i+m)*2^(6144*m)) acc = desc (2*i) (2*N) (fun n => if n%2 = 0 then d (n/2) else 0)++acc
  | 0, _, _ => rfl
  | N+1, i, acc => by
    have e : ∑ m ∈ range (N+1), d (i+m)*2^(6144*m) = d i+2^6144*∑ m ∈ range N, d (i+1+m)*2^(6144*m) := by
      rw [sum_range_succ',mul_sum,add_comm]
      refine congrArg₂ (·+·) (by simp) (sum_congr rfl fun m _ => ?_)
      rw [mul_add,pow_add,mul_one,show i+(m+1) = i+1+m by ring]; ring
    have e₁ : Nat.land (∑ m ∈ range (N+1), d (i+m)*2^(6144*m)) X1 = d i := by
      rw [e,show X1 = 2^256-1 by decide +kernel]
      refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans ?_
      rw [show (2:ℕ)^6144 = 2^256*2^5888 by rw [←pow_add],mul_assoc,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (hd i)]
    have e₂ : Nat.shiftRight (∑ m ∈ range (N+1), d (i+m)*2^(6144*m)) 6144 = ∑ m ∈ range N, d (i+1+m)*2^(6144*m) := by
      rw [e]
      refine (Nat.shiftRight_eq_div_pow _ _).trans ?_
      rw [Nat.add_mul_div_left _ _ (by positivity),Nat.div_eq_of_lt ((hd i).trans (by norm_num)),zero_add]
    have e₀ : Pan.zeds (N+1) (∑ m ∈ range (N+1), d (i+m)*2^(6144*m)) acc = fc (Nat.land (∑ m ∈ range (N+1), d (i+m)*2^(6144*m)) X1) fun d' =>
      fc (Nat.shiftRight (∑ m ∈ range (N+1), d (i+m)*2^(6144*m)) 6144) fun z => Pan.zeds N z (0::d'::acc) := rfl
    rw [e₀,fc_eq,fc_eq,e₁,e₂,zeds_eq hd N (i+1),show 2*(N+1) = 2*N+1+1 by ring,desc_low,desc_low,List.append_assoc,List.append_assoc,
      show 2*i+1+1 = 2*(i+1) by ring]
    simp

/-- **what the row stage gets** -/
theorem prep_ok {g : Gd} {t : List ℕ} (h : ∀ r ∈ t, RowF r) (hl : 1361 ≤ t.length) (k : Rs → Bool) :
    ∃ L ke ko, Pan.prep g (2^104::t) k = k ⟨L,2^104,ke,ko,desc 0 20 (zt t),Pan.pcs (asc 0 20 (zt t)) 0 0 0 0,g.kc,g.sp,g.le,g.ri⟩ ∧
      ∀ i < 10, Nat.land (ke >>> (6144*i)) Y1 = N0*zw t (2*i) := by
  cases g with
  | mk nds QN J q2 kc sp le ri =>
  obtain ⟨L,o,h₁⟩ := rowsOf_eq 1361 t [] 0 0 hl
  have e₀ : Nat.land (Nat.mul SpE (2^104)) MY = 2^104 := by decide +kernel
  have hz : ∀ m, m < 10 → zw t (2*m) ≤ 2^117 := fun m hm => zw_le h (by omega)
  refine ⟨L,(2^104+2*((t.take 1361).map Ev).sum)*N0,o*Pan.NN,?_,fun i hi => ?_⟩
  · show Pan.split (2^104) (fun E0 _ => Pan.Rw.rec (motive := fun _ => Bool) (fun l e o => fc (Nat.add E0 (Nat.shiftLeft e 1)) fun ze => fc (Nat.mul ze N0) fun ke =>
      fc (Nat.mul o Pan.NN) fun ko => Pan.fL false (Pan.zeds 10 ze []) fun zs => k ⟨l,E0,ke,ko,zs,Pan.pcs (Pan.revL zs []) 0 0 0 0,kc,sp,le,ri⟩)
        (Pan.rowsOf 1361 t [] 0 0)) = _
    rw [split_eq,show Ev (2^104) = 2^104 from e₀,h₁]
    show (fc _ fun ze => fc _ fun ke => fc _ fun ko => Pan.fL false _ _) = _
    rw [fc_eq,fc_eq,fc_eq,fL_eq]
    have e₁ : Nat.add (2^104) (Nat.shiftLeft (0+((t.take 1361).map Ev).sum) 1) = 2^104+2*((t.take 1361).map Ev).sum := by
      rw [zero_add]
      refine congrArg (2^104+·) ((Nat.shiftLeft_eq _ _).trans ?_)
      rw [pow_one,mul_comm]
    have e₂ : Pan.zeds 10 (2^104+2*((t.take 1361).map Ev).sum) [] = desc 0 20 (zt t) := by
      have := zeds_eq (d:=fun m => if m < 10 then zw t (2*m) else 0) (fun m => by
        (try dsimp only); split_ifs with hm
        · exact lt_of_le_of_lt (hz m hm) (by norm_num)
        · positivity) 10 0 []
      rw [List.append_nil] at this
      rw [ze_eq h]
      refine Eq.trans ?_ (this.trans (desc_congr fun n _ hn => ?_))
      · refine congrArg (Pan.zeds 10 · []) (sum_congr rfl fun m hm => ?_)
        rw [mem_range] at hm
        rw [zero_add,if_pos hm]
      · unfold zt
        by_cases c : n%2 = 0
        · rw [if_pos c,if_pos c,if_pos (by omega),show 2*(n/2) = n by omega]
        · rw [if_neg c,if_neg c]
    rw [e₁,e₂,revL_eq,List.append_nil,desc_rev]
    rfl
  · rw [ze_eq h,sum_mul]
    have := big_digit hi (d:=fun m => zw t (2*m)*N0) fun m hm => by
      refine lt_of_le_of_lt (Nat.mul_le_mul_right N0 (hz m hm)) (by decide +kernel)
    rw [mul_comm N0]
    refine Eq.trans ?_ this
    congr 2
    exact sum_congr rfl fun m _ => by ring

/-! ### The first row, and the rows used in the sums -/
theorem table_head (q : ℕ) : ∀ (n R J : ℕ) (acc : List ℕ), ∃ l, Pan.table q n R J acc = l++R::acc
  | 0, R, J, acc => ⟨[],rfl⟩
  | n+1, R, J, acc => by
    have e : Pan.table q (n+1) R J acc = Pan.mp R J fun R' => Pan.mp J q fun J => Pan.table q n R' J (R::acc) := rfl
    rw [e]
    unfold Pan.mp
    rw [fc_eq,fc_eq]
    obtain ⟨l,h⟩ := table_head q n (Nat.shiftRight (Nat.land (Nat.mul R J) Pan.MP) 104) (Nat.shiftRight (Nat.land (Nat.mul J q) Pan.MP) 104) (R::acc)
    exact ⟨l++[_],by rw [h,List.append_assoc]; rfl⟩
theorem rows_head {g : Gd} {rows : List ℕ} (h : ∀ {β : Type} (z : β) (k : List ℕ → β), Pan.rowsG z g k = k rows) : ∃ t, rows = 2^104::t := by
  cases g with
  | mk nds QN J q2 kc sp le ri =>
  have h₁ := h ([]:List ℕ) id
  have e : Pan.rowsG ([]:List ℕ) ⟨nds,QN,J,q2,kc,sp,le,ri⟩ id = Pan.fL [] (Pan.revL (Pan.table q2 Pan.LT (2^104) J []) []) id := rfl
  rw [e,fL_eq] at h₁
  obtain ⟨l,h₂⟩ := table_head q2 Pan.LT (2^104) J []
  rw [h₂,revL_eq,List.append_nil,List.reverse_append] at h₁
  exact ⟨l.reverse,h₁.symm⟩
/-- a row without the orders 20 to 23 -/
noncomputable def cut20 (r : ℕ) : ℕ := Nat.land r (Nat.pred (Nat.shiftLeft 1 5120))
theorem rowsM_eq (a : ℕ) (t : List ℕ) : Pan.rowsM (a::t) = (t.take 1361).map cut20 := by
  have h : ∀ (n : ℕ) (l : List ℕ), (Nat.rec (motive := fun _ => List ℕ → List ℕ) (fun _ => [])
    (fun _ ih l => List.rec (motive := fun _ => List ℕ) [] (fun r l _ => cut20 r::ih l) l) n l : List ℕ) = (l.take n).map cut20 := by
    intro n; induction n with
    | zero => intro l; simp
    | succ n ih =>
      intro l
      cases l with
      | nil => rfl
      | cons r l => rw [List.take_succ_cons,List.map_cons,←ih l]
  exact h 1361 t
theorem cut20_ok {r : ℕ} (h : RowF r) : RowP (cut20 r) ∧ ∀ n < 20, dg (cut20 r) (256*n) = dg r (256*n) := by
  obtain ⟨d,h₁,h₂⟩ := h
  have e : cut20 r = ∑ n ∈ range 20, d n*2^(256*n) := by
    unfold cut20
    rw [show Nat.pred (Nat.shiftLeft 1 5120) = 2^5120-1 by decide +kernel]
    refine (Nat.and_two_pow_sub_one_eq_mod _ _).trans ?_
    rw [h₁,show 24 = 20+4 by norm_num,sum_range_add]
    have e₁ : ∑ x ∈ range 4, d (20+x)*2^(256*(20+x)) = 2^5120*∑ x ∈ range 4, d (20+x)*2^(256*x) := by
      rw [mul_sum]; exact sum_congr rfl fun x _ => by rw [mul_add,pow_add]; ring
    rw [e₁,Nat.add_mul_mod_self_left]
    exact Nat.mod_eq_of_lt (sum_lt (m:=20) fun i _ => lt_of_le_of_lt (h₂ i) (by norm_num))
  refine ⟨⟨d,e,h₂⟩,fun n hn => ?_⟩
  rw [rowF_dg h₁ h₂ (by omega),dg_eq,e]
  exact digit_sum hn fun i _ => lt_of_le_of_lt (h₂ i) (by norm_num)
end PanD

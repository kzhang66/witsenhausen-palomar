/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V21Row

@[expose] public section

/-! Sums over the rows of a block. -/
namespace W21
open W19 W19.Cube Finset
set_option autoImplicit false
variable {L₀ : ℕ} {h : Sh} {M : Marks L₀}

/-- The row variable. -/
noncomputable def sig (n : ℕ) (i : Fin n) : ℝ := (2*(i:ℕ)+1-n)/n
theorem sig_le {n : ℕ} (i : Fin n) : |sig n i| ≤ 1 := by
  have hi := i.2
  have h₁ : ((i:ℕ):ℝ)+1 ≤ n := by exact_mod_cast hi
  have hn : (0:ℝ) < n := by have : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _; linarith
  have h₀ : (0:ℝ) ≤ (i:ℕ) := Nat.cast_nonneg _
  unfold sig
  rw [abs_div,abs_of_pos hn,div_le_one hn,abs_le]
  constructor <;> linarith

/-- The weight of a lane in a sum: only the last lane of a block counts. -/
noncomputable def phi1 (h : Sh) (M : Marks L₀) (l : ℕ) : ℝ := if l%h.E = h.E-1 then gam h.nb M (l/h.E) else 0
structure SumX (h : Sh) (M : Marks L₀) (y : ℝ) (p n m r : ℕ) : Prop where
  ex : ∃ t : ℕ → ℤ, (∀ l, t l ≠ 0 → l%h.E = h.E-1 → l < h.L ∧ Rb h M l) ∧ (p:ℤ)-(n:ℤ) = enc h.K (h.L+h.E) t ∧ norm1 (h.L+h.E) t ≤ m ∧
    |y*2^(2*h.s+h.F)-pair (h.L+h.E) (phi1 h M) t| ≤ r
def SumW (h : Sh) (M : Marks L₀) (y : ℝ) (A : W) : Prop := W.rec (motive := fun _ => Prop) True (fun p n m r => SumX h M y p n m r) A
theorem sum0 : SumW h M 0 (raw 0) :=
  ⟨fun _ => 0,fun l hl => absurd rfl hl,by simp [enc],by rw [norm1_zero]; simp,by rw [pair_zero]; simp⟩
theorem SumW.congr {x y : ℝ} {A : W} (hA : SumW h M x A) (hxy : x = y) : SumW h M y A := hxy ▸ hA

/-! ### Power sums -/
theorem powS_eq (n e : ℕ) : powS n e = ∑ k ∈ range n, ((2*k+1-n)+(n-(2*k+1)))^e := by
  unfold powS
  suffices H : ∀ m, (Nat.rec (motive := fun _ => ℕ) 0 (fun k ih => Nat.add ih (Nat.pow (Nat.add (Nat.sub (Nat.succ (Nat.mul 2 k)) n) (Nat.sub n (Nat.succ (Nat.mul 2 k)))) e)) m : ℕ) =
      ∑ k ∈ range m, ((2*k+1-n)+(n-(2*k+1)))^e from H n
  intro m
  induction m with
  | zero => rfl
  | succ m ih => rw [sum_range_succ,←ih]; rfl
theorem abs_nat (a b : ℕ) : (((a-b)+(b-a):ℕ):ℝ) = |(a:ℝ)-b| := by
  rcases le_total a b with h₁ | h₁
  · have h₂ : (a:ℝ)-b ≤ 0 := sub_nonpos.mpr (by exact_mod_cast h₁)
    rw [Nat.sub_eq_zero_of_le h₁,zero_add,Nat.cast_sub h₁,abs_of_nonpos h₂]; ring
  · have h₂ : 0 ≤ (a:ℝ)-b := sub_nonneg.mpr (by exact_mod_cast h₁)
    rw [Nat.sub_eq_zero_of_le h₁,add_zero,Nat.cast_sub h₁,abs_of_nonneg h₂]
theorem sig_even {n e : ℕ} (he : e%2 = 0) : ∑ i : Fin n, sig n i^e = (powS n e:ℝ)/(n:ℝ)^e := by
  have h₀ : ∑ i : Fin n, sig n i^e = ∑ i ∈ range n, ((2*(i:ℝ)+1-n)/n)^e := Fin.sum_univ_eq_sum_range (fun i => ((2*(i:ℝ)+1-n)/n)^e) n
  rw [powS_eq,h₀]
  push_cast [Nat.cast_sum,Nat.cast_pow]
  rw [sum_div]
  refine sum_congr rfl fun k _ => ?_
  have h₁ := abs_nat (2*k+1) n
  push_cast at h₁
  rw [h₁,(Nat.even_iff.mpr he).pow_abs,div_pow]
theorem sig_odd {n e : ℕ} (he : e%2 ≠ 0) : ∑ i : Fin n, sig n i^e = 0 := by
  have ho : Odd e := Nat.odd_iff.mpr (by omega)
  have h₁ : ∑ i : Fin n, sig n i^e = ∑ i : Fin n, -(sig n i^e) := by
    rw [←Equiv.sum_comp Fin.revPerm (fun i => sig n i^e)]
    refine sum_congr rfl fun i _ => ?_
    rw [←ho.neg_pow]
    congr 1
    unfold sig
    have hi := i.2
    have h₂ : ((Fin.revPerm i : Fin n):ℕ) = n-(i+1) := by simp [Fin.val_rev]
    rw [h₂,Nat.cast_sub (by omega)]
    push_cast; ring
  rw [sum_neg_distrib] at h₁
  linarith

/-- The stored coefficients. -/
def cof (h : Sh) (n d e : ℕ) : ℕ := if e%2 = 0 then (powS n e <<< h.F)/(n^e*d) else 0
theorem cof_near {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (e : ℕ) : |(∑ i : Fin n, sig n i^e)*(2^h.F/d)-(cof h n d e:ℝ)| ≤ 1 := by
  unfold cof
  split_ifs with he
  · rw [sig_even he]
    have h₁ := div_near (powS n e <<< h.F) (n^e*d) (by positivity)
    have e₁ : (powS n e:ℝ)/(n:ℝ)^e*(2^h.F/d) = ((powS n e <<< h.F:ℕ):ℝ)/((n^e*d:ℕ):ℝ) := by
      rw [Nat.shiftLeft_eq]; push_cast; rw [div_mul_div_comm]
    rw [e₁]; exact h₁
  · rw [sig_odd he]; simp
theorem powC_eq (h : Sh) (n d : ℕ) : ∀ m, powC h n d m = (∑ e ∈ range m, cof h n d e*2^(h.K*(h.E-1-e)),∑ e ∈ range m, cof h n d e) := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [sum_range_succ,sum_range_succ]
    have e : powC h n d (m+1) = cd (evenB m) ((fun c => (Nat.add (powC h n d m).1 (Nat.shiftLeft c (Nat.mul h.K (Nat.sub (Nat.pred h.E) m))),Nat.add (powC h n d m).2 c))
      (Nat.div (Nat.shiftLeft (powS n m) h.F) (Nat.mul (Nat.pow n m) d))) (powC h n d m) := rfl
    rw [e,ih]
    unfold cof evenB
    by_cases he : m%2 = 0
    · have : Nat.beq (Nat.mod m 2) 0 = true := by rw [show Nat.mod m 2 = 0 from he]; rfl
      rw [cd_true this,if_pos he,←Nat.shiftLeft_eq]
      rfl
    · have : Nat.beq (Nat.mod m 2) 0 = false := by
        cases hb : Nat.beq (Nat.mod m 2) 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true hb) he
      rw [cd_false this,if_neg he,Nat.zero_mul,add_zero,add_zero]

/-! ### Convolution with the coefficients -/
def conv (E : ℕ) (C : ℕ → ℕ) (t : ℕ → ℤ) (l : ℕ) : ℤ := ∑ e ∈ range E, (C e:ℤ)*(if E-1-e ≤ l then t (l-(E-1-e)) else 0)
theorem shift_sum {R : Type} [AddCommMonoid R] {E L j : ℕ} (hj : j ≤ E) (F : ℕ → ℤ → R) (hF : ∀ l, F l 0 = 0) {t : ℕ → ℤ} (ht : ∀ l, L ≤ l → t l = 0) :
    ∑ l ∈ range (L+E), F l (if j ≤ l then t (l-j) else 0) = ∑ l ∈ range L, F (l+j) (t l) := by
  have e : L+E = j+(L+(E-j)) := by omega
  rw [e,sum_range_add,sum_eq_zero (fun l hl => by rw [if_neg (by have := mem_range.mp hl; omega),hF]),zero_add,sum_range_add]
  have h₂ : ∑ x ∈ range (E-j), F (j+(L+x)) (if j ≤ j+(L+x) then t (j+(L+x)-j) else 0) = 0 := sum_eq_zero fun x _ => by
    rw [if_pos (by omega),ht _ (by omega),hF]
  rw [h₂,add_zero]
  refine sum_congr rfl fun l _ => ?_
  rw [if_pos (by omega),show j+l-j = l by omega,add_comm]
theorem conv_sum {R : Type} [CommRing R] {E L : ℕ} (C : ℕ → ℕ) (w : ℕ → R) {t : ℕ → ℤ} (ht : ∀ l, L ≤ l → t l = 0) :
    ∑ l ∈ range (L+E), ((conv E C t l:ℤ):R)*w l = ∑ l ∈ range L, (t l:R)*∑ e ∈ range E, (C e:R)*w (l+(E-1-e)) := by
  unfold conv
  simp only [Int.cast_sum,sum_mul]
  rw [sum_comm]
  simp only [mul_sum]
  rw [sum_comm (s:=range L)]
  refine sum_congr rfl fun e he => ?_
  rw [←shift_sum (E:=E) (L:=L) (j:=E-1-e) (by omega) (fun l (z:ℤ) => (z:R)*((C e:R)*w l)) (fun l => by simp) ht]
  refine sum_congr rfl fun l _ => ?_
  push_cast; ring
theorem conv_norm {E L : ℕ} (C : ℕ → ℕ) {t : ℕ → ℤ} (ht : ∀ l, L ≤ l → t l = 0) : norm1 (L+E) (conv E C t) ≤ norm1 L t*((∑ e ∈ range E, C e:ℕ):ℤ) := by
  unfold norm1 conv
  calc
    _ ≤ ∑ l ∈ range (L+E), ∑ e ∈ range E, (C e:ℤ)*|if E-1-e ≤ l then t (l-(E-1-e)) else 0| := sum_le_sum fun l _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun e _ => by rw [abs_mul,Nat.abs_cast])
    _ = ∑ e ∈ range E, (C e:ℤ)*∑ l ∈ range L, |t l| := by
      rw [sum_comm]
      refine sum_congr rfl fun e he => ?_
      rw [←mul_sum]
      congr 1
      exact shift_sum (E:=E) (L:=L) (j:=E-1-e) (by omega) (fun _ (z:ℤ) => |z|) (fun _ => abs_zero) ht
    _ = _ := by rw [←sum_mul]; push_cast; ring

theorem phi_conv (hf : h.Fits L₀) (C : ℕ → ℕ) (l : ℕ) : ∑ e ∈ range h.E, (C e:ℝ)*phi1 h M (l+(h.E-1-e)) = (C (l%h.E):ℝ)*gam h.nb M (l/h.E) := by
  have hE := hf.E_pos
  have hr := Nat.mod_lt l hE
  have key : ∀ e < h.E, (l+(h.E-1-e))%h.E = h.E-1 → e = l%h.E := by
    intro e he hh
    have h₁ := Nat.div_add_mod l h.E
    set q := l/h.E
    set r := l%h.E
    by_cases hc : r+(h.E-1-e) < h.E
    · rw [←h₁,add_assoc,(dm hc).2] at hh; omega
    · have e₂ : l+(h.E-1-e) = h.E*(q+1)+(r+(h.E-1-e)-h.E) := by rw [mul_add]; omega
      rw [e₂,(dm (by omega)).2] at hh; omega
  rw [sum_eq_single (l%h.E)]
  · have h₁ := Nat.div_add_mod l h.E
    have e₂ : l+(h.E-1-l%h.E) = h.E*(l/h.E)+(h.E-1) := by omega
    unfold phi1
    rw [e₂,(dm (by omega)).1,(dm (by omega)).2,if_pos rfl]
  · intro e he hne
    unfold phi1
    rw [if_neg fun hh => hne (key e (mem_range.mp he) hh),mul_zero]
  · intro hh; exact absurd (mem_range.mpr hr) hh

/-- **Sum of a product over a block.** -/
theorem accT_ok (hf : h.Fits L₀) {n d : ℕ} (hn : 0 < n) (hd : 0 < d) {x y : Fin n → ℝ} {P R : T} {z : ℝ} {A : W} (hP : In h M (sig n) x P) (hR : In h M (sig n) y R)
    (hA : SumW h M z A) : SumW h M (z+(∑ i, x i*y i)/d) (accT h n d P R A) := by
  have hm := mulT_ok hf (sig_le (n:=n)) false 1 (raw0 (sig n)) hP hR
  cases A with
  | bad => trivial
  | mk p0 n0 m0 r0 =>
  unfold accT
  revert hm
  cases mulT h false 1 (raw 0) P R with
  | bad => intro _; trivial
  | mk p q m r =>
  intro hm
  show SumW h M _ (Prod.rec (motive := fun _ => W) (fun c s => addC h n d c s p q m r p0 n0 m0 r0) (powC h n d h.E))
  rw [powC_eq]
  obtain ⟨u,u₁,u₂,u₃,u₄⟩ := hA.ex
  obtain ⟨t',t₁',t₂',t₃',t₄'⟩ := hm.ex
  set t : ℕ → ℤ := fun l => if l < h.L then t' l else 0 with ht
  have tz : ∀ l, h.L ≤ l → t l = 0 := fun l hl => if_neg (by omega)
  have te : ∀ l ∈ range h.L, t l = t' l := fun l hl => if_pos (mem_range.mp hl)
  have t₁ : ∀ l, t l ≠ 0 → l < h.L ∧ Rb h M l := fun l hl => by
    simp only [ht] at hl
    split_ifs at hl with hh
    · exact ⟨hh,t₁' l hl⟩
    · exact absurd rfl hl
  have t₂ : (p:ℤ)-(q:ℤ) = enc h.K h.L t := t₂'.trans (sum_congr rfl fun l hl => by rw [te l hl])
  have t₃ : norm1 h.L t ≤ m := le_trans (le_of_eq (sum_congr rfl fun l hl => by rw [te l hl])) t₃'
  have t₄ : ∀ i, |x i*y i*2^(2*h.s)-pair h.L (lane h M (sig n i)) t| ≤ r := fun i => by
    have := t₄' i
    have e : pair h.L (lane h M (sig n i)) t = pair h.L (lane h M (sig n i)) t' := sum_congr rfl fun l hl => by rw [te l hl]
    rw [e]
    simpa [sg] using this
  set C := cof h n d with hC
  have hE := hf.E_pos
  refine ⟨fun l => u l+conv h.E C t l,?_,?_,?_,?_⟩
  · intro l hl hle
    by_cases hu : u l = 0
    · beta_reduce at hl
      rw [hu,zero_add] at hl
      obtain ⟨e,he,hne⟩ := exists_ne_zero_of_sum_ne_zero hl
      have he' := mem_range.mp he
      split_ifs at hne with hj
      · have ht' : t (l-(h.E-1-e)) ≠ 0 := right_ne_zero_of_mul hne
        obtain ⟨k₁,k₂⟩ := t₁ _ ht'
        -- same block
        have h₁ := Nat.div_add_mod l h.E
        rw [hle] at h₁
        have h₂ : l-(h.E-1-e) = h.E*(l/h.E)+e := by omega
        rw [h₂] at k₁ k₂
        have k₃ : l/h.E < 1+h.nb+h.nc := by
          have : h.E*(l/h.E) < h.E*(1+h.nb+h.nc) := by rw [←hf.L]; omega
          exact lt_of_mul_lt_mul_left this (Nat.zero_le _)
        have k₄ : h.E*(l/h.E)+h.E ≤ h.L := by
          rw [hf.L,←Nat.mul_succ]; exact Nat.mul_le_mul_left _ k₃
        refine ⟨by omega,fun a₁ a₂ => ?_⟩
        have b₁ : 1 ≤ l/h.E := (Nat.le_div_iff_mul_le hE).mpr (by omega)
        have b₂ : l/h.E < 1+h.nb := Nat.div_lt_of_lt_mul a₂
        have := k₂ (by nlinarith) (by
          have : h.E*(l/h.E)+h.E ≤ h.E*(1+h.nb) := by rw [←Nat.mul_succ]; exact Nat.mul_le_mul_left _ b₂
          omega)
        rwa [(dm he').1] at this
      · exact absurd (mul_zero _) hne
    · exact u₁ l hu hle
  · have h₁ : (((p*∑ e ∈ range h.E, C e*2^(h.K*(h.E-1-e)):ℕ)):ℤ)-((q*∑ e ∈ range h.E, C e*2^(h.K*(h.E-1-e)):ℕ):ℤ) = enc h.K (h.L+h.E) (conv h.E C t) := by
      push_cast
      rw [←sub_mul,t₂]
      have := conv_sum (R:=ℤ) (E:=h.E) (L:=h.L) C (fun l => (2^h.K)^l) tz
      simp only [Int.cast_id] at this
      unfold enc
      rw [this,sum_mul]
      refine sum_congr rfl fun l _ => ?_
      rw [mul_assoc,mul_sum]
      congr 1
      refine sum_congr rfl fun e _ => ?_
      rw [pow_add,pow_mul]; ring
    show (((p0+p*∑ e ∈ range h.E, C e*2^(h.K*(h.E-1-e)):ℕ)):ℤ)-((n0+q*∑ e ∈ range h.E, C e*2^(h.K*(h.E-1-e)):ℕ):ℤ) = _
    have h₂ : enc h.K (h.L+h.E) (fun l => u l+conv h.E C t l) = enc h.K (h.L+h.E) u+enc h.K (h.L+h.E) (conv h.E C t) := by
      unfold enc; rw [←sum_add_distrib]; exact sum_congr rfl fun l _ => by ring
    rw [h₂,←u₂,←h₁]; push_cast; ring
  · show _ ≤ ((m0+m*∑ e ∈ range h.E, C e:ℕ):ℤ)
    have h₁ := conv_norm (E:=h.E) (L:=h.L) C tz
    have h₂ : norm1 (h.L+h.E) (fun l => u l+conv h.E C t l) ≤ norm1 (h.L+h.E) u+norm1 (h.L+h.E) (conv h.E C t) := by
      unfold norm1; rw [←sum_add_distrib]; exact sum_le_sum fun l _ => abs_add_le _ _
    have h₃ := mul_le_mul_of_nonneg_right t₃ (Int.natCast_nonneg (∑ e ∈ range h.E, C e))
    have h₄ : ((m0+m*∑ e ∈ range h.E, C e:ℕ):ℤ) = (m0:ℤ)+m*((∑ e ∈ range h.E, C e:ℕ):ℤ) := by push_cast; ring
    rw [h₄]; linarith
  · show _ ≤ ((r0+(((r*(n <<< h.F))/d+1)+m):ℕ):ℝ)
    have e₁ : pair (h.L+h.E) (phi1 h M) (fun l => u l+conv h.E C t l) = pair (h.L+h.E) (phi1 h M) u+∑ l ∈ range h.L, (t l:ℝ)*((C (l%h.E):ℝ)*gam h.nb M (l/h.E)) := by
      have := conv_sum (R:=ℝ) (E:=h.E) (L:=h.L) C (phi1 h M) tz
      simp only [phi_conv hf] at this
      rw [←this]
      unfold pair
      rw [←sum_add_distrib]
      exact sum_congr rfl fun l _ => by push_cast; ring
    rw [e₁]
    set c : ℝ := 2^h.F/d with hc
    have hd' : (0:ℝ) < d := by exact_mod_cast hd
    have hc0 : 0 ≤ c := by positivity
    have e₂ : ∑ i : Fin n, pair h.L (lane h M (sig n i)) t = ∑ l ∈ range h.L, (t l:ℝ)*((∑ i : Fin n, sig n i^(l%h.E))*gam h.nb M (l/h.E)) := by
      unfold pair lane
      rw [sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [←mul_sum,←sum_mul]
    have s₁ : |(∑ i, x i*y i)*2^(2*h.s)-∑ i : Fin n, pair h.L (lane h M (sig n i)) t| ≤ n*r := by
      rw [sum_mul,←sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => t₄ i).trans (by simp))
    have s₂ : |∑ l ∈ range h.L, (t l:ℝ)*((∑ i : Fin n, sig n i^(l%h.E))*gam h.nb M (l/h.E))*c-∑ l ∈ range h.L, (t l:ℝ)*((C (l%h.E):ℝ)*gam h.nb M (l/h.E))| ≤ m := by
      rw [←sum_sub_distrib]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h₁ : ((norm1 h.L t:ℤ):ℝ) ≤ m := by exact_mod_cast t₃
      refine le_trans ?_ h₁
      unfold norm1
      push_cast
      refine sum_le_sum fun l _ => ?_
      have h₂ := cof_near (h:=h) hn hd (l%h.E)
      have h₃ := gam_le h.nb M (l/h.E)
      have e₃ : (t l:ℝ)*((∑ i : Fin n, sig n i^(l%h.E))*gam h.nb M (l/h.E))*c-(t l:ℝ)*((C (l%h.E):ℝ)*gam h.nb M (l/h.E)) =
        (t l:ℝ)*(((∑ i : Fin n, sig n i^(l%h.E))*c-(C (l%h.E):ℝ))*gam h.nb M (l/h.E)) := by ring
      rw [e₃,abs_mul,abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (mul_le_one₀ h₂ (abs_nonneg _) h₃)
    have s₃ : (n:ℝ)*r*c ≤ (((r*(n <<< h.F))/d:ℕ):ℝ)+1 := by
      refine le_trans (le_of_eq ?_) (div_up (r*(n <<< h.F)) d hd)
      rw [Nat.shiftLeft_eq,hc]; push_cast; ring
    have e₄ : (z+(∑ i, x i*y i)/d)*2^(2*h.s+h.F)-(pair (h.L+h.E) (phi1 h M) u+∑ l ∈ range h.L, (t l:ℝ)*((C (l%h.E):ℝ)*gam h.nb M (l/h.E))) =
        (z*2^(2*h.s+h.F)-pair (h.L+h.E) (phi1 h M) u)+((∑ i, x i*y i)*2^(2*h.s)-∑ i : Fin n, pair h.L (lane h M (sig n i)) t)*c+
        (∑ l ∈ range h.L, (t l:ℝ)*((∑ i : Fin n, sig n i^(l%h.E))*gam h.nb M (l/h.E))*c-∑ l ∈ range h.L, (t l:ℝ)*((C (l%h.E):ℝ)*gam h.nb M (l/h.E))) := by
      rw [e₂,sub_mul,sum_mul (range h.L),pow_add,hc]; ring
    rw [e₄]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_mul _ c,abs_of_nonneg hc0]
    have := mul_le_mul_of_nonneg_right s₁ hc0
    push_cast at s₃ ⊢
    linarith
end W21

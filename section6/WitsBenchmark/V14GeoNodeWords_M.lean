/- Part of the Lean 4.36 version of the v14 development. -/
module
public import WitsBenchmark.V14GeoPackedSource_T

@[expose] public section

/-! ### V14GeoNodeWords -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

def signBit : ℕ := 2^127
def bits (n : ℕ) := stripe (fun _ => 1) n
def ones : ℕ := bits 81
def gate : ℕ := signBit*ones

def ValidNodes (w : ℕ) := w < blockBase^81 ∧ w &&& gate = 0
def inverted (w : ℕ) := signBit*ones-w
def admitsNodes (w h : ℕ) := (inverted w + h) &&& gate = gate

theorem stripe_same (c n : ℕ) : stripe (fun _ => c) n = c*bits n := by
  rw [bits,← stripe_times]
  simp

theorem unpack_word (w n : ℕ) : stripe (wordAt w) n = w % blockBase^n := by
  induction n with
  | zero => simp [stripe,Nat.mod_one]
  | succ n ih =>
    rw [stripe,ih,pow_succ,Nat.mod_mul,word_eq,Nat.shiftLeft_eq,
      mul_comm (_ % blockBase),blockBase,pow_mul]

theorem sign_bit (w i : ℕ) :
    w.testBit (128*i+127) = (wordAt w i).testBit 127 := by
  rw [wordAt,blockBase,Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]
  simp

theorem gate_bit (hi : i < 81) : gate.testBit (128*i+127) = true := by
  rw [sign_bit,gate,ones,← stripe_same,stripe_read _ (fun _ _ => by decide) hi]
  exact Nat.testBit_two_pow_self

theorem node_bound (hw : ValidNodes k) (hi : i < 81) : wordAt k i < signBit := by
  have he := congrArg (fun n : ℕ => n.testBit (128*i+127)) hw.2
  try dsimp only at he
  rw [Nat.testBit_and,gate_bit hi,Bool.and_true,sign_bit,Nat.zero_testBit,
    Nat.testBit_eq_decide_div_mod_eq,decide_eq_false_iff_not] at he
  have ht : wordAt k i < blockBase := Nat.mod_lt _ blockBase_pos
  change wordAt k i / 170141183460469231731687303715884105728 % 2 ≠ 1 at he
  change wordAt k i < 340282366920938463463374607431768211456 at ht
  change wordAt k i < 170141183460469231731687303715884105728
  omega

theorem inverted_eq (hw : ValidNodes k) :
    inverted k = stripe (fun n => signBit-wordAt k n) 81 := by
  have he : stripe (fun n => signBit-wordAt k n) 81 + stripe (wordAt k) 81 =
      signBit*ones := by
    rw [← stripe_plus,ones,← stripe_same,stripe_sum,stripe_sum]
    exact Finset.sum_congr rfl (fun j hj =>
      congrArg (fun m => m*blockBase^j) (Nat.sub_add_cancel
        (Nat.le_of_lt (node_bound hw (Finset.mem_range.mp hj)))))
  rw [unpack_word,Nat.mod_eq_of_lt hw.1] at he
  rw [inverted,← he,Nat.add_sub_cancel]

theorem check_nodes (hw : ValidNodes k) {F : ℕ → ℕ} (hF : ∀ n < 81, F n < signBit)
    (h : admitsNodes k (stripe F 81)) (hi : i < 81) : wordAt k i ≤ F i := by
  have he := congrArg (fun n : ℕ => n.testBit (128*i+127)) h
  try dsimp only at he
  have hb (n : ℕ) (hn : n ∈ Finset.range 81) :
      signBit-wordAt k n + F n < blockBase := by
    refine lt_of_lt_of_le (Nat.add_lt_add_of_le_of_lt (Nat.sub_le _ _) (hF _ (Finset.mem_range.mp hn))) ?_
    decide
  rw [Nat.testBit_and,gate_bit hi,Bool.and_true,sign_bit,inverted_eq hw,
    ← stripe_plus,stripe_read _ hb hi] at he
  have h1 := node_bound hw hi
  have h2 : signBit ≤ signBit-wordAt k i+F i := by
    by_contra! hc
    rw [Nat.testBit_lt_two_pow hc] at he
    contradiction
  omega

end Wits.Gaussian.V14.Geo
end
end

/-! ### V14GeoScaledA -/
section
open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped NNReal
noncomputable section
namespace Wits.Gaussian.V14.Geo
open Parameters Local Local.Low TableBound Real Central
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
variable {x y z l u a b q r v t d e : ℝ} {p : Parameters}
variable {i j k n m : ℕ}

theorem width_charge (hp : p.σ=5) (hQ : TailOK) (hi : i ≤ j) (hj : j ≤ 624)
    (hx : (prec:ℝ)*bell x ≤ (k:ℝ)) :
    (prec:ℝ)^2*((tail p ((i:ℝ)/40)-tail p ((j:ℝ)/40))*bell x) ∈
      Icc (0:ℝ) ((width40 i j*k:ℕ):ℝ) := by
  have hm := width_real hp hQ hi hj
  have h0 : 0 ≤ (prec:ℝ)*bell x := mul_nonneg precision_pos.le (Packet.phi_pos 0 x).le
  rw [sq,mul_mul_mul_comm,Nat.cast_mul]
  exact ⟨mul_nonneg hm.1 h0,mul_le_mul hm.2 hx h0 (by positivity)⟩

theorem shift_charge (hp : p.σ=5) (hQ : TailOK) (hi : i ≤ 113) (hj : j ≤ 167)
    (n k : ℕ) :
    let A := ((i:ℝ)+1)/10
    let Q := ((j:ℝ)+1)/40
    (prec:ℝ)^2*((tail p (A+knot Q k)-tail p (A+knot Q (k+1)))*
      bell (obs n-gamma (knot Q (k+1)))) ∈ Icc (0:ℝ) (shiftFee i j k n:ℝ) := by
  have hl : s40 i j k ≤ s40 i j (k+1) := by unfold s40 q40;omega
  have ht := width_charge hp hQ hl (s40_cap hi hj _) (band_up
    (show q40 j (k+1) ≤ 168 by unfold q40;omega) n)
  rw [s40_eq,s40_eq,q40_eq] at ht
  exact ht

def numerator (p : Parameters) (A Q y : ℝ) :=
  150*bell (y+5.59) + (tail p (A-4.1)-tail p A)*bell y +
    ∑ i ∈ Finset.range 42, (tail p (A+knot Q i)-tail p (A+knot Q (i+1)))*
      bell (y-gamma (knot Q (i+1)))

theorem scaled_charge (hp : p.σ=5) (hQ : TailOK) (hi : 40 ≤ i) (hi' : i ≤ 113)
    (hj : j ≤ 167) (n : ℕ) :
    (prec:ℝ)^2*numerator p (((i:ℝ)+1)/10) (((j:ℝ)+1)/40) (obs n) ∈
      Icc (0:ℝ) (fullFee i j n:ℝ) := by
  have hw := width_charge hp hQ (Nat.sub_le (a40 i) 164)
    (by unfold a40;omega : a40 i ≤ 624) (zero_up n)
  rw [prev40_eq hi,a40_eq] at hw
  have ho : (prec:ℝ)^2*(150*bell (obs n+5.59)) ≤ ((150*prec*oldPrice n:ℕ):ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (old_up n) precision_pos.le]
  rw [numerator,mul_add,mul_add,Finset.mul_sum,fullFee,Nat.cast_add,Nat.cast_add,Nat.cast_sum]
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg (by norm_num)
      (Packet.phi_pos 0 _).le)) hw.1) (Finset.sum_nonneg fun _ _ => (shift_charge hp hQ hi' hj n _).1)
  exact add_le_add (add_le_add ho hw.2) (Finset.sum_le_sum fun _ _ =>
    (shift_charge hp hQ hi' hj n _).2)

theorem scaled_envelope (hp : p.σ=5) (hQ : TailOK) (hi : 40 ≤ i) (hi' : i ≤ 113)
    (hj : j ≤ 167) (n : ℕ) :
    let A := ((i:ℝ)+1)/10
    let Q := ((j:ℝ)+1)/40
    let U := envelope p A Q (obs n)
    0 ≤ U ∧ ((qLower40 (r40 i j):ℝ)*prec)*U ≤ (fullFee i j n:ℝ) := by
  let A := ((i:ℝ)+1)/10
  let Q := ((j:ℝ)+1)/40
  let U := envelope p A Q (obs n)
  have ht := scaled_charge hp hQ hi hi' hj n
  have hr := (source_box hp hQ (cap40 hi' hj)).1
  rw [r40_eq] at hr
  have he : U*tail p (A+Q) = numerator p A Q (obs n) := div_mul_cancel₀ _ (tpos p _).ne'
  have hu : 0 ≤ U := by
    apply nonneg_of_mul_nonneg_left _ (tpos p (A+Q))
    rw [he]
    exact nonneg_of_mul_nonneg_right ht.1 (pow_pos precision_pos 2)
  refine ⟨hu,?_⟩
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr precision_pos.le) hu) ?_
  change (prec:ℝ)*tail p (A+Q)*prec*U ≤ _
  rw [show (prec:ℝ)*tail p (A+Q)*prec*U = (prec:ℝ)^2*(U*tail p (A+Q)) by ring,he]
  exact ht.2

end Wits.Gaussian.V14.Geo
end
end

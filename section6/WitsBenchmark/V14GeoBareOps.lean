/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import WitsBenchmark.V14GeoBareBase

@[expose] public section

namespace Wits.Gaussian.V14.Geo.Bare
set_option maxHeartbeats 14000000
set_option maxRecDepth 6500

theorem inspect_spec (test : Nat → Bool) {n i : Nat}
    (h : inspectAll test n = true) (hi : i < n) : test i = true := by
  induction n with
  | zero => exact False.elim (Nat.not_lt_zero _ hi)
  | succ n ih =>
    rw [inspectAll,Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h1
    · exact h.1
    exact ih h.2 h1

theorem add_checks {p : Nat → Bool} {n m : Nat}
    (h : ∀ i < n, p i = true) (t : inspectAll (fun i => p (n+i)) m = true) :
    ∀ i < n+m, p i = true := by
  intro i hi
  rcases Nat.lt_or_ge i n with h1|h1
  · exact h _ h1
  have hx : i-n < m := by omega
  have hh := inspect_spec _ t hx
  rw [Nat.add_sub_of_le h1] at hh
  exact hh

def joined {R : Type} (n : Nat) (f g : Nat → R) (i : Nat) := if i < n then f i else g (i-n)
def certified {R : Type} (u : R → Bool) (f : Nat → R) (n : Nat) := ∀ i < n, u (f i) = true
variable {R : Type} {f g : Nat → R} {u : R → Bool} {n m : Nat}
theorem certify_join (hf : certified u f n) (hg : certified u g m) :
    certified u (joined n f g) (n+m) := by
  intro i hi
  rw [joined]
  split
  · exact hf _ (by assumption)
  exact hg _ (by omega)

theorem certify_block (h : inspectAll (fun i => u (f i)) n = true) : certified u f n :=
  fun _ hi => inspect_spec _ h hi

theorem certify_loop (h : certified u f n) (hn : 0 < n) :
    ∀ i, u (f (i%n)) = true :=
  fun i => h _ (Nat.mod_lt i hn)

def Matches (r : Nat → Nat) := ∀ i < 945, r i = smallDens i

def lane (v : Nat → Nat) (n q : Nat) := serial (fun j => v (n+j)) q

theorem serial_add (v : Nat → Nat) (n m : Nat) :
    serial v (n+m) = serial v n + lane v n m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Nat.add_succ,serial,ih,Nat.add_assoc]
    rfl

theorem merge_lane {f : Nat → Nat} {u v q : Nat}
    (h : serial f n = u) (h' : lane f n m = v) (he : u+v=q) : serial f (n+m)=q := by
  rw [serial_add,h,h',he]

theorem finish_lane {q W B i : Nat} (h : serial (parts W B) 100 = q)
    (he : q+200*10^46 ≤ sample i*10^46) : signedCheck W B i = true := by
  rw [signedCheck,decide_eq_true_eq,passTotal,h]
  exact he

end Wits.Gaussian.V14.Geo.Bare

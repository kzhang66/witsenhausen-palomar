/- Toolchain port of an existing v14 module; statements unchanged. -/
module
public import Init

@[expose] public section

namespace Wits.Gaussian.V14.Saving.Hard

def inspectAll (test : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => test n && inspectAll test n

theorem inspect_spec {n i : Nat} (test : Nat → Bool) (h : inspectAll test n = true) (hi : i < n) :
    test i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [inspectAll,Bool.and_eq_true] at h
    by_cases hm : i=n
    · exact hm.symm ▸ h.1
    exact ih h.2 (by omega)

def I (u : Nat) := u >>> 57
def J (u : Nat) := (u >>> 49) % 256
def D (u : Nat) := (u >>> 42) % 128
def V (u : Nat) := (u >>> 37) % 32
def R (u : Nat) := (u >>> 22) % 32768
def G (u : Nat) := u % 131072
def key (u : Nat) := u >>> 37

def Good (u : Nat) : Prop :=
  11 ≤ I u ∧ I u ≤ 73 ∧ 115 ≤ J u ∧ J u ≤ 142 ∧
  102 ≤ D u ∧ D u ≤ 123 ∧ 22 ≤ V u ∧ V u ≤ 24 ∧
  R u = 8000 + 200 * I u + 50 * J u ∧
  G u = 500 * (J u + D u) - min 3500 (21 * (J u + 1)) ∧
  16150 ≤ R u ∧ R u ≤ 29700 ∧ 107543 ≤ G u ∧ G u ≤ 125186

instance (u : Nat) : Decidable (Good u) := by unfold Good;infer_instance

def Checked (f : Nat → Nat) (n : Nat) :=
  ∀ i < n, Good (f i) ∧ (i = 0 ∨ key (f (i-1)) < key (f i))

def test (f : Nat → Nat) (i : Nat) :=
  decide (Good (f i) ∧ (i = 0 ∨ key (f (i-1)) < key (f i)))

theorem grow {f : Nat → Nat} {m n : Nat} (h : Checked f m)
    (h' : inspectAll (fun i => test f (m+i)) n = true) : Checked f (m+n) := by
  intro i hi
  by_cases hk : i < m
  · exact h i hk
  have hh := inspect_spec _ h' (show i-m < n by omega)
  simp only [Nat.add_sub_of_le (Nat.le_of_not_lt hk),test,decide_eq_true_eq] at hh
  exact hh

end Wits.Gaussian.V14.Saving.Hard

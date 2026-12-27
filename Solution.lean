module
public import Std
@[expose] public section

/-!
# Right Fox columns and propagation of rank bounds

The vector theorem isolates the additive identities used by a Fox column.
The tree theorem is over natural numbers. Its hypotheses concern the
unnormalized dimensions at each local reduction, as specified in the paper.
-/

namespace FoxRanks

section Words
variable {S V : Type} [DecidableEq S]

/-- Place a vector in one coordinate of a block column. -/
def atSlot (z : V) (s : S) (v : V) : S → V :=
  fun i => if i = s then v else z

/-- True denotes a generator and false denotes its inverse. -/
def act (A B : S → V → V) : List (S × Bool) → V → V
  | [], v => v
  | (s, true) :: w, v => A s (act A B w v)
  | (s, false) :: w, v => B s (act A B w v)

/-- Apply the right Fox column to v. A negative occurrence includes its own
inverse in the suffix and contributes with negative sign. -/
def column (z : V) (add : V → V → V) (neg : V → V)
    (A B : S → V → V) : List (S × Bool) → V → S → V
  | [], _ => fun _ => z
  | (s, true) :: w, v => fun i =>
      add (atSlot z s (act A B w v) i) (column z add neg A B w v i)
  | (s, false) :: w, v => fun i =>
      add (neg (atSlot z s (B s (act A B w v)) i)) (column z add neg A B w v i)

/-- Applying the generator-difference row to one Fox column telescopes.
Only the stated additive identities and right inverses are required. -/
theorem fox (z : V) (add sub : V → V → V) (neg : V → V)
    (A B : S → V → V) (X : (S → V) → V)
    (inv : ∀ s v, A s (B s v) = v)
    (cancel : ∀ a b c, add (sub a b) (sub b c) = sub a c)
    (flip : ∀ a b, neg (sub a b) = sub b a)
    (self : ∀ a, sub a a = z)
    (xz : X (fun _ => z) = z)
    (xa : ∀ u v, X (fun i => add (u i) (v i)) = add (X u) (X v))
    (xn : ∀ u, X (fun i => neg (u i)) = neg (X u))
    (xs : ∀ s v, X (atSlot z s v) = sub (A s v) v)
    (w : List (S × Bool)) (v : V) :
    X (column z add neg A B w v) = sub (act A B w v) v := by
  induction w with
  | nil => simp only [column, act, xz, self]
  | cons a w ih =>
    obtain ⟨s, sign⟩ := a
    cases sign
    · rw [column, act, xa, xn, xs, inv, flip, ih, cancel]
    · rw [column, act, xa, xs, ih, cancel]

end Words

/-- Local certificates for Fox cokernel z, total relator rank a and cost t.
The parameter K bounds terminal widths and prime constants and dominates
twice the characteristic-two constant. F and R bound perturbation costs. -/
inductive Tree (m K F R : Nat) : Nat → Nat → Nat → Prop where
  | small {z a d u : Nat} (width : d ≤ K) (cap : z ≤ m*d)
      (exact : a = 0 → u = 0) (upper : z ≤ m*u) : Tree m K F R z a 0
  | prime {z a u : Nat} (gap : u ≤ K*a) (upper : z ≤ m*u) :
      Tree m K F R z a 0
  | orbit {z a k n c p : Nat} (many : 2 ≤ n) (cap : z ≤ m*(k*n))
      (perm : n-1 ≤ c*p) (cycles : k*p ≤ a) (primeTwo : 2*c ≤ K) :
      Tree m K F R z a 0
  | split {z a z₁ z₂ a₁ a₂ t₁ t₂ : Nat}
      (cz : z ≤ z₁+z₂) (ca : a₁+a₂ ≤ a)
      (left : Tree m K F R z₁ a₁ t₁) (right : Tree m K F R z₂ a₂ t₂) :
      Tree m K F R z a (t₁+t₂)
  | reduce {z a z' a' t : Nat} (cz : z ≤ z') (ca : a' ≤ a)
      (child : Tree m K F R z' a' t) : Tree m K F R z a t
  | change {z a z' a' t r : Nat} (cz : z ≤ z'+F*r) (ca : a' ≤ a+R*r)
      (child : Tree m K F R z' a' t) : Tree m K F R z a (t+r)

variable {m K F R z a t : Nat}

/-- The same coefficient works at every depth, including paid changes. -/
theorem propagate (tree : Tree m K F R z a t) :
    z ≤ m*K*a + (F + m*K*R)*t := by
  induction tree with
  | @small z a d u width cap exact upper =>
    by_cases h : a = 0
    · have := exact h
      subst u
      simp at upper
      omega
    · have ha : 1 ≤ a := by omega
      have h₁ := Nat.mul_le_mul_left m width
      have h₂ := Nat.mul_le_mul_left (m*K) ha
      simp only [Nat.mul_one] at h₂
      omega
  | @prime z a u gap upper =>
    have := Nat.mul_le_mul_left m gap
    rw [← Nat.mul_assoc] at this
    omega
  | @orbit z a k n c p many cap perm cycles primeTwo =>
    have hh : n ≤ 2*(c*p) := by omega
    have hd : k*n ≤ K*a := calc
      k*n ≤ k*(2*(c*p)) := Nat.mul_le_mul_left _ hh
      _ = (2*c)*(k*p) := by ac_rfl
      _ ≤ K*a := Nat.mul_le_mul primeTwo cycles
    have := Nat.mul_le_mul_left m hd
    rw [← Nat.mul_assoc m K a] at this
    omega
  | split cz ca _ _ ih₁ ih₂ =>
    have := Nat.mul_le_mul_left (m*K) ca
    rw [Nat.mul_add] at this
    rw [Nat.mul_add (F + m*K*R)]
    omega
  | reduce cz ca _ ih =>
    have := Nat.mul_le_mul_left (m*K) ca
    omega
  | @change z a z' a' t r cz ca _ ih =>
    have h := Nat.mul_le_mul_left (m*K) ca
    rw [Nat.mul_add, ← Nat.mul_assoc] at h
    rw [Nat.mul_add (F + m*K*R), Nat.add_mul F _ r]
    omega

/-- Use the comparison between moved dimension and cokernel only at the root. -/
theorem descent {u : Nat} (tree : Tree m K F R z a t) (lower : u ≤ a + z) :
    u ≤ (1 + m*K)*a + (F + m*K*R)*t := by
  have := propagate tree
  rw [Nat.add_mul, Nat.one_mul]
  omega

/-- A positive-cokernel witness at threshold b*a ≤ h*z survives on one
side of a binary flag. No division or strict preference in a tie is needed. -/
theorem select {z₁ z₂ a₁ a₂ b h : Nat}
    (pos : 0 < z) (ratio : b*a ≤ h*z)
    (cz : z ≤ z₁+z₂) (ca : a₁+a₂ ≤ a) :
    (0 < z₁ ∧ b*a₁ ≤ h*z₁) ∨ (0 < z₂ ∧ b*a₂ ≤ h*z₂) := by
  have hx := Nat.mul_le_mul_left h cz
  have hy := Nat.mul_le_mul_left b ca
  rw [Nat.mul_add] at hx hy
  by_cases e : z₁ = 0
  · subst z₁
    simp only [Nat.mul_zero] at hx
    omega
  by_cases e' : z₂ = 0
  · subst z₂
    simp only [Nat.mul_zero] at hx
    omega
  omega

end FoxRanks

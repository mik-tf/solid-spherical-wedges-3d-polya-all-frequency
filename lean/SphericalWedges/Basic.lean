/-!
Zero-Mathlib ordered-field prelude, exact rational floor helpers (`Rat.floor`),
and finite summation helpers for `SphericalWedges`.
-/
namespace SphericalWedges
open Lean.Grind

class OF (R : Type) extends Field R, LE R, LT R, Std.IsLinearOrder R, OrderedRing R,
  Std.LawfulOrderLT R

instance : OF Rat where

instance (R : Type) [OF R] : NatCast R := Lean.Grind.Semiring.natCast

section
variable {R : Type} [OF R]

theorem sq_nonneg (x : R) : 0 ≤ x * x := by
  by_cases hx : 0 ≤ x
  · exact Lean.Grind.OrderedRing.mul_nonneg hx hx
  · have hnx : 0 ≤ -x := by grind
    have h := Lean.Grind.OrderedRing.mul_nonneg hnx hnx
    grind

theorem mul_nonneg {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b :=
  Lean.Grind.OrderedRing.mul_nonneg ha hb

theorem le_of_sq_le_sq {u v : R} (_hu : 0 ≤ u) (hv : 0 ≤ v) (hsq : u * u ≤ v * v) : u ≤ v := by
  by_cases huv : u ≤ v
  · exact huv
  · have hvu : v < u := by grind
    have hprod : 0 < (u - v) * (u + v) := by
      have h0 := Lean.Grind.OrderedRing.mul_nonneg (show 0 ≤ u - v by grind) (show 0 ≤ u + v by grind)
      by_cases hz : (u - v) * (u + v) = 0
      · have : u - v = 0 ∨ u + v = 0 := by grind
        grind
      · grind
    have : v * v < u * u := by grind
    grind

theorem le_of_cube_le_cube {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcube : u * u * u ≤ v * v * v) : u ≤ v := by
  by_cases huv : u ≤ v
  · exact huv
  · have hvu : v < u := by grind
    have hlt : 0 < u - v := by grind
    have huu : 0 < u * u := by
      by_cases hz : u * u = 0
      · have : u = 0 := by grind
        grind
      · have := sq_nonneg u
        grind
    have huv0 : 0 ≤ u * v := mul_nonneg hu hv
    have hvv0 : 0 ≤ v * v := sq_nonneg v
    have hsum_pos : 0 < u * u + u * v + v * v := by
      have : 0 ≤ u * v + v * v := by grind
      grind
    have hprod : 0 < (u - v) * (u * u + u * v + v * v) := by
      have h0 := mul_nonneg (by grind : 0 ≤ u - v) (by grind : 0 ≤ u * u + u * v + v * v)
      by_cases hz : (u - v) * (u * u + u * v + v * v) = 0
      · have : u - v = 0 ∨ u * u + u * v + v * v = 0 := by grind
        grind
      · grind
    have hdiff : (u - v) * (u * u + u * v + v * v) = u * u * u - v * v * v := by grind
    grind

theorem lt_of_cube_lt_cube {u v : R} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hcube : u * u * u < v * v * v) : u < v := by
  by_cases huv : u < v
  · exact huv
  · have hvu : v ≤ u := by grind
    have h1 : v * v ≤ u * u := by
      have := mul_nonneg (by grind : 0 ≤ u - v) (by grind : 0 ≤ u + v)
      grind
    have h2 : v * v * v ≤ u * u * u := by
      have h3 : 0 ≤ (u * u - v * v) * v := mul_nonneg (by grind) hv
      have h4 : 0 ≤ u * u * (u - v) := mul_nonneg (sq_nonneg u) (by grind)
      grind
    grind

end

/-! ### Exact rational floor helpers -/

def ratFloor (q : Rat) : Int := q.floor

theorem ratFloor_le (q : Rat) : (ratFloor q : Rat) ≤ q :=
  Rat.floor_le q

theorem lt_ratFloor_add_one (q : Rat) : q < (ratFloor q : Rat) + 1 := by
  have h := Rat.lt_floor_add_one q
  dsimp [ratFloor]
  push_cast at h
  exact h

theorem ratFloor_nonneg {q : Rat} (hq : 0 ≤ q) : 0 ≤ ratFloor q := by
  have hlt : ((-1 : Int) : Rat) < (ratFloor q : Rat) := by
    have h := lt_ratFloor_add_one q
    have h1 : ((-1 : Int) : Rat) = -1 := by decide
    rw [h1]
    grind
  have hltI : (-1 : Int) < ratFloor q := by exact_mod_cast hlt
  omega

/-! ### Finite summation helpers -/

def sumToRat (f : Nat → Rat) : Nat → Rat
  | 0 => 0
  | n + 1 => sumToRat f n + f n

theorem sumToRat_congr {f g : Nat → Rat} (n : Nat) (h : ∀ k, k < n → f k = g k) :
    sumToRat f n = sumToRat g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumToRat]
    rw [ih (fun k hk => h k (by omega)), h n (by omega)]

theorem sumToRat_add (f g : Nat → Rat) (n : Nat) :
    sumToRat (fun k => f k + g k) n = sumToRat f n + sumToRat g n := by
  induction n with
  | zero => simp [sumToRat]; grind
  | succ n ih =>
    simp only [sumToRat, ih]
    grind

theorem sumToRat_sub (f g : Nat → Rat) (n : Nat) :
    sumToRat (fun k => f k - g k) n = sumToRat f n - sumToRat g n := by
  induction n with
  | zero => simp [sumToRat]; grind
  | succ n ih =>
    simp only [sumToRat, ih]
    grind

theorem sumToRat_scale (c : Rat) (f : Nat → Rat) (n : Nat) :
    sumToRat (fun k => c * f k) n = c * sumToRat f n := by
  induction n with
  | zero => simp [sumToRat]
  | succ n ih =>
    simp only [sumToRat, ih]
    grind

theorem sumToRat_le {f g : Nat → Rat} (n : Nat) (h : ∀ k, k < n → f k ≤ g k) :
    sumToRat f n ≤ sumToRat g n := by
  induction n with
  | zero => simp [sumToRat]
  | succ n ih =>
    simp only [sumToRat]
    have h1 := ih (fun k hk => h k (by omega))
    have h2 := h n (by omega)
    grind

theorem sumToRat_telescope (f : Nat → Rat) (n : Nat) :
    sumToRat (fun k => f (k + 1) - f k) n = f n - f 0 := by
  induction n with
  | zero => simp [sumToRat]; grind
  | succ n ih =>
    simp only [sumToRat, ih]
    grind

def sumToNat (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => sumToNat f n + f n

theorem sumToNat_cast (f : Nat → Nat) (n : Nat) :
    (sumToNat f n : Rat) = sumToRat (fun k => (f k : Rat)) n := by
  induction n with
  | zero => simp [sumToNat, sumToRat]
  | succ n ih =>
    simp only [sumToNat, sumToRat]
    push_cast
    rw [ih]

theorem sumToNat_add (f g : Nat → Nat) (n : Nat) :
    sumToNat (fun k => f k + g k) n = sumToNat f n + sumToNat g n := by
  induction n with
  | zero => simp [sumToNat]
  | succ n ih =>
    simp only [sumToNat]
    omega

end SphericalWedges

module

public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic

@[expose] public section

/-!
# Alemetria: two intervals for optimal ordered search
A.V.Blinkova, RUDN University. Statement-only Challenge; the proof is supplied in the separate Solution module.
Reference: Cicalese and Rossi, TCS 809 (2020), 339–356, DOI 10.1016/j.tcs.2019.12.028.
-/

namespace RU8

/-- Ordered universe of all m-bit values, from 0 to 2^m−1. -/
abbrev Universe (m : ℕ) := Fin (2 ^ m)

/-- Nonempty union of at most k ordinary closed intervals of the original line.
The witnesses are ordered and their interiors do not overlap. Adjacent intervals may
touch. A negative response does not itself need an interval-union representation. -/
structure Question (m k : ℕ) where
  points : Finset (Universe m)
  nonempty : points.Nonempty
  intervals : List (Universe m × Universe m)
  length_le : intervals.length ≤ k
  proper : ∀ p ∈ intervals, p.1 ≤ p.2
  ordered : intervals.Pairwise (fun p q => p.2 ≤ q.1)
  covers : ∀ x : Universe m, x ∈ points ↔ ∃ p ∈ intervals, p.1 ≤ x ∧ x ≤ p.2

/-- None is eliminated; some 0 is alive with no remaining permissible lies. -/
abbrev State (m : ℕ) := Universe m → Option ℕ

/-- Charge one erroneous answer; eliminate a value if its remaining budget is exhausted. -/
def decBudget : Option ℕ → Option ℕ
  | none => none
  | some 0 => none
  | some (j+1) => some j

/-- Update each value using whether it agrees with the actual yes/no answer. -/
def step {m k : ℕ} (s : State m) (q : Question m k) (answer : Bool) : State m :=
  fun x => if decide (x ∈ q.points) = answer then s x else decBudget (s x)

/-- Initially every value has an error budget of e. -/
def root (m e : ℕ) : State m := fun _ => some e

/-- The state support is computed on the original finite universe. -/
def live {m : ℕ} (s : State m) : Finset (Universe m) :=
  Finset.univ.filter (fun x => (s x).isSome)

/-- A full adaptive binary tree of fixed depth; one question shared by both branches. -/
inductive Tree (m k : ℕ) : ℕ → Type where
  | leaf : Tree m k 0
  | ask {r : ℕ} (q : Question m k) (yes no : Tree m k r) : Tree m k (r+1)

/-- At a leaf at most one value survives; both answers must lead to winning subtrees. -/
def Wins {m k : ℕ} : {r : ℕ} → Tree m k r → State m → Prop
  | _, .leaf, s => (live s).card ≤ 1
  | _, .ask q yes no, s => Wins yes (step s q true) ∧ Wins no (step s q false)

/-- There exists an adaptive winning tree of exactly q questions, at most k intervals each. -/
def RootWin (m e k q : ℕ) : Prop :=
  ∃ t : Tree m k q, Wins t (root m e)

/-- Hamming ball volume, using Mathlib's exact binomial coefficient. -/
def ball (r j : ℕ) : ℕ := ∑ i ∈ Finset.range (j+1), Nat.choose r i

/-- Characterization of the minimum information-theoretic depth, with no truncation
of q−m on naturals and no assumed existence of a winning strategy. -/
def IsQMin (m e q : ℕ) : Prop :=
  2 ^ m * ball q e ≤ 2 ^ q ∧ ∀ t : ℕ, t < q → 2 ^ t < 2 ^ m * ball t e

/-- Exact eventual statement; relation IsQMin is the definition of the integer minimum.
The complete proof must produce q and a full tree, not merely a bound on q. -/
def EventualPerfect (e k : ℕ) : Prop :=
  ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
    ∃ q : ℕ, IsQMin m e q ∧ RootWin m e k q

/-- The target proposition, intentionally not asserted as a theorem in this file. -/
def Statement : Prop := ∀ e : ℕ, 2 ≤ e → EventualPerfect e 2

end RU8

namespace RU8.PinnedRidout

/-- For every fixed error budget e ≥ 2 and all sufficiently large m, a winning
strategy of optimal information-theoretic depth uses at most two ordered intervals in every query.
See `RU8.Statement` for every quantifier and condition. -/
theorem two_intervals_all_fixed_error_budgets : RU8.Statement := by
  sorry

end RU8.PinnedRidout

module

public import RU8.Statement

@[expose] public section

namespace RU8

/-- Count actual disagreements along the given adaptive answer path. A partial list
stops early; Theorem wins_iff_paths below uses length exactly equal to tree depth. -/
def mismatches {m k : ℕ} : {r : ℕ} → Tree m k r → Universe m → List Bool → ℕ
  | _, .leaf, _, _ => 0
  | _, .ask q yes no, x, answers =>
    match answers with
    | [] => 0
    | a :: as =>
      (if decide (x ∈ q.points) = a then 0 else 1) +
        (if a then mismatches yes x as else mismatches no x as)

/-- Follow a list of actual responses; at each node use precisely the question on that
path, rather than a predeclared sequence of questions. -/
def follow {m k : ℕ} : {r : ℕ} → Tree m k r → State m → List Bool → State m
  | _, .leaf, s, _ => s
  | _, .ask q yes no, s, answers =>
    match answers with
    | [] => s
    | a :: as => if a then follow yes (step s q a) as else follow no (step s q a) as

def spend (b : Option ℕ) (n : ℕ) : Option ℕ :=
  match b with
  | none => none
  | some j => if n ≤ j then some (j-n) else none

lemma spend_zero (b : Option ℕ) : spend b 0 = b := by
  cases b <;> simp [spend]

lemma spend_dec (b : Option ℕ) (n : ℕ) :
    spend (decBudget b) n = spend b (1+n) := by
  cases b with
  | none => rfl
  | some j =>
    cases j with
    | zero => simp [spend, decBudget]
    | succ j =>
      unfold decBudget spend
      by_cases h : n ≤ j
      · have h' : 1+n ≤ j+1 := by omega
        simp [h, h']
        omega
      · have h' : ¬ 1+n ≤ j+1 := by omega
        simp [h, h']

theorem follow_apply {m k r : ℕ} (t : Tree m k r) (s : State m)
    (x : Universe m) (answers : List Bool) :
    follow t s answers x = spend (s x) (mismatches t x answers) := by
  induction t generalizing s answers with
  | leaf => simp [follow, mismatches, spend_zero]
  | @ask r q yes no iy ino =>
    cases answers with
    | nil => simp [follow, mismatches, spend_zero]
    | cons a as =>
      cases a with
      | false =>
        simp only [follow, mismatches, Bool.false_eq_true, ite_false]
        rw [ino (step s q false) as]
        by_cases h : x ∈ q.points
        · simpa [step, h] using spend_dec (s x) (mismatches no x as)
        · simp [step, h]
      | true =>
        simp only [follow, mismatches, ite_true]
        rw [iy (step s q true) as]
        by_cases h : x ∈ q.points
        · simp [step, h]
        · simpa [step, h] using spend_dec (s x) (mismatches yes x as)

/-- Numerically, a candidate survives exactly when it disagrees no more than e times
on that actual path. -/
theorem survives_iff {m k r e : ℕ} (t : Tree m k r) (x : Universe m)
    (answers : List Bool) :
    x ∈ live (follow t (root m e) answers) ↔ mismatches t x answers ≤ e := by
  simp only [live, Finset.mem_filter, Finset.mem_univ, true_and, follow_apply, root, spend]
  by_cases h : mismatches t x answers ≤ e <;> simp [h]

theorem wins_iff_paths {m k r : ℕ} (t : Tree m k r) (s : State m) :
    Wins t s ↔ ∀ answers : List Bool, answers.length = r →
      (live (follow t s answers)).card ≤ 1 := by
  induction t generalizing s with
  | leaf =>
    constructor
    · intro h answers _
      exact h
    · intro h
      exact h [] rfl
  | @ask r q yes no iy ino =>
    change (Wins yes (step s q true) ∧ Wins no (step s q false)) ↔ _
    rw [iy, ino]
    constructor
    · intro ⟨hy, hn⟩ answers ha
      cases answers with
      | nil => simp at ha
      | cons a as =>
        have hs : as.length = r := by simpa using ha
        cases a with
        | false => simpa [follow] using hn as hs
        | true => simpa [follow] using hy as hs
    · intro h
      constructor
      · intro as hs
        simpa [follow] using h (true :: as) (by simp [hs])
      · intro as hs
        simpa [follow] using h (false :: as) (by simp [hs])

end RU8

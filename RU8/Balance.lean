module

public import RU8.Weight

@[expose] public section

namespace RU8

/-- Contribution to the imbalance for a candidate. -/
def splitScore (r : ℕ) : Option ℕ → ℕ
  | none => 0
  | some j => r.choose j

lemma sw_eq_decay_add_score (r : ℕ) (b : Option ℕ) :
    sw r b = sw r (decBudget b) + splitScore r b := by
  cases b with
  | none => rfl
  | some j =>
    cases j with
    | zero => simp [sw, decBudget, splitScore, ball_zero_budget]
    | succ j => exact ball_succ_budget r j

def baseWeight {m : ℕ} (r : ℕ) (s : State m) : ℕ :=
  ∑ x : Universe m, sw r (decBudget (s x))

def totalScore {m : ℕ} (r : ℕ) (s : State m) : ℕ :=
  ∑ x : Universe m, splitScore r (s x)

def selectedScore {m k : ℕ} (r : ℕ) (s : State m) (q : Question m k) : ℕ :=
  ∑ x ∈ q.points, splitScore r (s x)

lemma weight_one_step_base {m : ℕ} (r : ℕ) (s : State m) :
    weight (r+1) s = 2 * baseWeight r s + totalScore r s := by
  unfold weight baseWeight totalScore
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have h1 := sw_decay r (s x)
  have h2 := sw_eq_decay_add_score r (s x)
  omega

lemma weight_yes_base {m k : ℕ} (r : ℕ) (s : State m) (q : Question m k) :
    weight r (step s q true) = baseWeight r s + selectedScore r s q := by
  unfold weight baseWeight selectedScore
  have hf : (Finset.univ.filter (fun x : Universe m => x ∈ q.points)) = q.points := by
    ext x
    simp
  rw [← hf, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : x ∈ q.points
  · simpa [step, h] using sw_eq_decay_add_score r (s x)
  · simp [step, h]

lemma weight_parity {m : ℕ} (r : ℕ) (s : State m) :
    weight (r+1) s % 2 = totalScore r s % 2 := by
  rw [weight_one_step_base]
  omega

/-- In a saturated split, selecting exactly the integral half of total score ensures
both children are exactly the integral halves of total weight, not just one child. -/
theorem balanced_weight {m k : ℕ} (r : ℕ) (s : State m) (q : Question m k)
    (h : selectedScore r s q = totalScore r s / 2) :
    weight r (step s q true) = weight (r+1) s / 2 ∧
      weight r (step s q false) = (weight (r+1) s + 1) / 2 := by
  have h1 := weight_yes_base r s q
  have h2 := weight_one_step_base r s
  have h3 := weight_step_exact r s q
  omega

/-- Potential of a still-positive budget. A zero budget gives weight but no potential. -/
def upot (z : ℕ) : Option ℕ → ℕ
  | none => 0
  | some 0 => 0
  | some (j+1) => z^(j+1)

lemma upot_decay_scaled (z : ℕ) (b : Option ℕ) :
    z * upot z (decBudget b) ≤ upot z b := by
  cases b with
  | none => simp [upot, decBudget]
  | some j =>
    cases j with
    | zero => simp [upot, decBudget]
    | succ j =>
      cases j with
      | zero => simp [upot, decBudget]
      | succ j => simp [upot, decBudget, pow_succ, Nat.mul_comm]

end RU8

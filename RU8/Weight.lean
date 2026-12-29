module

public import RU8.Statement

@[expose] public section

namespace RU8

lemma ball_zero_budget (r : ℕ) : ball r 0 = 1 := by
  simp [ball]

lemma ball_succ_budget (r j : ℕ) : ball r (j+1) = ball r j + r.choose (j+1) := by
  unfold ball
  exact Finset.sum_range_succ (fun i => r.choose i) (j+1)

lemma ball_zero_steps (j : ℕ) : ball 0 j = 1 := by
  induction j with
  | zero => exact ball_zero_budget 0
  | succ j ih =>
    rw [ball_succ_budget, ih]
    simp

lemma ball_pascal (r j : ℕ) :
    ball (r+1) (j+1) = ball r (j+1) + ball r j := by
  induction j with
  | zero => simp [ball, Finset.sum_range_succ, Nat.choose_succ_succ'] ; omega
  | succ j ih =>
    rw [ball_succ_budget (r+1), ih, ball_succ_budget r (j+1)]
    rw [ball_succ_budget r j, Nat.choose_succ_succ']
    omega

def sw (r : ℕ) : Option ℕ → ℕ
  | none => 0
  | some j => ball r j

def weight {m : ℕ} (r : ℕ) (s : State m) : ℕ := ∑ x : Universe m, sw r (s x)

lemma sw_decay (r : ℕ) (b : Option ℕ) : sw r b + sw r (decBudget b) = sw (r+1) b := by
  cases b with
  | none => rfl
  | some j =>
    cases j with
    | zero => simp [sw, decBudget, ball_zero_budget]
    | succ j => exact (ball_pascal r j).symm

lemma weight_step_exact {m k : ℕ} (r : ℕ) (s : State m) (q : Question m k) :
    weight r (step s q true) + weight r (step s q false) = weight (r+1) s := by
  unfold weight
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  by_cases h : x ∈ q.points
  · simpa [step, h] using sw_decay r (s x)
  · simpa [step, h, Nat.add_comm] using sw_decay r (s x)

lemma sw_zero (b : Option ℕ) : sw 0 b = if b.isSome then 1 else 0 := by
  cases b with
  | none => rfl
  | some j => simp [sw, ball_zero_steps]

lemma weight_zero {m : ℕ} (s : State m) : weight 0 s = (live s).card := by
  classical
  unfold weight live
  simp only [sw_zero]
  rw [← Finset.sum_filter]
  simp

lemma weight_root (m e r : ℕ) : weight r (root m e) = 2 ^ m * ball r e := by
  simp [weight, root, sw]

/-- Every winning tree obeys the volume bound, regardless of question geometry. -/
theorem weight_le_of_wins {m k r : ℕ} (t : Tree m k r) (s : State m) (h : Wins t s) :
    weight r s ≤ 2 ^ r := by
  induction t generalizing s with
  | leaf =>
    simpa [Wins, weight_zero] using h
  | @ask r q yes no iy ino =>
    change Wins yes (step s q true) ∧ Wins no (step s q false) at h
    rw [← weight_step_exact r s q]
    have hy := iy (step s q true) h.1
    have hn := ino (step s q false) h.2
    rw [pow_succ]
    omega

theorem volume_lower_bound {m e k q : ℕ} (h : RootWin m e k q) :
    2 ^ m * ball q e ≤ 2 ^ q := by
  obtain ⟨t, ht⟩ := h
  simpa [weight_root] using weight_le_of_wins t (root m e) ht

theorem no_shorter {m e k q r : ℕ} (hq : IsQMin m e q) (hr : r < q) :
    ¬ RootWin m e k r := by
  intro h
  exact (not_le_of_gt (hq.2 r hr)) (volume_lower_bound h)

end RU8

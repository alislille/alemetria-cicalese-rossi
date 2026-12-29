module

public import RU8.Weight
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Data.Nat.Factorial.BigOperators

@[expose] public section

namespace RU8

lemma ball_pos (r e : ℕ) : 0 < ball r e := by
  induction e with
  | zero => simp [ball_zero_budget]
  | succ e ih =>
    rw [ball_succ_budget]
    omega

lemma ball_mono_budget (r : ℕ) {j e : ℕ} (h : j≤e) : ball r j≤ball r e := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ,ball_succ_budget]
    omega

lemma ball_mono_steps (r e : ℕ) : ball r e ≤ ball (r+1) e := by
  cases e with
  | zero => simp [ball_zero_budget]
  | succ j => rw [ball_pascal]; omega

lemma ball_steps_strict {r e : ℕ} (he : 0<e) : ball r e < ball (r+1) e := by
  cases e with
  | zero => omega
  | succ j =>
    rw [ball_pascal]
    have := ball_pos r j
    omega

lemma ball_upper {r e : ℕ} (hr : 1≤r) : ball r e ≤ (e+1)*r^e := by
  unfold ball
  calc
    _ ≤ ∑ _ ∈ Finset.range (e+1), r^e := by
      apply Finset.sum_le_sum
      intro i hi
      have hie : i≤e := by simpa using Finset.mem_range.mp hi
      exact (Nat.choose_le_pow r i).trans (Nat.pow_le_pow_right hr hie)
    _ = _ := by simp

lemma choose_lower_at_double {s k : ℕ} (h : k≤s) :
    s^k ≤ k.factorial * (2*s).choose k := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  calc
    s^k = ∏ _ ∈ Finset.range k, s := by simp
    _ ≤ _ := by
      apply Finset.prod_le_prod
      intro i hi
      have hii : i<k := Finset.mem_range.mp hi
      omega

/-- An elementary explicit witness for the numerical sphere bound, so the minimum
is a genuine Nat.find rather than an assumed constant. No analytic asymptotics. -/
theorem exists_admissible (m e : ℕ) : ∃ q : ℕ, 2^m*ball q e≤2^q := by
  let D := 2^m*(e+1)*(e+1).factorial*2^e
  let s := D+e+1
  have hs : e+1≤s := by omega
  have hsD : D≤s := by omega
  have hq : 1≤2*s := by omega
  have hl := choose_lower_at_double hs
  have hpow : D*s^e≤s^(e+1) := by
    rw [pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right (s^e) hsD
  have hm : (e+1).factorial*(2^m*((e+1)*(2*s)^e))=D*s^e := by
    unfold D
    rw [mul_pow]
    ring
  have hmul : (e+1).factorial*(2^m*((e+1)*(2*s)^e)) ≤ (e+1).factorial*2^(2*s) := by
    rw [hm]
    exact hpow.trans (hl.trans (Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)))
  refine ⟨2*s,?_⟩
  have hcancel := Nat.le_of_mul_le_mul_left hmul (Nat.factorial_pos (e+1))
  exact (Nat.mul_le_mul_left _ (ball_upper (e:=e) hq)).trans hcancel

noncomputable def qMin (m e : ℕ) : ℕ := Nat.find (exists_admissible m e)

theorem qMin_is_min (m e : ℕ) : IsQMin m e (qMin m e) := by
  constructor
  · exact Nat.find_spec (exists_admissible m e)
  · intro t ht
    exact lt_of_not_ge (Nat.find_min (exists_admissible m e) ht)

theorem qMin_unique {m e q : ℕ} (h : IsQMin m e q) : q=qMin m e := by
  have hmin := qMin_is_min m e
  apply le_antisymm
  · by_contra! hlt
    exact (not_le_of_gt (h.2 _ hlt)) hmin.1
  · by_contra! hlt
    exact (not_le_of_gt (hmin.2 _ hlt)) h.1

theorem eventual_iff_qMin (e k : ℕ) :
    EventualPerfect e k ↔ ∃ M : ℕ, ∀ m≥M, RootWin m e k (qMin m e) := by
  constructor
  · rintro ⟨M,hM⟩
    refine ⟨M,?_⟩
    intro m hm
    obtain ⟨q,hq,hw⟩ := hM m hm
    rwa [qMin_unique hq] at hw
  · rintro ⟨M,hM⟩
    exact ⟨M,fun m hm=>⟨qMin m e,qMin_is_min m e,hM m hm⟩⟩

end RU8

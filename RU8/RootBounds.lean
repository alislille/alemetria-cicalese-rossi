module

public import RU8.Finish

@[expose] public section
namespace RU8

/-- Elementary quantified threshold: every fixed polynomial monomial is bounded
by the binary exponential at every sufficiently large integer, not just a subsequence. -/
theorem eventual_monomial (C k : ℕ) :
    ∃ M : ℕ, ∀ n ≥ M, C*n^k ≤ 2^n := by
  let D := (k+1).factorial*C*3^k
  refine ⟨2*(D+k+1),?_⟩
  intro n hn
  let s := n/2
  have hs : D+k+1 ≤ s := by dsimp [s]; omega
  have hs1 : k+1 ≤ s := by omega
  have hns : n ≤ 3*s := by dsimp [s] at *; omega
  have h2s : 2*s ≤ n := by dsimp [s]; omega
  have hD : D ≤ s := by omega
  have hp : (k+1).factorial*(C*(3*s)^k) ≤ s^(k+1) := by
    rw [mul_pow, pow_succ]
    calc
      _ = D*s^k := by dsimp [D]; ring
      _ ≤ s^k*s := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (s^k) hD
  have hsum : (k+1).factorial*(C*n^k) ≤ (k+1).factorial*2^n := by
    calc
      _ ≤ (k+1).factorial*(C*(3*s)^k) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hns k))
      _ ≤ s^(k+1) := hp
      _ ≤ (k+1).factorial*(2*s).choose (k+1) := choose_lower_at_double hs1
      _ ≤ (k+1).factorial*2^(2*s) := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow _ _)
      _ ≤ (k+1).factorial*2^n := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h2s)
  exact Nat.le_of_mul_le_mul_left hsum (Nat.factorial_pos _)

theorem m_le_qMin (m e : ℕ) : m ≤ qMin m e := by
  apply (Nat.pow_le_pow_iff_right (a:=2) (by decide)).mp
  calc
    2^m = 2^m * 1 := by simp
    _ ≤ 2^m*ball (qMin m e) e := Nat.mul_le_mul_left _ (ball_pos _ _)
    _ ≤ 2^(qMin m e) := (qMin_is_min _ _).1

theorem eventual_qMin_le_double (e : ℕ) :
    ∃ M : ℕ, ∀ m ≥ M, qMin m e ≤ 2*m := by
  obtain ⟨M,hM⟩ := eventual_monomial ((e+1)*2^e) e
  refine ⟨M+1,?_⟩
  intro m hm
  have hp := hM m (by omega)
  have hball : ball (2*m) e ≤ 2^m := by
    calc
      _ ≤ (e+1)*(2*m)^e := ball_upper (by omega)
      _ = ((e+1)*2^e)*m^e := by rw [mul_pow]; ring
      _ ≤ 2^m := hp
  apply Nat.find_min' (exists_admissible m e)
  calc
    _ ≤ 2^m*2^m := Nat.mul_le_mul_left _ hball
    _ = 2^(2*m) := by rw [show 2*m=m+m by omega, pow_add]

theorem m_lt_qMin {m e : ℕ} (hm : 0 < m) (he : 0 < e) : m < qMin m e := by
  have hm' := m_le_qMin m e
  by_contra! h
  have hq : qMin m e=m := by omega
  have hcap := (qMin_is_min m e).1
  rw [hq] at hcap
  have hOne : ball m e ≤ 1 := Nat.le_of_mul_le_mul_left (by simpa using hcap : 2^m*ball m e≤2^m*1) (by positivity)
  have hh := ball_mono_budget m (j:=1) (e:=e) (by omega)
  rw [show 1=0+1 by rfl,ball_succ_budget,ball_zero_budget,Nat.choose_one_right] at hh
  omega

/-- Exact integer-sized lower margin is unconditional. The upper margin needs ONLY
the explicitly stated non-equality; this lemma does not postulate Ridout. -/
theorem root_lower_margin {m e q : ℕ} (hq : IsQMin m e (q+1)) (hmq : m≤q) :
    2^q + 2^m ≤ weight (q+1) (root m e) := by
  have hprev := hq.2 q (by omega)
  rw [weight_root]
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hmq
  rw [pow_add] at hprev ⊢
  have hlt : 2^a < ball (m+a) e := Nat.lt_of_mul_lt_mul_left hprev
  have hle : 2^a+1 ≤ ball (m+a+1) e := (Nat.succ_le_of_lt hlt).trans (ball_mono_steps _ _)
  simpa [Nat.mul_add] using Nat.mul_le_mul_left (2^m) hle

theorem root_upper_margin {m e q : ℕ} (hmq : m≤q)
    (hstrict : weight q (root m e)<2^q) :
    weight q (root m e)+2^m ≤ 2^q := by
  rw [weight_root] at *
  obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le hmq
  rw [pow_add] at hstrict ⊢
  have hlt : ball (m+a) e < 2^a := Nat.lt_of_mul_lt_mul_left hstrict
  simpa [Nat.mul_add] using Nat.mul_le_mul_left (2^m) (Nat.succ_le_of_lt hlt)

end RU8

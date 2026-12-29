module

public import RU8.Approximate

@[expose] public section

namespace RU8

def budgetBound {m : ℕ} (e : ℕ) (s : State m) : Prop :=
  ∀ x j, s x=some j → j≤e

lemma root_bound (m e : ℕ) : budgetBound e (root m e) := by
  intro x j h
  simp [root] at h
  omega

lemma dec_bound {e : ℕ} (b : Option ℕ) (h : ∀ j, b=some j→j≤e) :
    ∀ j, decBudget b=some j→j≤e := by
  intro j hj
  cases b with
  | none => simp [decBudget] at hj
  | some i =>
    have hh := h i rfl
    cases i <;> simp [decBudget] at hj
    omega

lemma step_bound {m k e : ℕ} {s : State m} (hs : budgetBound e s) (q : Question m k) (ans : Bool) :
    budgetBound e (step s q ans) := by
  intro x j h
  by_cases hh : decide (x∈q.points)=ans
  · exact hs x j (by simpa only [step,hh,ite_true] using h)
  · exact dec_bound (s x) (hs x) j (by simpa only [step,hh,ite_false] using h)

lemma sw_bound {m e r : ℕ} {s : State m} (hs : budgetBound e s) (hr : 1≤r) (x : Universe m) :
    sw r (s x)≤(e+1)*r^e := by
  cases h : s x with
  | none => simp [sw]
  | some j => exact (ball_mono_budget r (hs x j h)).trans (ball_upper hr)

lemma splitScore_bound {m e r : ℕ} {s : State m} (hs : budgetBound e s) (hr : 1≤r) (x : Universe m) :
    splitScore r (s x)≤r^e := by
  cases h : s x with
  | none => simp [splitScore]
  | some j =>
    exact (Nat.choose_le_pow r j).trans (Nat.pow_le_pow_right hr (hs x j h))

lemma upot_bound {m e z : ℕ} {s : State m} (hs : budgetBound e s) (hz : 1≤z) (x : Universe m) :
    upot z (s x)≤z^e := by
  cases h : s x with
  | none => simp [upot]
  | some j =>
    cases j with
    | zero => simp [upot]
    | succ j => exact Nat.pow_le_pow_right hz (hs x (j+1) h)

lemma potentialScore_bound {m e z : ℕ} {s : State m} (hs : budgetBound e s) (hz : 1≤z) (x : Universe m) :
    0≤potentialScore z (s x) ∧ potentialScore z (s x)≤(z^e:ℕ) := by
  exact ⟨potential_score_nonneg hz _, (potential_score_le z _).trans (by exact_mod_cast upot_bound hs hz x)⟩

lemma active_nonneg (b : Option ℕ) : 0≤activeInd b := (indicators b).2.1
lemma active_le_one (b : Option ℕ) : activeInd b≤1 := by
  have := indicators b
  omega

lemma active_decay (b : Option ℕ) : activeInd (decBudget b)≤activeInd b := by
  cases b with
  | none => rfl
  | some j =>
    cases j with
    | zero => simp [decBudget,activeInd]
    | succ j => cases j <;> simp [decBudget,activeInd]

lemma activeCount_nonneg {m : ℕ} (s : State m) : 0≤activeCount s :=
  Finset.sum_nonneg (fun x _=>active_nonneg (s x))

lemma activeCount_step {m k : ℕ} (s : State m) (q : Question m k) (ans : Bool) :
    activeCount (step s q ans)≤activeCount s := by
  unfold activeCount
  apply Finset.sum_le_sum
  intro x hx
  by_cases h : decide (x∈q.points)=ans
  · simp [step,h]
  · simpa only [step,h,ite_false] using active_decay (s x)

lemma active_le_upot {z : ℕ} (hz : 1≤z) (b : Option ℕ) : activeInd b≤(upot z b:ℤ) := by
  cases b with
  | none => simp [activeInd,upot]
  | some j =>
    cases j with
    | zero => simp [activeInd,upot]
    | succ j =>
      simp only [activeInd,upot]
      exact_mod_cast (Nat.one_le_pow (j+1) z hz)

lemma activeCount_le_potential {m z : ℕ} (hz : 1≤z) (s : State m) :
    activeCount s≤(potential z s:ℤ) := by
  unfold activeCount potential
  push_cast
  exact Finset.sum_le_sum (fun x _=>active_le_upot hz (s x))

/-- First phase uses only one interval, though our question type permits two.
Both child weights have absolute error ≤ r^e from half of parent weight,
and both potential values obey the scaled recurrence with M=z^e. -/
theorem approximate_phase_step {m e r z : ℕ} (s : State m)
    (hs : budgetBound e s) (hr : 1≤r) (hz : 1≤z) :
    ∃ q : Question m 2, ∀ ans : Bool,
      budgetBound e (step s q ans) ∧
      -2*(r^e:ℕ)≤2*(weight r (step s q ans):ℤ)-(weight (r+1) s:ℤ) ∧
      2*(weight r (step s q ans):ℤ)-(weight (r+1) s:ℤ)≤2*(r^e:ℕ) ∧
      2*(z:ℤ)*(potential z (step s q ans):ℤ) ≤
        ((z:ℤ)+1)*(potential z s:ℤ)+2*(z:ℤ)*(z^e:ℕ) := by
  obtain ⟨q,hlo,hhi,hblo,hbhi⟩ := approximate_query
      (fun x=> (splitScore r (s x):ℤ)) (fun x=>potentialScore z (s x))
      (L:=(r^e:ℕ)) (M:=(z^e:ℕ)) (by positivity) (by exact_mod_cast pow_pos (by omega : 0<z) e)
      (fun x=>⟨by positivity,by exact_mod_cast splitScore_bound hs hr x⟩)
      (potentialScore_bound hs hz)
  rw [selectedInt_score] at hlo hhi
  have hsum : ∑ x : Universe m,(splitScore r (s x):ℤ)=(totalScore r s:ℤ) := by simp [totalScore]
  rw [hsum] at hlo hhi
  have hw := approximate_weight s q (r^e:ℕ) hlo hhi
  exact ⟨q,fun ans=>⟨step_bound hs q ans,(hw ans).1,(hw ans).2,potential_recurrence s q hblo hbhi ans⟩⟩

/-- Exact sparse split, applied to the potential; preserves the lower and upper
capacity boundaries (after integral rounding) while reducing both child potentials. -/
theorem exact_phase_step {m e r z : ℕ} (s : State m)
    (hs : budgetBound e s) (hz : 1≤z)
    (hvol : (2^(r+1):ℕ)≤2*weight (r+1) s)
    (hsparse : 128*(((e+1)*(r+1)^e:ℕ):ℤ)*activeCount s≤(2^(r+1):ℕ))
    (hcap : 128*((e+1)*(r+1)^e)≤2^(r+1)) :
    ∃ q : Question m 2,
      weight r (step s q true)=weight (r+1) s/2 ∧
      weight r (step s q false)=(weight (r+1) s+1)/2 ∧
      ∀ ans : Bool, budgetBound e (step s q ans) ∧
      2*(z:ℤ)*(potential z (step s q ans):ℤ) ≤
      ((z:ℤ)+1)*(potential z s:ℤ)+2*(z:ℤ)*(z^e:ℕ) := by
  let L : ℕ := (e+1)*(r+1)^e
  have hL : (1:ℤ)≤(L:ℤ) := by
    have hh : 0<L := by unfold L; positivity
    exact_mod_cast hh
  have hvol' : ((2^(r+1):ℕ):ℤ)≤2*(weight (r+1) s:ℤ) := by exact_mod_cast hvol
  have hsparse' : 128*((L:ℤ)*activeCount s)≤((2^(r+1):ℕ):ℤ) := by
    unfold L
    simpa only [mul_assoc] using hsparse
  have hcap' : 128*(L:ℤ)≤((2^(r+1):ℕ):ℤ) := by exact_mod_cast hcap
  obtain ⟨q,hq,hlo,hhi⟩ := sparse_query s (fun x=>potentialScore z (s x))
    (L:=(L:ℤ)) (M:=(z^e:ℕ)) (Q:=(2^(r+1):ℕ))
    hL (by exact_mod_cast pow_pos (by omega : 0<z) e)
    (fun x=>by exact_mod_cast sw_bound hs (by omega : 1≤r+1) x)
    (potentialScore_bound hs hz) (fun x=>potential_score_zero z (s x)) hvol' hsparse' hcap'
  have hb := balanced_weight r s q hq
  have hlow : -2*(z^e:ℕ) ≤ 2*selectedInt (fun x=>potentialScore z (s x)) q -
      ∑ x : Universe m,potentialScore z (s x) := by omega
  have hhigh : 2*selectedInt (fun x=>potentialScore z (s x)) q -
      ∑ x : Universe m,potentialScore z (s x)≤2*(z^e:ℕ) := by omega
  exact ⟨q,hb.1,hb.2,fun ans=>⟨step_bound hs q ans,potential_recurrence s q hlow hhigh ans⟩⟩

end RU8

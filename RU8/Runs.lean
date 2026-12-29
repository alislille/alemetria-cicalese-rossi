module

public import RU8.FiniteSplit

@[expose] public section

/-! Discrete run selection on the original line; eliminated positions may have both
ordinary and active indicator zero. -/
namespace RU8.FiniteSplit

lemma mass_same (v : ℕ → ℤ) (l : ℕ) : mass v l l = 0 := by simp [mass]

lemma mass_split (v : ℕ → ℤ) (l p u : ℕ) :
    mass v l u = mass v l p + mass v p u := by unfold mass; omega

lemma mass_nonneg {v : ℕ → ℤ} {n l u : ℕ}
    (h : ∀ i < n, 0 ≤ v i) (hlu : l ≤ u) (hun : u ≤ n) : 0 ≤ mass v l u := by
  unfold mass
  have hp := pref_mono h hlu hun
  omega

lemma mass_mono_right {v : ℕ → ℤ} {n l u u' : ℕ}
    (h : ∀ i < n, 0 ≤ v i) (hu : u ≤ u') (hun : u' ≤ n) :
    mass v l u ≤ mass v l u' := by
  unfold mass
  have hp := pref_mono h hu hun
  omega

lemma positive_mass_has_position {v : ℕ → ℤ} {l u : ℕ}
    (hlu : l ≤ u) (hpos : 0 < mass v l u) :
    ∃ p, l ≤ p ∧ p < u ∧ 0 < v p := by
  induction u generalizing l with
  | zero =>
    have : l=0 := by omega
    rw [this, mass_same] at hpos
    omega
  | succ u ih =>
    by_cases h : l=u+1
    · rw [h, mass_same] at hpos
      omega
    · rw [mass_right] at hpos
      by_cases hv : 0 < v u
      · exact ⟨u,by omega,by omega,hv⟩
      · obtain ⟨p,hp,hu,hv'⟩ := ih (l := l) (by omega) (by omega)
        exact ⟨p,hp,by omega,hv'⟩

/-- If the ordinary mass is at least K times one plus the number of active marks,
there is an interval with no active mark and at least K ordinary live candidates.
Dead positions (o=a=0) are allowed. -/
theorem run_at_least {o a : ℕ → ℤ} {n l u : ℕ} {K : ℤ}
    (_hK : 0 < K)
    (h : ∀ i < n, 0 ≤ o i ∧ 0 ≤ a i ∧ o i + a i ≤ 1)
    (hlu : l ≤ u) (hun : u ≤ n)
    (hm : K*(mass a l u+1) ≤ mass o l u) :
    ∃ p q, l ≤ p ∧ p ≤ q ∧ q ≤ u ∧ mass a p q=0 ∧ K ≤ mass o p q := by
  generalize hd : u-l = d
  induction d using Nat.strong_induction_on generalizing l u with
  | ind d ih =>
    have ha := mass_nonneg (v := a) (n := n) (fun i hi => (h i hi).2.1) hlu hun
    by_cases hz : mass a l u = 0
    · exact ⟨l,u,le_rfl,hlu,le_rfl,hz,by simpa [hz] using hm⟩
    · obtain ⟨p,hp,hpu,hap⟩ := positive_mass_has_position hlu (by omega : 0 < mass a l u)
      have hpoint := h p (by omega)
      have ha1 : a p=1 := by omega
      have ho0 : o p=0 := by omega
      have hAsplit : mass a l u = mass a l p + 1 + mass a (p+1) u := by
        have h1 := mass_split a l p u
        have h2 := mass_left a p u
        omega
      have hOsplit : mass o l u = mass o l p + mass o (p+1) u := by
        have h1 := mass_split o l p u
        have h2 := mass_left o p u
        omega
      rw [hAsplit,hOsplit] at hm
      have hm' : K*(mass a l p+1)+K*(mass a (p+1) u+1) ≤ mass o l p + mass o (p+1) u := by
        simp only [mul_add,mul_one] at hm ⊢
        omega
      by_cases hleft : K*(mass a l p+1) ≤ mass o l p
      · obtain ⟨x,y,hx,hxy,hyp,ha0,ho⟩ :=
          ih (p-l) (by omega) hp (by omega) hleft rfl
        exact ⟨x,y,hx,hxy,by omega,ha0,ho⟩
      · have hright : K*(mass a (p+1) u+1) ≤ mass o (p+1) u := by omega
        obtain ⟨x,y,hx,hxy,hyu,ha0,ho⟩ :=
          ih (u-(p+1)) (by omega) (by omega) hun hright rfl
        exact ⟨x,y,by omega,hxy,hyu,ha0,ho⟩

/-- In a run with no active positions, truncate at the first prefix reaching K
ordinary candidates. Since ordinary indicators have step size ≤1, the hit is exact. -/
theorem trim_run {o a : ℕ → ℤ} {n p q : ℕ} {K : ℤ}
    (hK : 0 ≤ K)
    (h : ∀ i < n, 0 ≤ o i ∧ 0 ≤ a i ∧ o i + a i ≤ 1)
    (hpq : p ≤ q) (hqn : q ≤ n)
    (ha0 : mass a p q = 0) (ho : K ≤ mass o p q) :
    ∃ q' : ℕ, p ≤ q' ∧ q' ≤ q ∧ mass a p q'=0 ∧ mass o p q'=K := by
  classical
  by_cases hk0 : K=0
  · exact ⟨p,le_rfl,hpq,by simp [mass_same],by simp [mass_same,hk0]⟩
  · let P : ℕ → Prop := fun x => p ≤ x ∧ K ≤ mass o p x
    have hex : ∃ x, P x := ⟨q,hpq,ho⟩
    let x := Nat.find hex
    have hx : P x := Nat.find_spec hex
    have hxq : x ≤ q := Nat.find_min' hex (by exact ⟨hpq,ho⟩)
    have hxp : p < x := by
      unfold P at hx
      by_contra! hle
      have heq : p=x := by omega
      rw [← heq,mass_same] at hx
      omega
    let y := x-1
    have hyx : y+1=x := by omega
    have hmiss : ¬ P y := Nat.find_min hex (show y<x by omega)
    have hval := h y (by omega)
    have hid := mass_right o p y
    rw [hyx] at hid
    have hawan : mass a p x ≤ mass a p q :=
      mass_mono_right (v := a) (n := n) (fun i hi => (h i hi).2.1) hxq hqn
    have hapos : 0 ≤ mass a p x :=
      mass_nonneg (v := a) (n := n) (fun i hi => (h i hi).2.1) (by omega) (by omega)
    unfold P at hx hmiss
    exact ⟨x,by omega,hxq,by omega,by omega⟩

theorem exact_ordinary_run {o a : ℕ → ℤ} {n l u : ℕ} {K : ℤ}
    (hK : 0 < K)
    (h : ∀ i < n, 0 ≤ o i ∧ 0 ≤ a i ∧ o i + a i ≤ 1)
    (hlu : l ≤ u) (hun : u ≤ n)
    (hm : K*(mass a l u+1) ≤ mass o l u) :
    ∃ p q, l ≤ p ∧ p ≤ q ∧ q ≤ u ∧ mass a p q=0 ∧ mass o p q=K := by
  obtain ⟨p,q,hp,hpq,hqu,ha0,ho⟩ := run_at_least hK h hlu hun hm
  obtain ⟨q',hpq',hqq,ha',ho'⟩ := trim_run (by omega : 0 ≤ K) h hpq (by omega) ha0 ho
  exact ⟨p,q',hp,hpq',hqq.trans hqu,ha',ho'⟩

/-- Same selection in one of the two components of a complement of an interval. -/
theorem complement_ordinary_run {o a : ℕ → ℤ} {n l u : ℕ} {K : ℤ}
    (hK : 0 < K)
    (h : ∀ i < n, 0 ≤ o i ∧ 0 ≤ a i ∧ o i + a i ≤ 1)
    (hlu : l ≤ u) (hun : u ≤ n)
    (hm : K*(mass a 0 l + mass a u n + 2) ≤ mass o 0 l + mass o u n) :
    ∃ p q, p ≤ q ∧ q ≤ n ∧ (q ≤ l ∨ u ≤ p) ∧ mass a p q=0 ∧ mass o p q=K := by
  have hm' : K*(mass a 0 l+1)+K*(mass a u n+1) ≤ mass o 0 l + mass o u n := by
    simp only [mul_add,mul_one] at hm ⊢
    rw [show (2:ℤ)=1+1 by omega, mul_add, mul_one] at hm
    omega
  by_cases hl : K*(mass a 0 l+1) ≤ mass o 0 l
  · obtain ⟨p,q,_,hpq,hql,ha,ho⟩ := exact_ordinary_run hK h (Nat.zero_le l) (hlu.trans hun) hl
    exact ⟨p,q,hpq,hql.trans (hlu.trans hun),Or.inl hql,ha,ho⟩
  · have hr : K*(mass a u n+1) ≤ mass o u n := by omega
    obtain ⟨p,q,hp,hpq,hqn,ha,ho⟩ := exact_ordinary_run hK h hun le_rfl hr
    exact ⟨p,q,hpq,hqn,Or.inr hp,ha,ho⟩

end RU8.FiniteSplit

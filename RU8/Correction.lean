module

public import RU8.Runs

@[expose] public section

namespace RU8.FiniteSplit

lemma mass_congr {f g : ℕ → ℤ} {l u : ℕ} (hlu : l ≤ u)
    (h : ∀ i, l ≤ i → i < u → f i = g i) : mass f l u = mass g l u := by
  induction u generalizing l with
  | zero =>
    have : l=0 := by omega
    rw [this,mass_same,mass_same]
  | succ u ih =>
    by_cases hz : l=u+1
    · rw [hz,mass_same,mass_same]
    · rw [mass_right,mass_right,ih (l := l) (by omega) (fun i hi hj => h i hi (by omega)),
        h u (by omega) (by omega)]

lemma mass_eq_zero_at {a : ℕ → ℤ} {n p q i : ℕ}
    (ha : ∀ j < n, 0 ≤ a j)
    (hpi : p ≤ i) (hiq : i < q) (hqn : q ≤ n)
    (hz : mass a p q=0) : a i=0 := by
  have h1 := mass_split a p i q
  have h2 := mass_left a i q
  have h3 := mass_nonneg ha hpi (by omega : i ≤ n)
  have h4 := mass_nonneg ha (by omega : i+1≤q) hqn
  have h5 := ha i (by omega)
  omega

lemma ordinary_run_scores {score b o a : ℕ → ℤ} {n p q : ℕ}
    (h : ∀ i<n, 0 ≤ a i)
    (hzero : ∀ i<n, a i=0 → score i=o i ∧ b i=0)
    (hpq : p≤q) (hqn : q≤n) (hz : mass a p q=0) :
    mass score p q = mass o p q ∧ mass b p q=0 := by
  constructor
  · apply mass_congr hpq
    intro i hi hj
    exact (hzero i (hj.trans_le hqn) (mass_eq_zero_at h hi hj hqn hz)).1
  · have hb : mass b p q = mass (fun _ => 0) p q := by
      apply mass_congr hpq
      intro i hi hj
      exact (hzero i (hj.trans_le hqn) (mass_eq_zero_at h hi hj hqn hz)).2
    rw [hb]
    simp [mass,pref]

/-- At most two ordinary half-open intervals on the original line. Empty components
are allowed in this representation and will later be discarded in a Question witness. -/
def twoMass (v : ℕ → ℤ) (l₁ u₁ l₂ u₂ : ℕ) : ℤ :=
  mass v l₁ u₁ + mass v l₂ u₂

/-- A correction of the first measure to the exact integral half, leaving the
second measure unchanged. The ordinary and active indicators are on the original
line. A point with active=0 has score equal to the ordinary indicator (possibly 0
for an eliminated point) and secondary b=0. -/
theorem correct_half {score b o a : ℕ → ℤ} {n l u : ℕ} {L : ℤ}
    (_hL : 0 ≤ L)
    (h : ∀ i<n, 0 ≤ o i ∧ 0 ≤ a i ∧ o i+a i≤1)
    (hzero : ∀ i<n, a i=0 → score i=o i ∧ b i=0)
    (hlu : l≤u) (hun : u≤n)
    (hg : good score n L l u)
    (hin : (L+1)*(mass a l u+1) ≤ mass o l u)
    (hout : (L+1)*(mass a 0 l + mass a u n+2) ≤ mass o 0 l + mass o u n) :
    ∃ l₁ u₁ l₂ u₂ : ℕ, l₁≤u₁ ∧ u₁≤l₂ ∧ l₂≤u₂ ∧ u₂≤n ∧
      twoMass score l₁ u₁ l₂ u₂ = pref score n / 2 ∧
      twoMass b l₁ u₁ l₂ u₂ = mass b l u := by
  let T := pref score n / 2
  have hbound : T-(L+1) ≤ mass score l u ∧ mass score l u ≤ T+(L+1) := by
    unfold T
    unfold good at hg
    omega
  by_cases he : mass score l u = T
  · exact ⟨l,u,u,u,hlu,le_rfl,le_rfl,hun,by simpa [twoMass,mass_same,T] using he,
      by simp [twoMass,mass_same]⟩
  · by_cases hmore : T < mass score l u
    · let K := mass score l u - T
      have hK : 0<K := by omega
      have hKle : K≤L+1 := by omega
      have haNonneg := mass_nonneg (v := a) (n := n) (fun i hi => (h i hi).2.1) hlu hun
      have hmul := mul_le_mul_of_nonneg_right hKle (show 0≤mass a l u+1 by omega)
      obtain ⟨p,q,hp,hpq,hqu,ha0,ho⟩ := exact_ordinary_run hK h hlu hun (hmul.trans hin)
      obtain ⟨hscore,hb⟩ := ordinary_run_scores (fun i hi => (h i hi).2.1) hzero hpq
        (hqu.trans hun) ha0
      refine ⟨l,p,q,u,hp,hpq,hqu,hun,?_,?_⟩
      · unfold twoMass
        have h1 := mass_split score l p u
        have h2 := mass_split score p q u
        omega
      · unfold twoMass
        have h1 := mass_split b l p u
        have h2 := mass_split b p q u
        omega
    · let K := T - mass score l u
      have hK : 0<K := by omega
      have hKle : K≤L+1 := by omega
      have hleft := mass_nonneg (v := a) (n := n) (fun i hi => (h i hi).2.1)
        (Nat.zero_le l) (hlu.trans hun)
      have hright := mass_nonneg (v := a) (n := n) (fun i hi => (h i hi).2.1) hun le_rfl
      have hmul := mul_le_mul_of_nonneg_right hKle
        (show 0≤mass a 0 l+mass a u n+2 by omega)
      obtain ⟨p,q,hpq,hqn,hwhere,ha0,ho⟩ :=
        complement_ordinary_run hK h hlu hun (hmul.trans hout)
      obtain ⟨hscore,hb⟩ := ordinary_run_scores (fun i hi => (h i hi).2.1) hzero hpq hqn ha0
      rcases hwhere with hbefore | hafter
      · refine ⟨p,q,l,u,hpq,hbefore,hlu,hun,?_,?_⟩ <;> unfold twoMass <;> omega
      · refine ⟨l,u,p,q,hlu,hafter,hpq,hqn,?_,?_⟩ <;> unfold twoMass <;> omega

/-- Combine the finite split with the correction. The two ordinary-mass hypotheses
are stated for all first-measure-balanced intervals here; ensuing state estimates
will derive them from the sparse-active conditions, not assume them globally. -/
theorem split_correct {score b o a : ℕ → ℤ} {n : ℕ} {L M : ℤ}
    (hL : 0 ≤ L) (hM : 0<M)
    (ha : ∀ i<n, 0≤score i ∧ score i≤L)
    (hb : ∀ i<n, 0≤b i ∧ b i≤M)
    (h : ∀ i<n, 0≤o i ∧ 0≤a i ∧ o i+a i≤1)
    (hzero : ∀ i<n, a i=0 → score i=o i ∧ b i=0)
    (hinside : ∀ l u, l≤u → u≤n → good score n L l u →
      (L+1)*(mass a l u+1) ≤ mass o l u)
    (houtside : ∀ l u, l≤u → u≤n → good score n L l u →
      (L+1)*(mass a 0 l + mass a u n+2) ≤ mass o 0 l + mass o u n) :
    ∃ l₁ u₁ l₂ u₂ : ℕ, l₁≤u₁ ∧ u₁≤l₂ ∧ l₂≤u₂ ∧ u₂≤n ∧
      twoMass score l₁ u₁ l₂ u₂ = pref score n / 2 ∧
      pref b n / 2 - M < twoMass b l₁ u₁ l₂ u₂ ∧
      twoMass b l₁ u₁ l₂ u₂ ≤ pref b n / 2 := by
  obtain ⟨l,u,hlu,hun,hg,hlo,hhi⟩ := finite_two_measure_split hL hM ha hb
  obtain ⟨l₁,u₁,l₂,u₂,h₁,h₂,h₃,h₄,hscore,hb'⟩ :=
    correct_half hL h hzero hlu hun hg (hinside l u hlu hun hg) (houtside l u hlu hun hg)
  exact ⟨l₁,u₁,l₂,u₂,h₁,h₂,h₃,h₄,hscore,by omega,by omega⟩

end RU8.FiniteSplit

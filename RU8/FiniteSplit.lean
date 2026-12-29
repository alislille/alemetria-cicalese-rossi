module

public import RU8.Balance

@[expose] public section

/-!
A finite two-ended sweep replaces the continuous intermediate-value argument of CP02.
This module works over nonnegative integer measures on a list indexed by 0,...,n-1.
There is no circular order or permutation.
-/
namespace RU8.FiniteSplit

def pref (v : ℕ → ℤ) (i : ℕ) : ℤ := ∑ x ∈ Finset.range i, v x
def mass (v : ℕ → ℤ) (l u : ℕ) : ℤ := pref v u - pref v l

@[simp] lemma pref_zero (v : ℕ → ℤ) : pref v 0 = 0 := by simp [pref]
lemma pref_succ (v : ℕ → ℤ) (i : ℕ) : pref v (i+1) = pref v i + v i := by
  exact Finset.sum_range_succ v i

lemma mass_right (v : ℕ → ℤ) (l u : ℕ) :
    mass v l (u+1) = mass v l u + v u := by
  unfold mass
  rw [pref_succ]
  omega

lemma mass_left (v : ℕ → ℤ) (l u : ℕ) :
    mass v (l+1) u = mass v l u - v l := by
  unfold mass
  rw [pref_succ]
  omega

lemma pref_mono {v : ℕ → ℤ} {n i j : ℕ}
    (h : ∀ x < n, 0 ≤ v x) (hij : i ≤ j) (hjn : j ≤ n) :
    pref v i ≤ pref v j := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, pref_succ]
    have hbase := ih (by omega)
    have hnew := h (i+d) (by omega)
    omega

/-- Twice the signed discrepancy, so no fractional integer operations are needed. -/
def good (a : ℕ → ℤ) (n : ℕ) (L : ℤ) (l u : ℕ) : Prop :=
  -2*L ≤ 2*mass a l u - pref a n ∧ 2*mass a l u - pref a n ≤ 2*L

def straddle (x y T : ℤ) : Prop := (x ≤ T ∧ T ≤ y) ∨ (y ≤ T ∧ T ≤ x)

lemma exists_prefix {a : ℕ → ℤ} {n : ℕ} {L : ℤ}
    (hL : 0 ≤ L) (ha : ∀ i < n, 0 ≤ a i ∧ a i ≤ L) :
    ∃ c ≤ n, -2*L ≤ 2*pref a c - pref a n ∧ 2*pref a c - pref a n ≤ 0 := by
  classical
  have hn : 0 ≤ pref a n := by
    simpa using pref_mono (v := a) (n := n) (i := 0) (j := n)
      (fun i hi => (ha i hi).1) (Nat.zero_le n) le_rfl
  by_cases hz : pref a n = 0
  · refine ⟨0, Nat.zero_le n, ?_, ?_⟩ <;> simp [hz]; omega
  · let P : ℕ → Prop := fun c => pref a n ≤ 2 * pref a c
    have hex : ∃ c, P c := ⟨n, by unfold P; omega⟩
    let t := Nat.find hex
    have ht : P t := Nat.find_spec hex
    have htn : t ≤ n := Nat.find_min' hex (by unfold P; omega)
    have ht0 : t ≠ 0 := by
      intro hzero
      unfold P at ht
      rw [hzero, pref_zero] at ht
      omega
    let c := t-1
    have hct : c+1=t := by omega
    have hsmall : ¬ P c := Nat.find_min hex (show c < t by omega)
    unfold P at ht hsmall
    have hac := ha c (by omega)
    rw [← hct, pref_succ] at ht
    exact ⟨c, by omega, by omega, by omega⟩

/-- If the suffix and prefix endpoints are fixed, a single greedy move either
adds one element at the right or removes one element at the left. Both maintain
the first discrepancy bound. This is purely discrete. -/
lemma walk_step {a b : ℕ → ℤ} {n c l u : ℕ} {L M : ℤ}
    (ha : ∀ i < n, 0 ≤ a i ∧ a i ≤ L)
    (hb : ∀ i < n, 0 ≤ b i ∧ b i ≤ M)
    (hl : l ≤ c) (hcu : c ≤ u) (hu : u ≤ n)
    (hg : good a n L l u) (hend : good a n L c n)
    (hd : 0 < c-l+(n-u)) :
    ∃ l' u', l' ≤ c ∧ c ≤ u' ∧ u' ≤ n ∧
      c-l'+(n-u') < c-l+(n-u) ∧ good a n L l' u' ∧
      -M ≤ mass b l' u' - mass b l u ∧ mass b l' u' - mass b l u ≤ M := by
  have right (hu' : u < n) (hnew : good a n L l (u+1)) :
      ∃ l' u', l' ≤ c ∧ c ≤ u' ∧ u' ≤ n ∧
        c-l'+(n-u') < c-l+(n-u) ∧ good a n L l' u' ∧
        -M ≤ mass b l' u' - mass b l u ∧ mass b l' u' - mass b l u ≤ M := by
    have hb' := hb u hu'
    refine ⟨l,u+1,hl,by omega,by omega,by omega,hnew,?_,?_⟩ <;>
      rw [mass_right] <;> omega
  have left (hl' : l < c) (hnew : good a n L (l+1) u) :
      ∃ l' u', l' ≤ c ∧ c ≤ u' ∧ u' ≤ n ∧
        c-l'+(n-u') < c-l+(n-u) ∧ good a n L l' u' ∧
        -M ≤ mass b l' u' - mass b l u ∧ mass b l' u' - mass b l u ≤ M := by
    have hb' := hb l (by omega)
    refine ⟨l+1,u,by omega,hcu,hu,by omega,hnew,?_,?_⟩ <;>
      rw [mass_left] <;> omega
  by_cases hlc : l=c
  · have hu' : u<n := by omega
    apply right hu'
    unfold good at hg hend ⊢
    have hval := ha u hu'
    have hp := pref_mono (v := a) (n := n) (i := u+1) (j := n)
      (fun i hi => (ha i hi).1) (by omega) le_rfl
    constructor
    · rw [mass_right]; omega
    · rw [hlc]; unfold mass at hend ⊢; omega
  · have hl' : l<c := by omega
    by_cases hun : u=n
    · apply left hl'
      unfold good at hg hend ⊢
      have hval := ha l (by omega)
      have hp := pref_mono (v := a) (n := n) (i := l+1) (j := c)
        (fun i hi => (ha i hi).1) (by omega) (by omega)
      constructor
      · rw [hun]; unfold mass at hend ⊢; omega
      · rw [mass_left]; omega
    · have hu' : u<n := by omega
      by_cases hs : 2*mass a l u - pref a n ≤ 0
      · apply right hu'
        unfold good at hg ⊢
        have hval := ha u hu'
        rw [mass_right]
        omega
      · apply left hl'
        unfold good at hg ⊢
        have hval := ha l (by omega)
        rw [mass_left]
        omega

/-- A monotone finite walk which has its second mass straddling a target hits the target
from below within strictly fewer than M units. M=1 gives equality for integer marks. -/
lemma walk_hits {a b : ℕ → ℤ} {n c : ℕ} {L M T : ℤ}
    (ha : ∀ i < n, 0 ≤ a i ∧ a i ≤ L)
    (hb : ∀ i < n, 0 ≤ b i ∧ b i ≤ M)
    (hM : 0 < M) (hend : good a n L c n)
    {l u : ℕ} (hl : l ≤ c) (hcu : c ≤ u) (hu : u ≤ n)
    (hg : good a n L l u)
    (hs : straddle (mass b l u) (mass b c n) T) :
    ∃ l' u', l' ≤ c ∧ c ≤ u' ∧ u' ≤ n ∧ good a n L l' u' ∧
      T-M < mass b l' u' ∧ mass b l' u' ≤ T := by
  generalize hd : c-l+(n-u) = d
  induction d using Nat.strong_induction_on generalizing l u with
  | ind d ih =>
    by_cases hnear : T-M < mass b l u ∧ mass b l u ≤ T
    · exact ⟨l,u,hl,hcu,hu,hg,hnear⟩
    · have hdpos : 0 < d := by
        by_contra! hzero
        have hlc : l=c := by omega
        have hun : u=n := by omega
        rw [hlc,hun] at hs hnear
        unfold straddle at hs
        omega
      obtain ⟨l',u',hl',hcu',hu',hless,hgood',hlo,hhi⟩ :=
        walk_step ha hb hl hcu hu hg hend (by omega)
      by_cases hnear' : T-M < mass b l' u' ∧ mass b l' u' ≤ T
      · exact ⟨l',u',hl',hcu',hu',hgood',hnear'⟩
      · have hs' : straddle (mass b l' u') (mass b c n) T := by
          unfold straddle at hs ⊢
          omega
        exact ih (c-l'+(n-u')) (by omega) hl' hcu' hu' hgood' hs' rfl

/-- A single ordinary interval approximately halves both integer measures.
The first error is ≤L; the second integral half is hit from below within <M.
No assumptions about locations of the weighted positions. -/
theorem finite_two_measure_split {a b : ℕ → ℤ} {n : ℕ} {L M : ℤ}
    (hL : 0 ≤ L) (hM : 0 < M)
    (ha : ∀ i < n, 0 ≤ a i ∧ a i ≤ L)
    (hb : ∀ i < n, 0 ≤ b i ∧ b i ≤ M) :
    ∃ l u : ℕ, l ≤ u ∧ u ≤ n ∧ good a n L l u ∧
      pref b n / 2 - M < mass b l u ∧ mass b l u ≤ pref b n / 2 := by
  obtain ⟨c,hc,hlo,hhi⟩ := exists_prefix hL ha
  have hg : good a n L 0 c := by
    unfold good mass
    rw [pref_zero]
    omega
  have hend : good a n L c n := by
    unfold good mass
    omega
  have hs : straddle (mass b 0 c) (mass b c n) (pref b n / 2) := by
    unfold straddle mass
    rw [pref_zero]
    omega
  obtain ⟨l,u,hl,hcu,hu,hgood,hbelow,habove⟩ :=
    walk_hits ha hb hM hend (Nat.zero_le c) le_rfl hc hg hs
  exact ⟨l,u,hl.trans hcu,hu,hgood,hbelow,habove⟩

/-- For marked / ordinary positions, the exact floor of the number of marked
positions is achieved while the first measure has bounded discrepancy. -/
theorem finite_marked_half {a b : ℕ → ℤ} {n : ℕ} {L : ℤ}
    (hL : 0 ≤ L)
    (ha : ∀ i < n, 0 ≤ a i ∧ a i ≤ L)
    (hb : ∀ i < n, 0 ≤ b i ∧ b i ≤ 1) :
    ∃ l u : ℕ, l ≤ u ∧ u ≤ n ∧ good a n L l u ∧ mass b l u = pref b n / 2 := by
  obtain ⟨l,u,hl,hu,hgood,hlo,hhi⟩ := finite_two_measure_split hL (by omega) ha hb
  exact ⟨l,u,hl,hu,hgood,by omega⟩

end RU8.FiniteSplit

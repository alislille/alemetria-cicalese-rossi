module

public import RU8.OriginalLine
public import RU8.Balance
public import RU8.BallArithmetic

@[expose] public section

namespace RU8

open FiniteSplit

def ordinaryInd : Option ℕ → ℤ
  | some 0 => 1
  | _ => 0

def activeInd : Option ℕ → ℤ
  | some (_+1) => 1
  | _ => 0

def activeCount {m : ℕ} (s : State m) : ℤ := ∑ x : Universe m, activeInd (s x)

def selectedInt {m k : ℕ} (b : Universe m → ℤ) (q : Question m k) : ℤ :=
  ∑ x ∈ q.points, b x

lemma indicators (b : Option ℕ) :
    0≤ordinaryInd b ∧ 0≤activeInd b ∧ ordinaryInd b+activeInd b≤1 := by
  cases b with
  | none => simp [ordinaryInd,activeInd]
  | some j => cases j <;> simp [ordinaryInd,activeInd]

lemma ordinary_le_score (r : ℕ) (b : Option ℕ) : ordinaryInd b≤(splitScore r b:ℤ) := by
  cases b with
  | none => simp [ordinaryInd,splitScore]
  | some j => cases j <;> simp [ordinaryInd,splitScore]

lemma score_bound_affine (r : ℕ) (b : Option ℕ) (L : ℤ)
    (h : (splitScore r b : ℤ)≤L) :
    (splitScore r b : ℤ)≤ordinaryInd b+L*activeInd b := by
  cases b with
  | none => simp [ordinaryInd,activeInd,splitScore]
  | some j => cases j <;> simp [ordinaryInd,activeInd,splitScore] at *; exact h

lemma weight_bound_affine (r : ℕ) (b : Option ℕ) (L : ℤ)
    (h : (sw r b : ℤ)≤L) :
    (sw r b : ℤ)≤ordinaryInd b+L*activeInd b := by
  cases b with
  | none => simp [ordinaryInd,activeInd,sw]
  | some j => cases j <;> simp [ordinaryInd,activeInd,sw,ball_zero_budget] at *; exact h

lemma score_inactive (r : ℕ) (b : Option ℕ) (h : activeInd b=0) :
    (splitScore r b : ℤ)=ordinaryInd b := by
  cases b with
  | none => rfl
  | some j => cases j <;> simp [activeInd,ordinaryInd,splitScore] at *

lemma score_le_weight (r : ℕ) (b : Option ℕ) : splitScore r b≤sw (r+1) b := by
  have h := sw_eq_decay_add_score r b
  have hw := sw_decay r b
  omega

lemma extend_at {N : ℕ} (v : Fin N→ℤ) {i : ℕ} (hi : i<N) :
    extend v i=v ⟨i,hi⟩ := by simp [extend, hi]

lemma pref_score {m : ℕ} (r : ℕ) (s : State m) :
    pref (extend (fun x => (splitScore r (s x) : ℤ))) (2^m) = (totalScore r s : ℤ) := by
  rw [pref_extend]
  simp [totalScore]

lemma pref_weight {m : ℕ} (r : ℕ) (s : State m) :
    pref (extend (fun x => (sw r (s x) : ℤ))) (2^m) = (weight r s : ℤ) := by
  rw [pref_extend]
  simp [weight]

lemma pref_active {m : ℕ} (s : State m) :
    pref (extend (fun x=>activeInd (s x))) (2^m) = activeCount s := pref_extend _

lemma selectedInt_score {m k : ℕ} (r : ℕ) (s : State m) (q : Question m k) :
    selectedInt (fun x => (splitScore r (s x) : ℤ)) q = (selectedScore r s q : ℤ) := by
  simp [selectedInt,selectedScore]

/-- At sufficiently sparse vertices, this is a genuine two-interval question on
the original line whose score is the exact lower half and whose secondary measure
is the lower integral half up to error strictly less than M. -/
theorem sparse_query {m r : ℕ} (s : State m) (b : Universe m → ℤ) {L M Q : ℤ}
    (hL : 1≤L) (hM : 0<M)
    (hw : ∀ x, (sw (r+1) (s x):ℤ)≤L)
    (hb : ∀ x, 0≤b x ∧ b x≤M)
    (hbzero : ∀ x, activeInd (s x)=0 → b x=0)
    (hvol : Q≤2*(weight (r+1) s:ℤ))
    (hsparse : 128*(L*activeCount s)≤Q)
    (hcap : 128*L≤Q) :
    ∃ q : Question m 2,
      selectedScore r s q = totalScore r s / 2 ∧
      (∑ x : Universe m, b x)/2-M < selectedInt b q ∧
      selectedInt b q≤(∑ x : Universe m, b x)/2 := by
  let score : ℕ→ℤ := extend (fun x => (splitScore r (s x) : ℤ))
  let w : ℕ→ℤ := extend (fun x => (sw (r+1) (s x) : ℤ))
  let o : ℕ→ℤ := extend (fun x=>ordinaryInd (s x))
  let a : ℕ→ℤ := extend (fun x=>activeInd (s x))
  let b' : ℕ→ℤ := extend b
  have hscore : ∀ x, (splitScore r (s x):ℤ)≤L := by
    intro x
    have hcast : (splitScore r (s x):ℤ)≤(sw (r+1) (s x):ℤ) := by exact_mod_cast score_le_weight r (s x)
    exact hcast.trans (hw x)
  have ha : ∀ i<2^m, 0≤score i ∧ score i≤L := by
    intro i hi
    simp only [score,extend_at _ hi]
    exact ⟨by positivity,hscore _⟩
  have hb' : ∀ i<2^m, 0≤b' i ∧ b' i≤M := by
    intro i hi
    simpa only [b',extend_at _ hi] using hb ⟨i,hi⟩
  have hind : ∀ i<2^m, 0≤o i ∧ 0≤a i ∧ o i+a i≤1 := by
    intro i hi
    simpa only [o,a,extend_at _ hi] using indicators (s ⟨i,hi⟩)
  have hz : ∀ i<2^m, a i=0 → score i=o i ∧ b' i=0 := by
    intro i hi h
    simp only [a,extend_at _ hi] at h
    simpa only [score,o,b',extend_at _ hi] using ⟨score_inactive r (s ⟨i,hi⟩) h,hbzero ⟨i,hi⟩ h⟩
  have hslo : ∀ i<2^m, o i≤score i := by
    intro i hi
    simpa only [o,score,extend_at _ hi] using ordinary_le_score r (s ⟨i,hi⟩)
  have hshi : ∀ i<2^m, score i≤o i+L*a i := by
    intro i hi
    simpa only [score,o,a,extend_at _ hi] using score_bound_affine r (s ⟨i,hi⟩) L (hscore ⟨i,hi⟩)
  have hwhi : ∀ i<2^m, w i≤o i+L*a i := by
    intro i hi
    simpa only [w,o,a,extend_at _ hi] using weight_bound_affine (r+1) (s ⟨i,hi⟩) L (hw ⟨i,hi⟩)
  have hvolume : Q≤2*pref w (2^m) := by simpa only [w,pref_weight] using hvol
  have hsparse' : 128*(L*pref a (2^m))≤Q := by simpa only [a,pref_active] using hsparse
  obtain ⟨l₁,u₁,l₂,u₂,h₁,h₂,h₃,h₄,heq,hbLo,hbHi⟩ :=
    FiniteSplit.sparse_split hL hM ha hb' hind hz hslo hshi hwhi hvolume hsparse' hcap
  have hscoreLo : pref o (2^m)≤pref score (2^m) := by
    have hh := mass_le_of_pointwise (l:=0) (u:=2^m) (Nat.zero_le _) (fun i _ hi=>hslo i hi)
    simpa only [mass,pref_zero,sub_zero] using hh
  have hweightHi : pref w (2^m)≤pref o (2^m)+L*pref a (2^m) := by
    have hh := mass_le_ordinary_plus_active (l:=0) (u:=2^m) (L:=L) (Nat.zero_le _) le_rfl hwhi
    simpa only [mass,pref_zero,sub_zero] using hh
  have hpos : 0<pref score (2^m)/2 := by omega
  have hnonempty : (twoPoints (2^m) l₁ u₁ l₂ u₂).Nonempty := by
    by_contra! h
    have hempty := h
    have hsum := sum_twoPoints (fun x=> (splitScore r (s x):ℤ)) h₁ h₂ h₃ h₄
    rw [hempty,Finset.sum_empty] at hsum
    change 0=twoMass score l₁ u₁ l₂ u₂ at hsum
    omega
  obtain ⟨q,hq⟩ := question_of_twoPoints h₁ h₂ h₃ h₄ hnonempty
  have hsumScore : (selectedScore r s q:ℤ)=twoMass score l₁ u₁ l₂ u₂ := by
    rw [← selectedInt_score,selectedInt,hq,sum_twoPoints _ h₁ h₂ h₃ h₄]
  have hsumB : selectedInt b q=twoMass b' l₁ u₁ l₂ u₂ := by
    rw [selectedInt,hq,sum_twoPoints _ h₁ h₂ h₃ h₄]
  refine ⟨q,?_,?_,?_⟩
  · rw [← Int.natCast_inj]
    rw [hsumScore,heq]
    simp [score,pref_score]
  · rwa [hsumB,← pref_extend b]
  · rwa [hsumB,← pref_extend b]

end RU8

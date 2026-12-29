module

public import RU8.PhaseStep

@[expose] public section

namespace RU8
open FiniteSplit

def ordinaryNat (b : Option ℕ) : ℕ := if b=some 0 then 1 else 0
def ordinaryCount {m : ℕ} (s : State m) : ℕ := ∑ x : Universe m, ordinaryNat (s x)
def selectedOrdinary {m k : ℕ} (s : State m) (q : Question m k) : ℕ :=
  ∑ x ∈ q.points, ordinaryNat (s x)

lemma ordinaryInd_eq (b : Option ℕ) : ordinaryInd b=(ordinaryNat b:ℤ) := by
  cases b with
  | none => rfl
  | some j => cases j <;> simp [ordinaryInd,ordinaryNat]

lemma ordinaryNat_le_one (b : Option ℕ) : ordinaryNat b≤1 := by unfold ordinaryNat; split <;> omega
lemma activeInd_binary (b : Option ℕ) : activeInd b=0 ∨ activeInd b=1 := by
  cases b with
  | none => simp [activeInd]
  | some j => cases j <;> simp [activeInd]

lemma sw_inactive (r : ℕ) (b : Option ℕ) (h : activeInd b=0) :
    sw r b=ordinaryNat b := by
  cases b with
  | none => rfl
  | some j => cases j <;> simp [activeInd,sw,ordinaryNat,ball_zero_budget] at *

lemma dec_sw_inactive (r : ℕ) (b : Option ℕ) (h : activeInd b=0) :
    sw r (decBudget b)=0 := by
  cases b with
  | none => rfl
  | some j => cases j <;> simp [activeInd,sw,decBudget] at *

lemma score_ordinary (r : ℕ) (b : Option ℕ) (h : activeInd b=0) :
    splitScore r b=ordinaryNat b := by
  cases b with
  | none => rfl
  | some j => cases j <;> simp [activeInd,splitScore,ordinaryNat] at *

lemma exists_prefix_binary {v : ℕ→ℤ} {n : ℕ} {p : ℤ}
    (hv : ∀ i<n, 0≤v i ∧ v i≤1) (hp : 0≤p) (hp' : p≤pref v n) :
    ∃ c≤n, pref v c=p := by
  classical
  let R (c : ℕ) := p≤pref v c
  have hex : ∃ c,R c := ⟨n,hp'⟩
  let c := Nat.find hex
  have hc : R c := Nat.find_spec hex
  have hcn : c≤n := Nat.find_min' hex hp'
  change p≤pref v c at hc
  by_cases h : c=0
  · exact ⟨c,hcn,by rw [h,pref_zero] at hc ⊢; omega⟩
  · have hprev : ¬R (c-1) := Nat.find_min hex (by omega)
    change ¬p≤pref v (c-1) at hprev
    have hh := hv (c-1) (by omega)
    have hsucc := pref_succ v (c-1)
    rw [show c-1+1=c by omega] at hsucc
    exact ⟨c,hcn,by omega⟩

lemma ordinary_prefix {m : ℕ} (s : State m) {p : ℕ} (hp : p≤ordinaryCount s) :
    ∃ c≤2^m, ∑ x ∈ halfPoints (2^m) 0 c, ordinaryNat (s x)=p := by
  let v := extend (fun x : Universe m => (ordinaryNat (s x):ℤ))
  have hv : ∀ i<2^m, 0≤v i ∧ v i≤1 := by
    intro i hi
    simp only [v,extend_at _ hi]
    exact ⟨by positivity,by exact_mod_cast ordinaryNat_le_one (s ⟨i,hi⟩)⟩
  have hsum : pref v (2^m)=(ordinaryCount s:ℤ) := by simp [v,pref_extend,ordinaryCount]
  obtain ⟨c,hc,heq⟩ := exists_prefix_binary hv (show (0:ℤ)≤p by positivity) (by rw [hsum]; exact_mod_cast hp)
  refine ⟨c,hc,?_⟩
  have hh := sum_halfPoints (fun x : Universe m=>(ordinaryNat (s x):ℤ)) (Nat.zero_le c) hc
  change _=mass v 0 c at hh
  rw [mass,pref_zero,sub_zero,heq] at hh
  exact_mod_cast hh

/-- Prefix plus the special point: the special point may already belong to the prefix,
so no double count or third interval occurs. -/
theorem special_query {m : ℕ} (s : State m) (x : Universe m)
    (hx : activeInd (s x)=1) {p : ℕ} (hp : p≤ordinaryCount s) :
    ∃ q : Question m 2, x∈q.points ∧ selectedOrdinary s q=p := by
  obtain ⟨c,hc,hp'⟩ := ordinary_prefix s hp
  have ho : ordinaryNat (s x)=0 := by
    have h := indicators (s x)
    rw [ordinaryInd_eq,hx] at h
    omega
  by_cases h : x.val<c
  · let q := questionOne m 2 0 c (by omega) hc (by omega)
    exact ⟨q,by change x∈halfPoints _ 0 c; simp [h],hp'⟩
  · have hset : halfPoints (2^m) x.val (x.val+1)={x} := by
      ext y
      simp only [mem_halfPoints,Finset.mem_singleton]
      constructor
      · intro hh
        apply Fin.ext
        omega
      · rintro rfl
        omega
    have hne : (twoPoints (2^m) 0 c x.val (x.val+1)).Nonempty := by
      exact ⟨x,by simp [twoPoints,hset]⟩
    obtain ⟨q,hq⟩ := question_of_twoPoints (Nat.zero_le c) (by omega : c≤x.val)
      (by omega : x.val≤x.val+1) (by omega : x.val+1≤2^m) hne
    refine ⟨q,by simp [hq,twoPoints,hset],?_⟩
    unfold selectedOrdinary
    rw [hq,twoPoints,Finset.sum_union (halfPoints_disjoint (by omega : c≤x.val)),hset,Finset.sum_singleton,hp',ho,add_zero]

lemma no_active_of_count_zero {m : ℕ} (s : State m) (h : activeCount s=0) :
    ∀ x, activeInd (s x)=0 := by
  intro x
  have hh : activeInd (s x)≤activeCount s :=
    Finset.single_le_sum (f:=fun y : Universe m=>activeInd (s y)) (fun y _=>active_nonneg (s y)) (Finset.mem_univ x)
  have := active_nonneg (s x)
  omega

lemma eq_ordinary_noactive {m : ℕ} (s : State m) (h : activeCount s=0) (r : ℕ) :
    weight r s=ordinaryCount s := by
  unfold weight ordinaryCount
  exact Finset.sum_congr rfl (fun x _=>sw_inactive r (s x) (no_active_of_count_zero s h x))

lemma noactive_score {m k : ℕ} (s : State m) (h : activeCount s=0) (r : ℕ) (q : Question m k) :
    selectedScore r s q=selectedOrdinary s q := by
  unfold selectedScore selectedOrdinary
  exact Finset.sum_congr rfl (fun x _=>score_ordinary r (s x) (no_active_of_count_zero s h x))

lemma noactive_base {m : ℕ} (s : State m) (h : activeCount s=0) (r : ℕ) :
    baseWeight r s=0 := by
  unfold baseWeight
  exact Finset.sum_eq_zero (fun x _=>dec_sw_inactive r (s x) (no_active_of_count_zero s h x))

/-- The nonempty-question convention is handled explicitly when there is at most
one ordinary candidate and no positive lie budget. -/
theorem ordinary_endstep {m r : ℕ} (s : State m) (h : activeCount s=0)
    (hw : weight (r+1) s≤2^(r+1)) :
    ∃ q : Question m 2, ∀ ans : Bool,
      weight r (step s q ans)≤2^r ∧ activeCount (step s q ans)=0 := by
  have hP := eq_ordinary_noactive s h (r+1)
  have hbase := noactive_base s h r
  have hPcap : ordinaryCount s≤2*2^r := by rw [pow_succ] at hw; omega
  by_cases hp : ordinaryCount s≤1
  · let q := fullQuestion m
    have hsc : selectedOrdinary s q=ordinaryCount s := by simp [selectedOrdinary,q,ordinaryCount]
    have hyes := weight_yes_base r s q
    rw [hbase,noactive_score s h r q,hsc] at hyes
    have hcon := weight_step_exact r s q
    rw [hP] at hcon
    refine ⟨q,?_⟩
    intro ans
    have hn := activeCount_nonneg (step s q ans)
    have hd := activeCount_step s q ans
    have hpow : 0<2^r := by positivity
    cases ans <;> omega
  · let p := ordinaryCount s/2
    have hp' : p≤ordinaryCount s := Nat.div_le_self _ _
    obtain ⟨c,hc,heq⟩ := ordinary_prefix s hp'
    have hcp : 0<c := by
      by_contra! hzero
      have hh : c=0 := by omega
      rw [hh,halfPoints_empty le_rfl,Finset.sum_empty] at heq
      unfold p at heq
      omega
    let q := questionOne m 2 0 c hcp hc (by omega)
    have hsc : selectedOrdinary s q=p := heq
    have hyes := weight_yes_base r s q
    rw [hbase,noactive_score s h r q,hsc] at hyes
    have hcon := weight_step_exact r s q
    rw [hP] at hcon
    refine ⟨q,?_⟩
    intro ans
    have hn := activeCount_nonneg (step s q ans)
    have hd := activeCount_step s q ans
    unfold p at hyes
    cases ans <;> omega

/-- A positive budget is represented by one marked original candidate. -/
lemma unique_active_of_sum_one {m : ℕ} (s : State m) (h : activeCount s=1) :
    ∃ x : Universe m, activeInd (s x)=1 ∧ ∀ y, y≠x→activeInd (s y)=0 := by
  classical
  have hex : ∃ x : Universe m, activeInd (s x)=1 := by
    by_contra! hn
    have hz : activeCount s=0 := by
      unfold activeCount
      apply Finset.sum_eq_zero
      intro x hx
      rcases activeInd_binary (s x) with h0|h1
      · exact h0
      · exact False.elim (hn x h1)
    omega
  obtain ⟨x,hx⟩ := hex
  refine ⟨x,hx,?_⟩
  intro y hy
  have hsub : ({x,y}:Finset (Universe m))⊆Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f:=fun z : Universe m=>activeInd (s z)) (fun z hz hnot=>active_nonneg (s z))
  rw [Finset.sum_insert (by simpa using Ne.symm hy),Finset.sum_singleton,hx] at hsum
  change 1+activeInd (s y)≤activeCount s at hsum
  have := active_nonneg (s y)
  omega

lemma active_is_succ (b : Option ℕ) (h : activeInd b=1) : ∃ j, b=some (j+1) := by
  cases b with
  | none => simp [activeInd] at h
  | some j =>
    cases j with
    | zero => simp [activeInd] at h
    | succ j => exact ⟨j,rfl⟩

lemma sum_marked {m : ℕ} (f g : Universe m→ℕ) (S : Finset (Universe m)) (x : Universe m) (V : ℕ)
    (hx : x∈S) (heq : ∀ y, f y=g y+(if y=x then V else 0)) :
    ∑ y ∈ S, f y = (∑ y ∈ S,g y)+V := by
  classical
  simp only [heq,Finset.sum_add_distrib,Finset.sum_ite_eq',hx,ite_true]

/-- Endgame with one positive budget: choose a prefix containing p ordinary candidates
and explicitly include the special one. Both children satisfy the volume bound. -/
theorem special_endstep {m r : ℕ} (s : State m) (h : activeCount s=1)
    (hw : weight (r+1) s≤2^(r+1)) :
    ∃ q : Question m 2, ∀ ans : Bool,
      weight r (step s q ans)≤2^r ∧ activeCount (step s q ans)≤1 := by
  classical
  obtain ⟨x,hx,hu⟩ := unique_active_of_sum_one s h
  obtain ⟨j,hj⟩ := active_is_succ (s x) hx
  let P := ordinaryCount s
  let A := ball r (j+1)
  let B := ball r j
  let M := 2^r
  have hA : A≤M := by
    unfold A M
    by_cases ht : j+1≤r
    · have hsum := Finset.sum_le_sum_of_subset_of_nonneg
        (f:=fun i=>r.choose i) (Finset.range_mono (Nat.succ_le_succ ht))
        (fun i hi hn => Nat.zero_le _)
      simpa [ball,Nat.sum_range_choose] using hsum
    · have hball : ball r (j+1)=ball r r := by
        unfold ball
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro i hi hnot
        exact Nat.choose_eq_zero_of_lt (by simp only [Finset.mem_range,not_lt] at hnot; omega)
      rw [hball]
      simp [ball,Nat.sum_range_choose]
  have hxzero : ordinaryNat (s x)=0 := by simp [ordinaryNat,hj]
  have hw_eq : weight (r+1) s=P+ball (r+1) (j+1) := by
    unfold weight P ordinaryCount
    apply sum_marked _ _ Finset.univ x _ (Finset.mem_univ _)
    intro y
    by_cases hy : y=x
    · subst y
      simp [hj,sw,ordinaryNat]
    · simp [hy,sw_inactive (r+1) (s y) (hu y hy)]
  have hw' : P+A+B≤2*M := by
    rw [hw_eq,ball_pascal,pow_succ] at hw
    unfold A B M
    omega
  have hB : B≤A := ball_mono_budget r (by omega)
  let p := P+B-M
  have hp : p≤P := by unfold p; omega
  obtain ⟨q,hq,hsc⟩ := special_query s x hx hp
  have hbase : baseWeight r s=B := by
    unfold baseWeight B
    rw [Finset.sum_eq_single x]
    · simp [hj,decBudget,sw]
    · intro y hy hyx
      exact dec_sw_inactive r (s y) (hu y hyx)
    · simp
  have hscore : selectedScore r s q=p+r.choose (j+1) := by
    have hfs : selectedScore r s q=selectedOrdinary s q+r.choose (j+1) := by
      unfold selectedScore selectedOrdinary
      apply sum_marked _ _ q.points x _ hq
      intro y
      by_cases hy : y=x
      · subst y
        simp [hj,splitScore,ordinaryNat]
      · simp [hy,score_ordinary r (s y) (hu y hy)]
    rwa [hsc] at hfs
  have hy := weight_yes_base r s q
  rw [hbase,hscore] at hy
  have hAB : A=B+r.choose (j+1) := ball_succ_budget r j
  have hcon := weight_step_exact r s q
  rw [hw_eq,ball_pascal] at hcon
  change weight r (step s q true)+weight r (step s q false)=P+(A+B) at hcon
  refine ⟨q,?_⟩
  intro ans
  have hcount := activeCount_step s q ans
  unfold p at hy
  cases ans <;> omega

end RU8

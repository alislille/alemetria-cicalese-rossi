module

public import RU8.Endgame

@[expose] public section

namespace RU8

/-- Both endgame cases assemble to a full adaptive tree, including zero-volume branches. -/
theorem finish_simple {m r : ℕ} (s : State m) (h : activeCount s≤1)
    (hw : weight r s≤2^r) :
    ∃ t : Tree m 2 r, Wins t s := by
  induction r generalizing s with
  | zero =>
    exact ⟨Tree.leaf,by simpa [Wins,←weight_zero] using hw⟩
  | succ r ih =>
    have hn := activeCount_nonneg s
    have hex : ∃ q : Question m 2, ∀ ans : Bool,
        weight r (step s q ans)≤2^r ∧ activeCount (step s q ans)≤1 := by
      by_cases hz : activeCount s=0
      · obtain ⟨q,hq⟩ := ordinary_endstep s hz hw
        exact ⟨q,fun ans=>⟨(hq ans).1,by rw [(hq ans).2]; omega⟩⟩
      · exact special_endstep s (by omega) hw
    obtain ⟨q,hq⟩ := hex
    obtain ⟨yes,hy⟩ := ih (step s q true) (hq true).2 (hq true).1
    obtain ⟨no,hn⟩ := ih (step s q false) (hq false).2 (hq false).1
    exact ⟨Tree.ask q yes no,⟨hy,hn⟩⟩

def remaining : Option ℕ→ℤ
  | none => 0
  | some j => j

def budgetMass {m : ℕ} (s : State m) : ℤ := ∑ x : Universe m, remaining (s x)

lemma remaining_nonneg (b : Option ℕ) : 0≤remaining b := by cases b <;> simp [remaining]

lemma active_le_remaining (b : Option ℕ) : activeInd b≤remaining b := by
  cases b with
  | none => rfl
  | some j => cases j <;> simp [activeInd,remaining]

lemma budget_mass_nonneg {m : ℕ} (s : State m) : 0≤budgetMass s :=
  Finset.sum_nonneg (fun x _=>remaining_nonneg (s x))

lemma active_le_budgetMass {m : ℕ} (s : State m) : activeCount s≤budgetMass s :=
  Finset.sum_le_sum (fun x _=>active_le_remaining (s x))

lemma remaining_bound {e : ℕ} (b : Option ℕ) (h : ∀ j, b=some j→j≤e) :
    remaining b≤(e:ℤ)*activeInd b := by
  cases b with
  | none => simp [remaining,activeInd]
  | some j =>
    have hj := h j rfl
    cases j with
    | zero => simp [remaining,activeInd]
    | succ j =>
      simp only [remaining,activeInd,mul_one]
      exact_mod_cast hj

lemma budgetMass_le {m e : ℕ} (s : State m) (hs : budgetBound e s) :
    budgetMass s≤(e:ℤ)*activeCount s := by
  unfold budgetMass activeCount
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum (fun x _=>remaining_bound (s x) (hs x))

lemma remaining_decay (b : Option ℕ) :
    remaining b = remaining (decBudget b)+activeInd b := by
  cases b with
  | none => rfl
  | some j => cases j <;> simp [remaining,decBudget,activeInd]

lemma budgetMass_children {m k : ℕ} (s : State m) (q : Question m k) :
    budgetMass (step s q true)+budgetMass (step s q false)=
    2*budgetMass s-activeCount s := by
  unfold budgetMass activeCount
  rw [←Finset.sum_add_distrib,Finset.mul_sum,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have hh := remaining_decay (s x)
  by_cases h : x∈q.points <;> simp [step,h] <;> omega

lemma budgetMass_false {m k : ℕ} (s : State m) (q : Question m k) :
    budgetMass (step s q false)=budgetMass s-selectedInt (fun x=>activeInd (s x)) q := by
  unfold budgetMass selectedInt
  have hf : (Finset.univ.filter (fun x : Universe m=>x∈q.points))=q.points := by ext x; simp
  rw [←hf,Finset.sum_filter,←Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x hx
  have hh := remaining_decay (s x)
  by_cases h : x∈q.points <;> simp [step,h]; omega

/-- Exact score half and exact lower half of active marks at sparse states. -/
theorem marked_phase_step {m e r : ℕ} (s : State m)
    (hs : budgetBound e s) (hvol : 2^(r+1)≤2*weight (r+1) s)
    (hsparse : 128*(((e+1)*(r+1)^e:ℕ):ℤ)*activeCount s≤(2^(r+1):ℕ))
    (hcap : 128*((e+1)*(r+1)^e)≤2^(r+1)) :
    ∃ q : Question m 2,
      weight r (step s q true)=weight (r+1) s/2 ∧
      weight r (step s q false)=(weight (r+1) s+1)/2 ∧
      ∀ ans : Bool, budgetBound e (step s q ans) ∧
      budgetMass (step s q ans)≤budgetMass s-activeCount s/2 := by
  let L : ℕ := (e+1)*(r+1)^e
  have hL : (1:ℤ)≤(L:ℤ) := by
    have hh : 0<L := by unfold L; positivity
    exact_mod_cast hh
  have hvol' : ((2^(r+1):ℕ):ℤ)≤2*(weight (r+1) s:ℤ) := by exact_mod_cast hvol
  have hsparse' : 128*((L:ℤ)*activeCount s)≤((2^(r+1):ℕ):ℤ) := by
    unfold L
    simpa only [mul_assoc] using hsparse
  have hcap' : 128*(L:ℤ)≤((2^(r+1):ℕ):ℤ) := by exact_mod_cast hcap
  obtain ⟨q,hq,hlo,hhi⟩ := sparse_query s (fun x=>activeInd (s x))
    (L:=(L:ℤ)) (M:=1) (Q:=(2^(r+1):ℕ))
    hL (by omega) (fun x=>by exact_mod_cast sw_bound hs (by omega : 1≤r+1) x)
    (fun x=>⟨active_nonneg _,active_le_one _⟩) (fun x h=>h)
    hvol' hsparse' hcap'
  change activeCount s/2-1<selectedInt (fun x=>activeInd (s x)) q at hlo
  change selectedInt (fun x=>activeInd (s x)) q≤activeCount s/2 at hhi
  have hsel : selectedInt (fun x=>activeInd (s x)) q=activeCount s/2 := by omega
  have hweights := balanced_weight r s q hq
  have hchild := budgetMass_children s q
  have hf := budgetMass_false s q
  rw [hsel] at hf
  exact ⟨q,hweights.1,hweights.2,fun ans=>⟨step_bound hs q ans,by cases ans <;> omega⟩⟩

/-- Capacity bounds persist after exact integer half: upper bound and both lower half bounds,
provided the children have at least one step remaining. -/
lemma exact_capacity_positive {r W : ℕ} (hr : 1≤r)
    (hlo : 2^(r+1)≤2*W) (hhi : W≤2^(r+1)) :
    W/2≤2^r ∧ (W+1)/2≤2^r ∧
    2^r≤2*(W/2) ∧ 2^r≤2*((W+1)/2) := by
  cases r with
  | zero => omega
  | succ r =>
    rw [pow_succ] at hlo hhi
    rw [pow_succ]
    omega

/-- Finish with at most t marked stages, after which finish_simple applies.
This preserves the original exact depth, and assumes numerical inequalities only
at the steps where we actually use the sparse split. -/
theorem finish_sparse {m e r t : ℕ} (s : State m) (H : ℤ)
    (hs : budgetBound e s) (hh : activeCount s≤H)
    (hbudget : budgetMass s≤t)
    (ht : t<r)
    (hvol : 2^r≤2*weight r s) (hcap : weight r s≤2^r)
    (hnum : ∀ k : ℕ, r-t<k→k≤r→128*(((e+1)*k^e:ℕ):ℤ)*H≤(2^k:ℕ) ∧
      128*((e+1)*k^e)≤2^k) :
    ∃ tree : Tree m 2 r, Wins tree s := by
  induction t generalizing r s with
  | zero =>
    exact finish_simple s (by have := active_le_budgetMass s; omega) hcap
  | succ t ih =>
    by_cases hsmall : activeCount s≤1
    · exact finish_simple s hsmall hcap
    · cases r with
      | zero => omega
      | succ r =>
        have hrr : 1≤r := by omega
        have hnum' := hnum (r+1) (by omega) le_rfl
        have hmul := mul_le_mul_of_nonneg_left hh
          (show 0≤128*(((e+1)*(r+1)^e:ℕ):ℤ) by positivity)
        obtain ⟨q,hy,hn,hq⟩ := marked_phase_step s hs hvol (hmul.trans hnum'.1) hnum'.2
        have hcaps := exact_capacity_positive hrr hvol hcap
        have hnext (ans : Bool) : budgetMass (step s q ans)≤(t:ℤ) := by
          have hd := (hq ans).2
          omega
        have hlow (ans : Bool) : 2^r≤2*weight r (step s q ans) := by
          cases ans with
          | false => rw [hn]; exact hcaps.2.2.2
          | true => rw [hy]; exact hcaps.2.2.1
        have hhigh (ans : Bool) : weight r (step s q ans)≤2^r := by
          cases ans with
          | false => rw [hn]; exact hcaps.2.1
          | true => rw [hy]; exact hcaps.1
        have hnumNext : ∀ k : ℕ, r-t<k→k≤r→
            128*(((e+1)*k^e:ℕ):ℤ)*H≤(2^k:ℕ) ∧ 128*((e+1)*k^e)≤2^k := by
          intro k hkl hku
          exact hnum k (by omega) (by omega)
        have hcnt (ans : Bool) : activeCount (step s q ans)≤H := (activeCount_step s q ans).trans hh
        obtain ⟨yes,hyes⟩ := ih (step s q true) (hq true).1 (hcnt true) (hnext true)
          (by omega) (hlow true) (hhigh true) hnumNext
        obtain ⟨no,hno⟩ := ih (step s q false) (hq false).1 (hcnt false) (hnext false)
          (by omega) (hlow false) (hhigh false) hnumNext
        exact ⟨Tree.ask q yes no,⟨hyes,hno⟩⟩

end RU8
